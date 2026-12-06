module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilek Söylemez, Mehmet Ünver, "On
   Korovkin-type theorems including exponential test functions on infinite intervals through
   power series convergence", arXiv:2510.12568, https://arxiv.org/abs/2510.12568. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Power Series Summability Methods, Boos's Regularity Criterion, and Abel/Borel Methods

This module formalizes the power series summability framework from Section 2 of Dilek Söylemez and
Mehmet Ünver, *"On Korovkin-type theorems including exponential test functions on infinite
intervals through power series convergence"* (`arXiv:2510.12568`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_12568.PowerSeriesMethod`: power series summability method determined by a
  nonnegative sequence `coeff` (`coeff 0 > 0`) and convergence radius `radius : ℝ≥0∞`
  (`0 < radius`).
* `Papers.arxiv_2510_12568.PowerSeriesMethod.eval`: generating power series
  `∑' m, P.coeff m * y ^ m`, with positivity and normed-space domination lemmas.
* `Papers.arxiv_2510_12568.PowerSeriesMethod.leftFilter`: left-approach filter `0 < y → R⁻`,
  identified with `atTop` when `P.radius = ⊤` and `𝓝[<] P.radius.toReal` when `P.radius ≠ ⊤`.
* `Papers.arxiv_2510_12568.PowerSeriesMethod.IsConvergentTo` and
  `Papers.arxiv_2510_12568.PowerSeriesMethod.IsRegular`: power series convergence and regularity.
* `Papers.arxiv_2510_12568.PowerSeriesMethod.isRegular_iff`: Boos's characterization of regular
  power series methods, plus a sufficiency criterion for non-polynomial Borel-type methods.
* `Papers.arxiv_2510_12568.abelMethod` and `Papers.arxiv_2510_12568.borelMethod`: the Abel
  and Borel power series summability methods, their evaluations, regularity proofs, and limits.
* `Papers.arxiv_2510_12568.nonBorelAbelSeq` and
  `Papers.arxiv_2510_12568.exists_nonneg_abel_to_one_not_borel`: an explicit nonnegative sequence
  that is (strongly) Abel convergent to `1` yet fails Borel convergence to any finite limit.

## Source correspondence

* Section 2 of `main.tex`:
  - Power series method `P_ρ` (`main.tex:120-130`):
    `PowerSeriesMethod`, `PowerSeriesMethod.eval`, `PowerSeriesMethod.leftFilter`,
    `PowerSeriesMethod.IsConvergentTo`.
  - Boos regularity theorem (Theorem 1, `main.tex:134-140`):
    `PowerSeriesMethod.IsRegular`, `PowerSeriesMethod.isRegular_iff`.
  - Abel convergence (`main.tex:152-162`): `abelMethod`, `abelMethod_eval`, `abelMethod_isRegular`,
    `abelMethod_isConvergentTo_iff`.
  - Borel convergence (`main.tex:164-174`): `borelMethod`, `borelMethod_eval`,
    `borelMethod_isRegular`, `borelMethod_isConvergentTo_iff`.

## Formalization Notes

* In Section 2 (`main.tex:166-168`), the summability display for Borel convergence omits `1 / m!`,
  whereas `main.tex:171` and `borelMethod_isConvergentTo_iff` include `(m ! : ℝ)⁻¹`.
-/

public section

open Filter Finset

open scoped ENNReal Nat Topology

namespace Papers.arxiv_2510_12568

/-- A power series summability method `P` associated with a nonnegative real coefficient sequence
`coeff` (`coeff 0 > 0`) whose power series `∑' m, coeff m * y ^ m` converges on `[0, radius)` for
some `radius : ℝ≥0∞` with `0 < radius`. -/
@[ext]
structure PowerSeriesMethod where
  /-- Coefficient sequence `ρ_m` of the power series method. -/
  coeff : ℕ → ℝ
  /-- Convergence radius bound `R ∈ (0, ∞]`. -/
  radius : ℝ≥0∞
  /-- Strict positivity of the radius bound `0 < R`. -/
  radius_pos : 0 < radius
  /-- Strict positivity of the zeroth coefficient `ρ_0 > 0`. -/
  coeff_zero_pos : 0 < coeff 0
  /-- Nonnegativity of all coefficients `ρ_m ≥ 0`. -/
  coeff_nonneg : ∀ m : ℕ, 0 ≤ coeff m
  /-- Summability of `∑' m, ρ_m y^m` on `[0, R)`. -/
  summable_on :
    ∀ {y : ℝ}, 0 ≤ y → ENNReal.ofReal y < radius → Summable (fun m : ℕ ↦ coeff m * y ^ m)

attribute [nolint defsWithUnderscore] PowerSeriesMethod.coeff PowerSeriesMethod.radius

namespace PowerSeriesMethod

/-- Evaluating the generating power series `∑' m, P.coeff m * y ^ m` at `y`. -/
@[expose, nolint defsWithUnderscore] noncomputable def eval (P : PowerSeriesMethod) (y : ℝ) : ℝ :=
  ∑' m : ℕ, P.coeff m * y ^ m

/-- Definitional unfolding of `PowerSeriesMethod.eval`. -/
theorem eval_def (P : PowerSeriesMethod) (y : ℝ) :
    P.eval y = ∑' m : ℕ, P.coeff m * y ^ m := rfl

/-- Absolute summability of `∑' m, P.coeff m * y ^ m` whenever `ENNReal.ofReal |y| < P.radius`. -/
theorem summable_of_abs_lt (P : PowerSeriesMethod) {y : ℝ} (hy : ENNReal.ofReal |y| < P.radius) :
    Summable (fun m : ℕ ↦ P.coeff m * y ^ m) := by
  refine Summable.of_norm_bounded (P.summable_on (abs_nonneg y) hy) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (P.coeff_nonneg m)]

/-- Summability of `∑' m, (P.coeff m * y ^ m) • f m` in a Banach space when `f` is bounded. -/
theorem summable_smul_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : PowerSeriesMethod) {y C : ℝ} (hy : 0 ≤ y)
    (hyR : ENNReal.ofReal y < P.radius) {f : ℕ → E} (hf : ∀ m : ℕ, ‖f m‖ ≤ C) :
    Summable (fun m : ℕ ↦ (P.coeff m * y ^ m) • f m) := by
  refine Summable.of_norm_bounded ((P.summable_on hy hyR).mul_left C) fun m ↦ ?_
  have hterm : 0 ≤ P.coeff m * y ^ m := mul_nonneg (P.coeff_nonneg m) (pow_nonneg hy m)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hterm]
  exact (mul_le_mul_of_nonneg_left (hf m) hterm).trans_eq (mul_comm _ C)

/-- Real-valued specialization of `summable_smul_of_norm_le`. -/
theorem summable_mul_of_abs_le (P : PowerSeriesMethod) {y C : ℝ} (hy : 0 ≤ y)
    (hyR : ENNReal.ofReal y < P.radius) {x : ℕ → ℝ} (hx : ∀ m : ℕ, |x m| ≤ C) :
    Summable (fun m : ℕ ↦ x m * P.coeff m * y ^ m) := by
  have h := P.summable_smul_of_norm_le hy hyR (f := x) fun m ↦ by
    simpa only [Real.norm_eq_abs] using hx m
  refine h.congr fun m ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- Each nonnegative summand `P.coeff m * y ^ m` is bounded above by `P.eval y`. -/
theorem coeff_mul_pow_le_eval (P : PowerSeriesMethod) {y : ℝ} (hy : 0 ≤ y)
    (hyR : ENNReal.ofReal y < P.radius) (m : ℕ) :
    P.coeff m * y ^ m ≤ P.eval y :=
  (P.summable_on hy hyR).le_tsum m fun k _ ↦ mul_nonneg (P.coeff_nonneg k) (pow_nonneg hy k)

/-- The zeroth coefficient `P.coeff 0` is bounded above by `P.eval y` for `0 ≤ y < R`. -/
theorem coeff_zero_le_eval (P : PowerSeriesMethod) {y : ℝ} (hy : 0 ≤ y)
    (hyR : ENNReal.ofReal y < P.radius) :
    P.coeff 0 ≤ P.eval y := by
  simpa only [pow_zero, mul_one] using P.coeff_mul_pow_le_eval hy hyR 0

/-- The generating function `P.eval y` is strictly positive on `[0, R)`. -/
theorem eval_pos (P : PowerSeriesMethod) {y : ℝ} (hy : 0 ≤ y) (hyR : ENNReal.ofReal y < P.radius) :
    0 < P.eval y :=
  lt_of_lt_of_le P.coeff_zero_pos (P.coeff_zero_le_eval hy hyR)

/-- Nonvanishing of `P.eval y` on `[0, R)`. -/
theorem eval_ne_zero (P : PowerSeriesMethod) {y : ℝ} (hy : 0 ≤ y)
    (hyR : ENNReal.ofReal y < P.radius) :
    P.eval y ≠ 0 :=
  (P.eval_pos hy hyR).ne'

/-- Norm estimate `‖∑' m, (P.coeff m * y ^ m) • f m‖ ≤ C * P.eval y` for bounded sequences. -/
theorem norm_tsum_smul_le_mul_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : PowerSeriesMethod) {y C : ℝ} (hy : 0 ≤ y)
    (hyR : ENNReal.ofReal y < P.radius) {f : ℕ → E} (hf : ∀ m : ℕ, ‖f m‖ ≤ C) :
    ‖∑' m : ℕ, (P.coeff m * y ^ m) • f m‖ ≤ C * P.eval y := by
  have hdom : Summable (fun m : ℕ ↦ C * (P.coeff m * y ^ m)) :=
    (P.summable_on hy hyR).mul_left C
  have hnorm_le : ∀ m : ℕ, ‖(P.coeff m * y ^ m) • f m‖ ≤ C * (P.coeff m * y ^ m) := fun m ↦ by
    have hterm : 0 ≤ P.coeff m * y ^ m := mul_nonneg (P.coeff_nonneg m) (pow_nonneg hy m)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hterm]
    exact (mul_le_mul_of_nonneg_left (hf m) hterm).trans_eq (mul_comm _ C)
  have hnorm : Summable (fun m : ℕ ↦ ‖(P.coeff m * y ^ m) • f m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hdom
  calc
    ‖∑' m : ℕ, (P.coeff m * y ^ m) • f m‖
      ≤ ∑' m : ℕ, ‖(P.coeff m * y ^ m) • f m‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℕ, C * (P.coeff m * y ^ m) := Summable.tsum_le_tsum hnorm_le hnorm hdom
    _ = C * P.eval y := by rw [tsum_mul_left, eval_def]

/-- The filter representing `0 < y → R⁻` on `ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leftFilter (P : PowerSeriesMethod) : Filter ℝ :=
  Filter.comap ENNReal.ofReal (𝓝[<] P.radius) ⊓ Filter.principal (Set.Ioi 0)

/-- Definitional unfolding of `PowerSeriesMethod.leftFilter`. -/
theorem leftFilter_def (P : PowerSeriesMethod) :
    P.leftFilter = Filter.comap ENNReal.ofReal (𝓝[<] P.radius) ⊓ Filter.principal (Set.Ioi 0) :=
  rfl

/-- When `P.radius = ⊤`, `P.leftFilter` equals `atTop`. -/
theorem leftFilter_eq_atTop_of_eq_top (P : PowerSeriesMethod) (hR : P.radius = ⊤) :
    P.leftFilter = atTop := by
  rw [leftFilter_def, hR]
  refine le_antisymm ?_ ?_
  · intro s hs
    obtain ⟨M, hM⟩ := mem_atTop_sets.1 hs
    refine mem_inf_of_left (Filter.mem_of_superset (Filter.preimage_mem_comap
      (nhdsWithin_le_nhds (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := max 0 M))))) ?_)
    intro y hy
    simp only [Set.mem_preimage, Set.mem_Ioi] at hy
    refine hM y ?_
    by_contra hlt
    push Not at hlt
    exact hy.not_ge (ENNReal.ofReal_le_ofReal (le_max_of_le_right hlt.le))
  · refine le_inf ?_ (Filter.le_principal_iff.2 (eventually_gt_atTop 0))
    rw [← Filter.tendsto_iff_comap]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ENNReal.ofReal ?_
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    refine ENNReal.tendsto_nhds_top_iff_nnreal.2 fun n ↦
      (eventually_gt_atTop (n : ℝ)).mono fun y hy ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt n.2 hy)).2 hy

/-- When `P.radius ≠ ⊤`, `P.leftFilter` equals `𝓝[<] P.radius.toReal`. -/
theorem leftFilter_eq_nhdsWithin_Iio (P : PowerSeriesMethod) (hR : P.radius ≠ ⊤) :
    P.leftFilter = 𝓝[<] P.radius.toReal := by
  set R : ℝ := P.radius.toReal
  have hRpos : 0 < R := ENNReal.toReal_pos P.radius_pos.ne' hR
  have hR_eq : ENNReal.ofReal R = P.radius := ENNReal.ofReal_toReal hR
  rw [leftFilter_def]
  refine le_antisymm ?_ ?_
  · intro s hs
    obtain ⟨r₀, hr₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hs
    set r₁ : ℝ := max 0 r₀
    have hr₁_lt : r₁ < R := max_lt hRpos hr₀
    have hIoo_mem : Set.Ioo (ENNReal.ofReal r₁) P.radius ∈ 𝓝[<] P.radius := by
      have hIoi : Set.Ioi (ENNReal.ofReal r₁) ∈ 𝓝[<] P.radius :=
        nhdsWithin_le_nhds (Ioi_mem_nhds (hR_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hRpos).2 hr₁_lt))
      exact Filter.inter_mem hIoi self_mem_nhdsWithin
    refine mem_inf_of_left (Filter.mem_of_superset (Filter.preimage_mem_comap hIoo_mem) ?_)
    intro y hy
    have hr₁_lt_y : r₁ < y := by
      by_contra hle
      push Not at hle
      exact hy.1.not_ge (ENNReal.ofReal_le_ofReal hle)
    have hy_lt_R : y < R := (ENNReal.ofReal_lt_ofReal_iff hRpos).1 (hR_eq.symm ▸ hy.2)
    exact hsub ⟨(le_max_right 0 r₀).trans_lt hr₁_lt_y, hy_lt_R⟩
  · refine le_inf ?_ (Filter.le_principal_iff.2 (nhdsWithin_le_nhds (Ioi_mem_nhds hRpos)))
    rw [← Filter.tendsto_iff_comap]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ENNReal.ofReal ?_ ?_
    · simpa only [hR_eq] using
        (ENNReal.continuous_ofReal.continuousAt (x := R)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hR_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hRpos).2 hy

/-- The left-approach filter `P.leftFilter` is nontrivial. -/
instance leftFilter_neBot (P : PowerSeriesMethod) : P.leftFilter.NeBot := by
  by_cases hR : P.radius = ⊤
  · rw [P.leftFilter_eq_atTop_of_eq_top hR]
    infer_instance
  · rw [P.leftFilter_eq_nhdsWithin_Iio hR]
    infer_instance

/-- Eventually along `P.leftFilter`, `0 < y`. -/
theorem eventually_pos_leftFilter (P : PowerSeriesMethod) :
    ∀ᶠ y : ℝ in P.leftFilter, 0 < y := by
  rw [P.leftFilter_def]
  exact Filter.mem_inf_of_right (Filter.mem_principal_self (Set.Ioi 0))

/-- Eventually along `P.leftFilter`, `ENNReal.ofReal y < P.radius`. -/
theorem eventually_ofReal_lt_leftFilter (P : PowerSeriesMethod) :
    ∀ᶠ y : ℝ in P.leftFilter, ENNReal.ofReal y < P.radius := by
  rw [P.leftFilter_def]
  exact Filter.mem_inf_of_left (Filter.preimage_mem_comap self_mem_nhdsWithin)

/-- Eventually along `P.leftFilter`, `0 < y` and `ENNReal.ofReal y < P.radius`. -/
theorem eventually_mem_Ioo_leftFilter (P : PowerSeriesMethod) :
    ∀ᶠ y : ℝ in P.leftFilter, 0 < y ∧ ENNReal.ofReal y < P.radius :=
  P.eventually_pos_leftFilter.and P.eventually_ofReal_lt_leftFilter

/-- For any `r` with `ENNReal.ofReal r < P.radius`, eventually `r < y` along `P.leftFilter`. -/
theorem eventually_gt_leftFilter (P : PowerSeriesMethod) {r : ℝ}
    (hr : ENNReal.ofReal r < P.radius) :
    ∀ᶠ y : ℝ in P.leftFilter, r < y := by
  by_cases hR : P.radius = ⊤
  · rw [P.leftFilter_eq_atTop_of_eq_top hR]
    exact eventually_gt_atTop r
  · rw [P.leftFilter_eq_nhdsWithin_Iio hR]
    have hRpos : 0 < P.radius.toReal := ENNReal.toReal_pos P.radius_pos.ne' hR
    have hr_lt : r < P.radius.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hRpos).1 (by rwa [ENNReal.ofReal_toReal hR])
    exact nhdsWithin_le_nhds (Ioi_mem_nhds hr_lt)

/-- Convergence of a real sequence `x` to `L` in the sense of the power series method `P`. -/
@[expose, nolint defsWithUnderscore]
def IsConvergentTo (P : PowerSeriesMethod) (x : ℕ → ℝ) (L : ℝ) : Prop :=
  (∀ y : ℝ, 0 < y → ENNReal.ofReal y < P.radius →
    Summable (fun m : ℕ ↦ x m * P.coeff m * y ^ m)) ∧
  Tendsto (fun y : ℝ ↦ (P.eval y)⁻¹ * ∑' m : ℕ, x m * P.coeff m * y ^ m)
    P.leftFilter (𝓝 L)

/-- Definitional unfolding of `PowerSeriesMethod.IsConvergentTo`. -/
theorem isConvergentTo_def (P : PowerSeriesMethod) (x : ℕ → ℝ) (L : ℝ) :
    P.IsConvergentTo x L ↔
      (∀ y : ℝ, 0 < y → ENNReal.ofReal y < P.radius →
        Summable (fun m : ℕ ↦ x m * P.coeff m * y ^ m)) ∧
      Tendsto (fun y : ℝ ↦ (P.eval y)⁻¹ * ∑' m : ℕ, x m * P.coeff m * y ^ m)
        P.leftFilter (𝓝 L) := by rfl

/-- Uniqueness of `P`-limits for a sequence `x`. -/
theorem isConvergentTo_unique (P : PowerSeriesMethod) {x : ℕ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : P.IsConvergentTo x L₁) (h₂ : P.IsConvergentTo x L₂) : L₁ = L₂ :=
  have _ := P.leftFilter_neBot
  tendsto_nhds_unique h₁.2 h₂.2

/-- Any constant sequence `m ↦ c` is `P`-convergent to `c`. -/
theorem isConvergentTo_const (P : PowerSeriesMethod) (c : ℝ) :
    P.IsConvergentTo (fun _ ↦ c) c := by
  refine ⟨fun y hy hyR ↦ ?_, ?_⟩
  · simpa only [mul_assoc] using (P.summable_on hy.le hyR).mul_left c
  · refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [P.eventually_mem_Ioo_leftFilter] with y ⟨hy, hyR⟩
    have hsum : (∑' m : ℕ, c * P.coeff m * y ^ m) = c * P.eval y := by
      simp_rw [mul_assoc, tsum_mul_left, eval_def]
    rw [hsum, mul_comm c (P.eval y), ← mul_assoc, inv_mul_cancel₀ (P.eval_ne_zero hy.le hyR),
      one_mul]

/-- `P`-convergence respects pointwise addition. -/
theorem isConvergentTo_add (P : PowerSeriesMethod) {x₁ x₂ : ℕ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : P.IsConvergentTo x₁ L₁) (h₂ : P.IsConvergentTo x₂ L₂) :
    P.IsConvergentTo (fun m ↦ x₁ m + x₂ m) (L₁ + L₂) := by
  refine ⟨fun y hy hyR ↦ ?_, ?_⟩
  · simpa only [add_mul] using (h₁.1 y hy hyR).add (h₂.1 y hy hyR)
  · refine (h₁.2.add h₂.2).congr' ?_
    filter_upwards [P.eventually_mem_Ioo_leftFilter] with y ⟨hy, hyR⟩
    have hsum :
        (∑' m : ℕ, (x₁ m + x₂ m) * P.coeff m * y ^ m) =
          (∑' m : ℕ, x₁ m * P.coeff m * y ^ m) + (∑' m : ℕ, x₂ m * P.coeff m * y ^ m) := by
      simpa only [add_mul] using (h₁.1 y hy hyR).tsum_add (h₂.1 y hy hyR)
    rw [hsum, mul_add]

/-- `P`-convergence respects scalar multiplication. -/
theorem isConvergentTo_smul (P : PowerSeriesMethod) (c : ℝ) {x : ℕ → ℝ} {L : ℝ}
    (h : P.IsConvergentTo x L) :
    P.IsConvergentTo (fun m ↦ c * x m) (c * L) := by
  refine ⟨fun y hy hyR ↦ ?_, ?_⟩
  · simpa only [mul_assoc] using (h.1 y hy hyR).mul_left c
  · refine (h.2.const_mul c).congr' ?_
    filter_upwards with y
    have hsum :
        (∑' m : ℕ, c * x m * P.coeff m * y ^ m) = c * ∑' m : ℕ, x m * P.coeff m * y ^ m := by
      simp_rw [mul_assoc, tsum_mul_left]
    rw [hsum]
    ring

/-- `P`-convergence respects pointwise subtraction. -/
theorem isConvergentTo_sub (P : PowerSeriesMethod) {x₁ x₂ : ℕ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : P.IsConvergentTo x₁ L₁) (h₂ : P.IsConvergentTo x₂ L₂) :
    P.IsConvergentTo (fun m ↦ x₁ m - x₂ m) (L₁ - L₂) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using
    isConvergentTo_add P h₁ (isConvergentTo_smul P (-1) h₂)

/-- A power series method `P` is regular if every convergent real sequence `x` with limit `L`
is `P`-convergent to `L`. -/
@[expose, nolint defsWithUnderscore] def IsRegular (P : PowerSeriesMethod) : Prop :=
  ∀ x : ℕ → ℝ, ∀ L : ℝ, Tendsto x atTop (𝓝 L) → P.IsConvergentTo x L

/-- Definitional unfolding of `PowerSeriesMethod.IsRegular`. -/
theorem isRegular_def (P : PowerSeriesMethod) :
    P.IsRegular ↔ ∀ x : ℕ → ℝ, ∀ L : ℝ, Tendsto x atTop (𝓝 L) → P.IsConvergentTo x L := by rfl

/-- **Boos's regularity theorem**: a power series method `P` is regular if and only if for every
`m : ℕ`, `P.coeff m * y ^ m / P.eval y → 0` as `0 < y → R⁻`. -/
theorem isRegular_iff (P : PowerSeriesMethod) :
    P.IsRegular ↔
      ∀ m : ℕ, Tendsto (fun y : ℝ ↦ (P.coeff m * y ^ m) / P.eval y) P.leftFilter (𝓝 0) := by
  constructor
  · intro hreg m
    let e : ℕ → ℝ := fun k ↦ if k = m then 1 else 0
    have he : Tendsto e atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m + 1, fun k hk ↦ by
        dsimp [e]; rw [eq_comm, ite_eq_right_iff]; intro h; omega⟩)
    refine (hreg e 0 he).2.congr' (Eventually.of_forall fun y ↦ ?_)
    have htsum : (∑' k : ℕ, e k * P.coeff k * y ^ k) = P.coeff m * y ^ m := by
      have hfun : (fun k : ℕ ↦ e k * P.coeff k * y ^ k) =
          fun k : ℕ ↦ if k = m then P.coeff m * y ^ m else 0 := by
        ext k
        by_cases hk : k = m <;> simp [e, hk]
      rw [hfun, tsum_ite_eq]
    simp only [htsum, div_eq_inv_mul]
  · intro hcoord x L hx
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto x hx).exists_norm_le
    have hBx : ∀ m : ℕ, |x m| ≤ B := fun m ↦ by
      simpa only [Real.norm_eq_abs] using hB (x m) ⟨m, rfl⟩
    refine ⟨fun y hy hyR ↦ P.summable_mul_of_abs_le hy.le hyR hBx, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hx) (ε / 3) (by positivity))
    have hhead_lim :
        Tendsto (fun y : ℝ ↦ ∑ m ∈ Finset.range N, |x m - L| * ((P.coeff m * y ^ m) / P.eval y))
          P.leftFilter (𝓝 0) := by
      have hzero : (0 : ℝ) = ∑ m ∈ Finset.range N, |x m - L| * (0 : ℝ) := by simp
      rw [hzero]
      exact tendsto_finsetSum _ fun m _ ↦ (hcoord m).const_mul _
    filter_upwards [P.eventually_mem_Ioo_leftFilter,
      (Metric.tendsto_nhds.1 hhead_lim) (ε / 3) (by positivity)] with y ⟨hy, hyR⟩ hyhead
    have hsum_x := P.summable_mul_of_abs_le hy.le hyR hBx
    have hsum_L : Summable (fun m : ℕ ↦ L * P.coeff m * y ^ m) := by
      simpa only [mul_assoc] using (P.summable_on hy.le hyR).mul_left L
    have hsum_sub : Summable (fun m : ℕ ↦ (x m - L) * P.coeff m * y ^ m) := by
      simpa only [sub_mul] using hsum_x.sub hsum_L
    have heval_pos : 0 < P.eval y := P.eval_pos hy.le hyR
    have hdiff :
        (P.eval y)⁻¹ * (∑' m : ℕ, x m * P.coeff m * y ^ m) - L =
          (P.eval y)⁻¹ * ∑' m : ℕ, (x m - L) * P.coeff m * y ^ m := by
      have hL : (∑' m : ℕ, L * P.coeff m * y ^ m) = L * P.eval y := by
        simp_rw [mul_assoc, tsum_mul_left, eval_def]
      have htsum_sub : (∑' m : ℕ, (x m - L) * P.coeff m * y ^ m) =
          (∑' m : ℕ, x m * P.coeff m * y ^ m) - L * P.eval y := by
        rw [← hL, ← hsum_x.tsum_sub hsum_L]; exact tsum_congr fun m ↦ by ring
      rw [htsum_sub, mul_sub, mul_comm L (P.eval y), ← mul_assoc,
        inv_mul_cancel₀ heval_pos.ne', one_mul]
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.2 heval_pos),
      ← hsum_sub.sum_add_tsum_nat_add N]
    have hsplit :
        |∑ m ∈ Finset.range N, (x m - L) * P.coeff m * y ^ m +
            ∑' k : ℕ, (x (k + N) - L) * P.coeff (k + N) * y ^ (k + N)| ≤
          (∑ m ∈ Finset.range N, |x m - L| * (P.coeff m * y ^ m)) +
            ∑' k : ℕ, |x (k + N) - L| * (P.coeff (k + N) * y ^ (k + N)) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
        rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg (P.coeff_nonneg m) (pow_nonneg hy.le m))]
      · have hnorm := (summable_nat_add_iff N).2 hsum_sub
        refine (norm_tsum_le_tsum_norm hnorm.norm).trans_eq (tsum_congr fun k ↦ ?_)
        rw [Real.norm_eq_abs, mul_assoc, abs_mul,
          abs_of_nonneg (mul_nonneg (P.coeff_nonneg (k + N)) (pow_nonneg hy.le (k + N)))]
    have hhead_lt :
        (P.eval y)⁻¹ * ∑ m ∈ Finset.range N, |x m - L| * (P.coeff m * y ^ m) < ε / 3 := by
      have hhead_eq : (P.eval y)⁻¹ * ∑ m ∈ Finset.range N, |x m - L| * (P.coeff m * y ^ m) =
          ∑ m ∈ Finset.range N, |x m - L| * ((P.coeff m * y ^ m) / P.eval y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [div_eq_mul_inv]; ring
      rw [hhead_eq]; rw [Real.dist_eq, sub_zero] at hyhead; exact (le_abs_self _).trans_lt hyhead
    have htail_le :
        (P.eval y)⁻¹ * ∑' k : ℕ, |x (k + N) - L| * (P.coeff (k + N) * y ^ (k + N)) ≤ ε / 3 := by
      have hdom := ((summable_nat_add_iff N).2 (P.summable_on hy.le hyR)).mul_left (ε / 3)
      have hsub_abs : Summable (fun k : ℕ ↦ |x (k + N) - L| * (P.coeff (k + N) * y ^ (k + N))) := by
        refine ((summable_nat_add_iff N).2 hsum_sub).norm.congr fun k ↦ ?_
        rw [Real.norm_eq_abs, mul_assoc, abs_mul,
          abs_of_nonneg (mul_nonneg (P.coeff_nonneg (k + N)) (pow_nonneg hy.le (k + N)))]
      have htsum_tail : (∑' k : ℕ, |x (k + N) - L| * (P.coeff (k + N) * y ^ (k + N))) ≤
          (ε / 3) * ∑' k : ℕ, P.coeff (k + N) * y ^ (k + N) := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k ↦ ?_) hsub_abs hdom
        exact mul_le_mul_of_nonneg_right
          ((Real.dist_eq _ _ ▸ hN (k + N) (Nat.le_add_left N k)).le)
          (mul_nonneg (P.coeff_nonneg (k + N)) (pow_nonneg hy.le (k + N)))
      have htail_sum_le : (∑' k : ℕ, P.coeff (k + N) * y ^ (k + N)) ≤ P.eval y := by
        rw [eval_def, ← (P.summable_on hy.le hyR).sum_add_tsum_nat_add N]
        linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range N) ↦
          mul_nonneg (P.coeff_nonneg m) (pow_nonneg hy.le m)]
      calc (P.eval y)⁻¹ * ∑' k : ℕ, |x (k + N) - L| * (P.coeff (k + N) * y ^ (k + N))
          ≤ (P.eval y)⁻¹ * ((ε / 3) * ∑' k : ℕ, P.coeff (k + N) * y ^ (k + N)) :=
              mul_le_mul_of_nonneg_left htsum_tail (inv_nonneg.2 heval_pos.le)
        _ ≤ (P.eval y)⁻¹ * ((ε / 3) * P.eval y) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htail_sum_le (by positivity)) (inv_nonneg.2 heval_pos.le)
        _ = ε / 3 := by rw [mul_left_comm, inv_mul_cancel₀ heval_pos.ne', mul_one]
    calc (P.eval y)⁻¹ * |∑ m ∈ Finset.range N, (x m - L) * P.coeff m * y ^ m +
          ∑' k : ℕ, (x (k + N) - L) * P.coeff (k + N) * y ^ (k + N)|
        ≤ (P.eval y)⁻¹ * ((∑ m ∈ Finset.range N, |x m - L| * (P.coeff m * y ^ m)) +
            ∑' k : ℕ, |x (k + N) - L| * (P.coeff (k + N) * y ^ (k + N))) :=
            mul_le_mul_of_nonneg_left hsplit (inv_nonneg.2 heval_pos.le)
      _ = (P.eval y)⁻¹ * (∑ m ∈ Finset.range N, |x m - L| * (P.coeff m * y ^ m)) +
            (P.eval y)⁻¹ * ∑' k : ℕ, |x (k + N) - L| * (P.coeff (k + N) * y ^ (k + N)) := by
            rw [mul_add]
      _ < ε / 3 + ε / 3 := add_lt_add_of_lt_of_le hhead_lt htail_le
      _ < ε := by linarith

/-- For any regular power series method `P`, `P.eval y → ∞` along `P.leftFilter`. -/
theorem tendsto_eval_atTop_of_isRegular (P : PowerSeriesMethod) (hP : P.IsRegular) :
    Tendsto P.eval P.leftFilter atTop := by
  have h0 := (P.isRegular_iff.1 hP) 0
  simp only [pow_zero, mul_one] at h0
  rw [tendsto_atTop]
  intro M
  set M' : ℝ := max 1 M
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  filter_upwards [P.eventually_mem_Ioo_leftFilter,
    h0.eventually (gt_mem_nhds (div_pos P.coeff_zero_pos hM'_pos))] with y ⟨hy, hyR⟩ hy_lt
  have heval_pos : 0 < P.eval y := P.eval_pos hy.le hyR
  have hlt : M' < P.eval y := by
    rw [div_lt_div_iff₀ heval_pos hM'_pos] at hy_lt
    nlinarith [P.coeff_zero_pos]
  exact (le_max_right 1 M).trans hlt.le

/-- Every non-polynomial Borel-type power series method (`P.radius = ⊤` with infinitely many
strictly positive coefficients) is automatically regular. -/
theorem isRegular_of_radius_eq_top_of_frequently_pos (P : PowerSeriesMethod) (hR : P.radius = ⊤)
    (hfreq : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 0 < P.coeff m) :
    P.IsRegular := by
  rw [P.isRegular_iff]
  intro m
  obtain ⟨k, hk_ge, hk_pos⟩ := hfreq (m + 1)
  have hk_gt : m < k := hk_ge
  rw [P.leftFilter_eq_atTop_of_eq_top hR]
  refine squeeze_zero' (g := fun y : ℝ ↦ P.coeff m / (P.coeff k * y ^ (k - m)))
    (eventually_atTop.2 ⟨1, fun y hy ↦ by
      have hyR : ENNReal.ofReal y < P.radius := hR ▸ ENNReal.ofReal_lt_top
      exact div_nonneg (mul_nonneg (P.coeff_nonneg m) (pow_nonneg (by linarith) m))
        (P.eval_pos (by linarith) hyR).le⟩)
    (eventually_atTop.2 ⟨1, fun y hy ↦ ?_⟩) ?_
  · have hy_pos : 0 < y := by linarith
    have hyR : ENNReal.ofReal y < P.radius := hR ▸ ENNReal.ofReal_lt_top
    have hk_le_eval : P.coeff k * y ^ k ≤ P.eval y := P.coeff_mul_pow_le_eval hy_pos.le hyR k
    have hdiv :
        (P.coeff m * y ^ m) / P.eval y ≤ (P.coeff m * y ^ m) / (P.coeff k * y ^ k) :=
      div_le_div_of_nonneg_left (mul_nonneg (P.coeff_nonneg m) (pow_nonneg hy_pos.le m))
        (mul_pos hk_pos (pow_pos hy_pos k)) hk_le_eval
    refine hdiv.trans_eq ?_
    have hpow : y ^ k = y ^ m * y ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hk_gt.le]
    rw [hpow]
    field_simp [hk_pos.ne', (pow_ne_zero m hy_pos.ne')]
  · have hpow_atTop : Tendsto (fun y : ℝ ↦ y ^ (k - m)) atTop atTop :=
      tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hk_gt)
    exact tendsto_const_nhds.div_atTop (hpow_atTop.const_mul_atTop hk_pos)

end PowerSeriesMethod

/-! ### Abel and Borel Power Series Methods -/

/-- The Abel power series method (`ρ_m = 1`, `R = 1`). -/
@[expose, nolint defsWithUnderscore] noncomputable def abelMethod : PowerSeriesMethod where
  coeff _ := 1
  radius := 1
  radius_pos := zero_lt_one
  coeff_zero_pos := zero_lt_one
  coeff_nonneg _ := zero_le_one
  summable_on hy hy1 := by
    have hy_lt : _ < (1 : ℝ) := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 (by simpa using hy1)
    simpa only [one_mul] using summable_geometric_of_lt_one hy hy_lt

/-- Unfolding of `abelMethod.coeff`. -/
@[simp, grind =]
theorem abelMethod_coeff (m : ℕ) : abelMethod.coeff m = 1 := rfl

/-- Unfolding of `abelMethod.radius`. -/
@[simp, grind =]
theorem abelMethod_radius : abelMethod.radius = 1 := rfl

/-- For `0 ≤ y < 1`, `abelMethod.eval y = (1 - y)⁻¹`. -/
theorem abelMethod_eval {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    abelMethod.eval y = (1 - y)⁻¹ := by
  rw [PowerSeriesMethod.eval_def]; simp only [abelMethod_coeff, one_mul]
  exact tsum_geometric_of_lt_one hy0 hy1

/-- The left-approach filter of `abelMethod` is `𝓝[<] 1`. -/
theorem abelMethod_leftFilter : abelMethod.leftFilter = 𝓝[<] 1 := by
  simpa only [abelMethod_radius, ENNReal.toReal_one] using
    abelMethod.leftFilter_eq_nhdsWithin_Iio ENNReal.one_ne_top

/-- The Abel power series method is regular. -/
theorem abelMethod_isRegular : abelMethod.IsRegular := by
  rw [PowerSeriesMethod.isRegular_iff]
  intro m; rw [abelMethod_leftFilter]
  have hlim : Tendsto (fun y : ℝ ↦ (1 - y) * y ^ m) (𝓝[<] 1) (𝓝 ((1 - 1) * (1 : ℝ) ^ m)) :=
    ((continuous_const.sub continuous_id).mul (continuous_id.pow m)).continuousWithinAt
  simp only [sub_self, one_pow, zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y ⟨hy0, hy1⟩
  rw [abelMethod_coeff, one_mul, abelMethod_eval hy0.le hy1, div_inv_eq_mul, mul_comm]

/-- Characterization of Abel convergence matching `(1 - y) * ∑' m, x m * y ^ m → L` as
`0 < y → 1⁻`. -/
theorem abelMethod_isConvergentTo_iff (x : ℕ → ℝ) (L : ℝ) :
    abelMethod.IsConvergentTo x L ↔
      (∀ y : ℝ, 0 < y → y < 1 → Summable (fun m : ℕ ↦ x m * y ^ m)) ∧
      Tendsto (fun y : ℝ ↦ (1 - y) * ∑' m : ℕ, x m * y ^ m) (𝓝[<] 1) (𝓝 L) := by
  rw [PowerSeriesMethod.isConvergentTo_def, abelMethod_leftFilter]
  have hsum_iff :
      (∀ y : ℝ, 0 < y → ENNReal.ofReal y < abelMethod.radius →
        Summable (fun m : ℕ ↦ x m * abelMethod.coeff m * y ^ m)) ↔
      (∀ y : ℝ, 0 < y → y < 1 → Summable (fun m : ℕ ↦ x m * y ^ m)) := by
    refine ⟨fun h y hy0 hy1 ↦ ?_, fun h y hy0 hyR ↦ ?_⟩
    · have hyR : ENNReal.ofReal y < abelMethod.radius := by
        simpa [abelMethod_radius] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hy1
      simpa only [abelMethod_coeff, mul_one] using h y hy0 hyR
    · have hy1 : y < 1 :=
        (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 (by simpa [abelMethod_radius] using hyR)
      simpa only [abelMethod_coeff, mul_one] using h y hy0 hy1
  have htend_iff :
      Tendsto (fun y : ℝ ↦ (abelMethod.eval y)⁻¹ * ∑' m : ℕ, x m * abelMethod.coeff m * y ^ m)
        (𝓝[<] 1) (𝓝 L) ↔
      Tendsto (fun y : ℝ ↦ (1 - y) * ∑' m : ℕ, x m * y ^ m) (𝓝[<] 1) (𝓝 L) := by
    refine tendsto_congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y ⟨hy0, hy1⟩
    simp only [abelMethod_coeff, mul_one, abelMethod_eval hy0.le hy1, inv_inv]
  exact and_congr hsum_iff htend_iff

/-- The Borel power series method (`ρ_m = (m!)⁻¹`, `R = ∞`). -/
@[expose, nolint defsWithUnderscore] noncomputable def borelMethod : PowerSeriesMethod where
  coeff m := (m ! : ℝ)⁻¹
  radius := ⊤
  radius_pos := bot_lt_top
  coeff_zero_pos := by simp
  coeff_nonneg m := by positivity
  summable_on {y} _ _ := by
    simpa only [div_eq_inv_mul, mul_comm (y ^ _)] using Real.summable_pow_div_factorial y

/-- Unfolding of `borelMethod.coeff`. -/
@[simp, grind =]
theorem borelMethod_coeff (m : ℕ) : borelMethod.coeff m = (m ! : ℝ)⁻¹ := rfl

/-- Unfolding of `borelMethod.radius`. -/
@[simp, grind =]
theorem borelMethod_radius : borelMethod.radius = ⊤ := rfl

/-- For every `y : ℝ`, `borelMethod.eval y = Real.exp y`. -/
theorem borelMethod_eval (y : ℝ) : borelMethod.eval y = Real.exp y := by
  rw [PowerSeriesMethod.eval_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact tsum_congr fun m ↦ by simp only [borelMethod_coeff, div_eq_inv_mul, mul_comm]

/-- The left-approach filter of `borelMethod` is `atTop`. -/
theorem borelMethod_leftFilter : borelMethod.leftFilter = atTop :=
  borelMethod.leftFilter_eq_atTop_of_eq_top rfl

/-- The Borel power series method is regular. -/
theorem borelMethod_isRegular : borelMethod.IsRegular :=
  PowerSeriesMethod.isRegular_of_radius_eq_top_of_frequently_pos borelMethod rfl fun N ↦
    ⟨N, le_rfl, inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos N))⟩

/-- Characterization of Borel convergence matching `exp (-y) * ∑' m, (x m / m!) * y ^ m → L`
as `y → ∞`. -/
theorem borelMethod_isConvergentTo_iff (x : ℕ → ℝ) (L : ℝ) :
    borelMethod.IsConvergentTo x L ↔
      (∀ y : ℝ, 0 < y → Summable (fun m : ℕ ↦ x m / (m ! : ℝ) * y ^ m)) ∧
      Tendsto (fun y : ℝ ↦ Real.exp (-y) * ∑' m : ℕ, x m / (m ! : ℝ) * y ^ m)
        atTop (𝓝 L) := by
  rw [PowerSeriesMethod.isConvergentTo_def, borelMethod_leftFilter]
  simp only [borelMethod_radius, ENNReal.ofReal_lt_top, true_implies, borelMethod_coeff,
    div_eq_mul_inv, borelMethod_eval, ← Real.exp_neg]

/-! ### Nonnegative Abel-to-1 Sequence Failing Borel Convergence -/

/-- A nonnegative sequence with sparse polynomial-exponential spikes at `4^k` (`k ≥ 1`) that is
strongly Abel convergent to `1` but unbounded under the Borel transform. -/
@[expose, nolint defsWithUnderscore] noncomputable def nonBorelAbelSeq (m : ℕ) : ℝ :=
  if 1 < m ∧ m = 4 ^ Nat.log 4 m then 1 + (3 : ℝ) ^ Nat.log 4 m else 1

/-- Lower bound `1 ≤ nonBorelAbelSeq m`. -/
theorem nonBorelAbelSeq_ge_one (m : ℕ) : 1 ≤ nonBorelAbelSeq m := by
  unfold nonBorelAbelSeq
  split_ifs <;> linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Nat.log 4 m)]

/-- Nonnegativity `0 ≤ nonBorelAbelSeq m`. -/
theorem nonBorelAbelSeq_nonneg (m : ℕ) : 0 ≤ nonBorelAbelSeq m :=
  zero_le_one.trans (nonBorelAbelSeq_ge_one m)

/-- Value of `nonBorelAbelSeq` at `4 ^ k` for `k ≥ 1`. -/
theorem nonBorelAbelSeq_pow_four {k : ℕ} (hk : 1 ≤ k) :
    nonBorelAbelSeq (4 ^ k) = 1 + (3 : ℝ) ^ k := by
  have hlog : Nat.log 4 (4 ^ k) = k := Nat.log_pow (by norm_num) k
  have hgt : 1 < 4 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  simp [nonBorelAbelSeq, hlog, hgt]

private lemma nonBorelAbelSeq_sub_one_eq (m : ℕ) :
    nonBorelAbelSeq m - 1 =
      if 1 < m ∧ m = 4 ^ Nat.log 4 m then (3 : ℝ) ^ Nat.log 4 m else 0 := by
  unfold nonBorelAbelSeq
  split_ifs <;> ring

private lemma nonBorelAbelSeq_sub_one_nonneg (m : ℕ) : 0 ≤ nonBorelAbelSeq m - 1 :=
  sub_nonneg.2 (nonBorelAbelSeq_ge_one m)

private lemma nonBorelAbelSeq_sub_one_le_cast (m : ℕ) : nonBorelAbelSeq m - 1 ≤ (m : ℝ) := by
  rw [nonBorelAbelSeq_sub_one_eq]
  split_ifs with h
  · have h34 : (3 : ℝ) ^ Nat.log 4 m ≤ (4 : ℝ) ^ Nat.log 4 m := by gcongr; norm_num
    have hm_eq : (m : ℝ) = (4 : ℝ) ^ Nat.log 4 m := by exact_mod_cast h.2
    linarith
  · exact Nat.cast_nonneg m

private lemma summable_nat_cast_mul_pow {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable (fun m : ℕ ↦ (m : ℝ) * y ^ m) := by
  by_cases hyz : y = 0
  · subst hyz
    exact (summable_zero (α := ℝ) (β := ℕ)).congr fun m ↦ by cases m <;> simp
  refine summable_of_ratio_norm_eventually_le (r := (1 + y) / 2) (by linarith) ?_
  have hlim : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * y) atTop (𝓝 (1 * y)) := by
    have hfrac : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
      have hdiv : (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) =ᶠ[atTop]
          fun m : ℕ ↦ 1 + ((m : ℝ))⁻¹ :=
        eventually_atTop.2 ⟨1, fun m hm ↦ by
          field_simp [Nat.cast_ne_zero.2 (by omega : m ≠ 0)]⟩
      refine Tendsto.congr' hdiv.symm ?_
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [add_zero, Function.comp_def] using h1
    exact (hfrac.congr fun m ↦ by simp [Nat.cast_add_one]).mul_const y
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually (gt_mem_nhds (by linarith : 1 * y < (1 + y) / 2))] with m hm hlt
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy0 _)),
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy0 _)),
    pow_succ]
  have hle : ((m + 1 : ℕ) : ℝ) * (y ^ m * y) =
      ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) * y) * ((m : ℝ) * y ^ m) := by
    field_simp [hm_pos.ne']
  rw [hle]
  exact mul_le_mul_of_nonneg_right hlt.le (mul_nonneg hm_pos.le (pow_nonneg hy0 m))

/-- Summability of `|nonBorelAbelSeq m - 1| * y ^ m` on `[0, 1)`. -/
theorem summable_abs_nonBorelAbelSeq_sub_one_mul_pow {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable (fun m : ℕ ↦ |nonBorelAbelSeq m - 1| * y ^ m) := by
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hy0 m))
    (fun m ↦ ?_) (summable_nat_cast_mul_pow hy0 hy1)
  rw [abs_of_nonneg (nonBorelAbelSeq_sub_one_nonneg m)]
  exact mul_le_mul_of_nonneg_right (nonBorelAbelSeq_sub_one_le_cast m) (pow_nonneg hy0 m)

private lemma pow_le_four_div_sq_mul_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    (1 - r) ^ n ≤ 4 / ((n : ℝ) ^ 2 * r ^ 2) := by
  have hy_nonneg : 0 ≤ 1 - r := by linarith
  have hinv_le : 1 - r ≤ (1 + r)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hpow_le : (1 - r) ^ n ≤ ((1 + r) ^ n)⁻¹ := by
    rw [← inv_pow]; exact pow_le_pow_left₀ hy_nonneg hinv_le n
  have hbin : (n.choose 2 : ℝ) * r ^ 2 ≤ (1 + r) ^ n := by
    rw [add_comm 1 r, add_pow]
    refine (Finset.single_le_sum (f := fun i : ℕ ↦ r ^ i * 1 ^ (n - i) * (n.choose i : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.2 (by omega : 2 < n + 1))).trans_eq' ?_
    simp [mul_comm]
  have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num)]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
    rw [Nat.cast_mul, hn1, Nat.cast_ofNat]
    have hnn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlow : (n : ℝ) ^ 2 * r ^ 2 / 4 ≤ (1 + r) ^ n := by
    calc (n : ℝ) ^ 2 * r ^ 2 / 4 = ((n : ℝ) ^ 2 / 4) * r ^ 2 := by ring
      _ ≤ (n.choose 2 : ℝ) * r ^ 2 := mul_le_mul_of_nonneg_right hchoose_ge (sq_nonneg r)
      _ ≤ (1 + r) ^ n := hbin
  have hlow_pos : 0 < (n : ℝ) ^ 2 * r ^ 2 / 4 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega); positivity
  refine hpow_le.trans ((inv_anti₀ hlow_pos hlow).trans_eq ?_)
  field_simp

/-- Strong Abel convergence of `nonBorelAbelSeq` to `1`: `(1 - y) * ∑' m, |α_m - 1| * y ^ m → 0`
as `0 < y → 1⁻`. -/
theorem tendsto_one_sub_mul_tsum_abs_nonBorelAbelSeq_sub_one :
    Tendsto (fun y : ℝ ↦ (1 - y) * ∑' m : ℕ, |nonBorelAbelSeq m - 1| * y ^ m)
      (𝓝[<] 1) (𝓝 0) := by
  let K : ℝ → ℕ := fun y ↦ Nat.log 4 ⌊(1 - y)⁻¹⌋₊
  have hK_top : Tendsto K (𝓝[<] 1) atTop := by
    have hr_pos : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (by filter_upwards [self_mem_nhdsWithin] with y hy; exact sub_pos.2 hy)
      have hc : Continuous (fun y : ℝ ↦ 1 - y) := continuous_const.sub continuous_id
      simpa only [sub_self] using
        (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hfloor_top : Tendsto (fun y : ℝ ↦ ⌊(1 - y)⁻¹⌋₊) (𝓝[<] 1) atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp hr_pos)
    rw [tendsto_atTop] at hfloor_top ⊢
    intro M
    filter_upwards [hfloor_top (4 ^ M)] with y hy
    exact (Nat.le_log_iff_pow_le (by norm_num) (by
      have : 0 < 4 ^ M := pow_pos (by norm_num) M; omega)).2 hy
  have hupper_lim :
      Tendsto (fun y : ℝ ↦ (13 / 2 : ℝ) * (3 / 4 : ℝ) ^ K y) (𝓝[<] 1) (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (13 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (3 / 4 : ℝ) < 1)).const_mul (13 / 2 : ℝ)
    exact hpow.comp hK_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y ⟨hy0, hy1⟩
    exact mul_nonneg (sub_pos.2 hy1).le
      (tsum_nonneg fun m ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hy0.le m))
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (3 / 4 : ℝ) < 1)] with y ⟨hy34, hy1⟩
    have hy0 : 0 ≤ y := by linarith
    set r : ℝ := 1 - y
    have hr_pos : 0 < r := sub_pos.2 hy1
    have hr1 : r < 1 := by linarith
    have hr_inv_gt4 : 4 < r⁻¹ := by
      rw [← one_div, lt_div_iff₀ hr_pos]; dsimp [r]; linarith
    have hfloor_ge4 : 4 ≤ ⌊r⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hr_inv_gt4.le)
    have hpow_le_r_inv : (4 : ℝ) ^ K y ≤ r⁻¹ := by
      have hnat : 4 ^ K y ≤ ⌊r⁻¹⌋₊ :=
        Nat.pow_log_le_self 4 (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hfloor_ge4))
      have hcast : ((4 ^ K y : ℕ) : ℝ) ≤ (⌊r⁻¹⌋₊ : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        hcast.trans (Nat.floor_le (inv_pos.2 hr_pos).le)
    have hr_inv_lt_pow : r⁻¹ < (4 : ℝ) ^ (K y + 1) := by
      have hnat1 : ⌊r⁻¹⌋₊ + 1 ≤ 4 ^ (K y + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊r⁻¹⌋₊
      have hcast : (⌊r⁻¹⌋₊ : ℝ) + 1 ≤ ((4 ^ (K y + 1) : ℕ) : ℝ) := by exact_mod_cast hnat1
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.lt_floor_add_one r⁻¹).trans_le hcast
    let idx : ℕ → ℕ := fun k ↦ 4 ^ (k + 1)
    have hidx_inj : Function.Injective idx := fun k₁ k₂ h ↦ by
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 4) h; omega
    let g : ℕ → ℝ := fun m ↦ |nonBorelAbelSeq m - 1| * y ^ m
    let f : ℕ → ℝ := fun k ↦ (3 : ℝ) ^ (k + 1) * y ^ (4 ^ (k + 1))
    have hg_sum : Summable g := summable_abs_nonBorelAbelSeq_sub_one_mul_pow hy0 hy1
    have hfg : ∀ k : ℕ, g (idx k) = f k := fun k ↦ by
      simp only [g, f, idx, nonBorelAbelSeq_pow_four (by omega : 1 ≤ k + 1), add_sub_cancel_left]
      rw [abs_of_nonneg (by positivity)]
    have hg_out : ∀ m : ℕ, m ∉ Set.range idx → g m = 0 := fun m hm ↦ by
      dsimp [g]
      rw [abs_of_nonneg (nonBorelAbelSeq_sub_one_nonneg m), nonBorelAbelSeq_sub_one_eq]
      split_ifs with h
      · exfalso
        apply hm
        have hlog_pos : 1 ≤ Nat.log 4 m := by
          by_contra h0
          have hm1 : m = 1 := by rw [h.2, (by omega : Nat.log 4 m = 0), pow_zero]
          omega
        exact ⟨Nat.log 4 m - 1, by simp only [idx, Nat.sub_add_cancel hlog_pos, ← h.2]⟩
      · simp
    have htsum_eq : ∑' m : ℕ, g m = ∑' k : ℕ, f k :=
      ((hidx_inj.hasSum_iff hg_out).2 hg_sum.hasSum |>.congr_fun
        fun k ↦ (hfg k).symm).tsum_eq.symm
    have hf_sum : Summable f := ((hidx_inj.summable_iff hg_out).2 hg_sum).congr hfg
    rw [htsum_eq, ← hf_sum.sum_add_tsum_nat_add (K y)]
    have hhead : r * ∑ k ∈ Finset.range (K y), f k ≤ (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ K y := by
      have hsum_le : ∑ k ∈ Finset.range (K y), f k ≤ (3 / 2 : ℝ) * (3 : ℝ) ^ K y := by
        calc ∑ k ∈ Finset.range (K y), f k
            ≤ ∑ k ∈ Finset.range (K y), (3 : ℝ) ^ (k + 1) := Finset.sum_le_sum fun k _ ↦
                mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy0 hy1.le)
          _ = 3 * ∑ k ∈ Finset.range (K y), (3 : ℝ) ^ k := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
          _ ≤ (3 / 2 : ℝ) * (3 : ℝ) ^ K y := by
                have hgeom := mul_geom_sum (3 : ℝ) (K y); linarith
      have hr_le : r ≤ (4 : ℝ)⁻¹ ^ K y := by
        rw [inv_pow]; exact (le_inv_comm₀ hr_pos (by positivity)).2 hpow_le_r_inv
      calc r * ∑ k ∈ Finset.range (K y), f k
          ≤ r * ((3 / 2 : ℝ) * (3 : ℝ) ^ K y) := mul_le_mul_of_nonneg_left hsum_le hr_pos.le
        _ ≤ (4 : ℝ)⁻¹ ^ K y * ((3 / 2 : ℝ) * (3 : ℝ) ^ K y) :=
            mul_le_mul_of_nonneg_right hr_le (by positivity)
        _ = (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ K y := by rw [← mul_left_comm, ← mul_pow]; norm_num
    have htail_dom : Summable (fun j : ℕ ↦ (4 / r ^ 2) * (3 / 16 : ℝ) ^ (j + K y + 1)) := by
      have hgeo := (summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (3 / 16 : ℝ) < 1)).mul_left ((4 / r ^ 2) * (3 / 16 : ℝ) ^ (K y + 1))
      exact hgeo.congr fun j ↦ by
        rw [show j + K y + 1 = (K y + 1) + j by omega, pow_add]; ring
    have htail : r * ∑' j : ℕ, f (j + K y) ≤ 5 * (3 / 4 : ℝ) ^ K y := by
      have hterm_le : ∀ j : ℕ, f (j + K y) ≤ (4 / r ^ 2) * (3 / 16 : ℝ) ^ (j + K y + 1) := by
        intro j
        have hn2 : 2 ≤ 4 ^ (j + K y + 1) :=
          le_trans (by norm_num) (Nat.le_self_pow (by omega : j + K y + 1 ≠ 0) 4)
        have hy_pow := pow_le_four_div_sq_mul_sq hr_pos hr1 hn2
        rw [show (1 - r) ^ (4 ^ (j + K y + 1)) = y ^ (4 ^ (j + K y + 1)) by simp [r]] at hy_pow
        have h16 : ((4 ^ (j + K y + 1) : ℕ) : ℝ) ^ 2 = (16 : ℝ) ^ (j + K y + 1) := by
          push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h16] at hy_pow
        calc f (j + K y)
            = (3 : ℝ) ^ (j + K y + 1) * y ^ (4 ^ (j + K y + 1)) := rfl
          _ ≤ (3 : ℝ) ^ (j + K y + 1) * (4 / ((16 : ℝ) ^ (j + K y + 1) * r ^ 2)) :=
              mul_le_mul_of_nonneg_left hy_pow (by positivity)
          _ = (4 / r ^ 2) * (3 / 16 : ℝ) ^ (j + K y + 1) := by
              rw [div_pow]; field_simp
      have hsum_tail_le :=
        Summable.tsum_le_tsum hterm_le ((summable_nat_add_iff (K y)).2 hf_sum) htail_dom
      have htail_eval : (∑' j : ℕ, (4 / r ^ 2) * (3 / 16 : ℝ) ^ (j + K y + 1)) =
          (64 / 13 : ℝ) * r⁻¹ ^ 2 * (3 / 16 : ℝ) ^ (K y + 1) := by
        have hfact : (fun j : ℕ ↦ (4 / r ^ 2) * (3 / 16 : ℝ) ^ (j + K y + 1)) =
            fun j : ℕ ↦ ((4 / r ^ 2) * (3 / 16 : ℝ) ^ (K y + 1)) * (3 / 16 : ℝ) ^ j := by
          ext j; rw [show j + K y + 1 = (K y + 1) + j by omega, pow_add]; ring
        rw [hfact, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        field_simp; norm_num
      have hr_bound : r * ((64 / 13 : ℝ) * r⁻¹ ^ 2 * (3 / 16 : ℝ) ^ (K y + 1)) ≤
          (64 / 13 : ℝ) * (3 / 4 : ℝ) ^ (K y + 1) := by
        have hsq : r * r⁻¹ ^ 2 = r⁻¹ := by field_simp [hr_pos.ne']
        have hlt_pow : r⁻¹ ≤ (4 : ℝ) ^ (K y + 1) := hr_inv_lt_pow.le
        calc r * ((64 / 13 : ℝ) * r⁻¹ ^ 2 * (3 / 16 : ℝ) ^ (K y + 1))
            = (64 / 13 : ℝ) * (r * r⁻¹ ^ 2) * (3 / 16 : ℝ) ^ (K y + 1) := by ring
          _ = (64 / 13 : ℝ) * r⁻¹ * (3 / 16 : ℝ) ^ (K y + 1) := by rw [hsq]
          _ ≤ (64 / 13 : ℝ) * (4 : ℝ) ^ (K y + 1) * (3 / 16 : ℝ) ^ (K y + 1) := by gcongr
          _ = (64 / 13 : ℝ) * (3 / 4 : ℝ) ^ (K y + 1) := by rw [mul_assoc, ← mul_pow]; norm_num
      have hpow_le : (64 / 13 : ℝ) * (3 / 4 : ℝ) ^ (K y + 1) ≤ 5 * (3 / 4 : ℝ) ^ K y :=
        mul_le_mul (by norm_num) (by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (K y)])
          (by positivity) (by norm_num)
      calc r * ∑' j : ℕ, f (j + K y)
          ≤ r * ∑' j : ℕ, (4 / r ^ 2) * (3 / 16 : ℝ) ^ (j + K y + 1) :=
              mul_le_mul_of_nonneg_left hsum_tail_le hr_pos.le
        _ = r * ((64 / 13 : ℝ) * r⁻¹ ^ 2 * (3 / 16 : ℝ) ^ (K y + 1)) := by rw [htail_eval]
        _ ≤ (64 / 13 : ℝ) * (3 / 4 : ℝ) ^ (K y + 1) := hr_bound
        _ ≤ 5 * (3 / 4 : ℝ) ^ K y := hpow_le
    calc (1 - y) * (∑ k ∈ Finset.range (K y), f k + ∑' j : ℕ, f (j + K y))
        = r * ∑ k ∈ Finset.range (K y), f k + r * ∑' j : ℕ, f (j + K y) := by
            change r * (_ + _) = _; rw [mul_add]
      _ ≤ (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ K y + 5 * (3 / 4 : ℝ) ^ K y := add_le_add hhead htail
      _ = (13 / 2 : ℝ) * (3 / 4 : ℝ) ^ K y := by ring

/-- The sequence `nonBorelAbelSeq` is Abel convergent to `1`. -/
theorem abelMethod_isConvergentTo_nonBorelAbelSeq :
    abelMethod.IsConvergentTo nonBorelAbelSeq 1 := by
  rw [abelMethod_isConvergentTo_iff]
  refine ⟨fun y hy0 hy1 ↦ ?_, ?_⟩
  · have h1 : Summable (fun m : ℕ ↦ (nonBorelAbelSeq m - 1) * y ^ m) :=
      (summable_abs_nonBorelAbelSeq_sub_one_mul_pow hy0.le hy1).congr fun m ↦ by
        rw [abs_of_nonneg (nonBorelAbelSeq_sub_one_nonneg m)]
    simpa only [sub_mul, one_mul, sub_add_cancel] using
      h1.add (summable_geometric_of_lt_one hy0.le hy1)
  · have hadd : Tendsto (fun y : ℝ ↦ (1 - y) * ∑' m : ℕ, |nonBorelAbelSeq m - 1| * y ^ m + 1)
        (𝓝[<] 1) (𝓝 (0 + 1)) :=
      tendsto_one_sub_mul_tsum_abs_nonBorelAbelSeq_sub_one.add tendsto_const_nhds
    simp only [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y ⟨hy0, hy1⟩
    have hgeom : Summable (fun m : ℕ ↦ y ^ m) := summable_geometric_of_lt_one hy0.le hy1
    have h1 : Summable (fun m : ℕ ↦ (nonBorelAbelSeq m - 1) * y ^ m) :=
      (summable_abs_nonBorelAbelSeq_sub_one_mul_pow hy0.le hy1).congr fun m ↦ by
        rw [abs_of_nonneg (nonBorelAbelSeq_sub_one_nonneg m)]
    have htot : Summable (fun m : ℕ ↦ nonBorelAbelSeq m * y ^ m) := by
      simpa only [sub_mul, one_mul, sub_add_cancel] using h1.add hgeom
    have htsum_sub : (∑' m : ℕ, |nonBorelAbelSeq m - 1| * y ^ m) =
        (∑' m : ℕ, nonBorelAbelSeq m * y ^ m) - ∑' m : ℕ, y ^ m := by
      rw [← htot.tsum_sub hgeom]
      exact tsum_congr fun m ↦ by rw [abs_of_nonneg (nonBorelAbelSeq_sub_one_nonneg m)]; ring
    rw [htsum_sub, tsum_geometric_of_lt_one hy0.le hy1, mul_sub,
      mul_inv_cancel₀ (sub_pos.2 hy1).ne', sub_add_cancel]

private lemma factorial_le_exp_mul_sqrt_mul_pow (n : ℕ) (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hanti : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    rw [show n = (n - 1) + 1 by omega]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hanti
  have hden_pos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; positivity
  refine ((div_le_iff₀ hden_pos).1 hanti).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num) (n : ℝ)]
  field_simp [(by positivity : Real.sqrt 2 ≠ 0)]

/-- The sequence `nonBorelAbelSeq` is not Borel convergent to any finite real number `L`. -/
theorem not_borelMethod_isConvergentTo_nonBorelAbelSeq (L : ℝ) :
    ¬ borelMethod.IsConvergentTo nonBorelAbelSeq L := by
  intro hconv
  rw [borelMethod_isConvergentTo_iff] at hconv
  have hlim := hconv.2.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))
  have hupper : ∀ᶠ k : ℕ in atTop,
      Real.exp (-((4 : ℝ) ^ k)) *
          ∑' m : ℕ, nonBorelAbelSeq m / (m ! : ℝ) * ((4 : ℝ) ^ k) ^ m < |L| + 1 :=
    hlim.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self L) (lt_add_one |L|)))
  have hpow_top : Tendsto (fun k : ℕ ↦ (Real.exp 1)⁻¹ * (3 / 2 : ℝ) ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).const_mul_atTop
      (inv_pos.2 (Real.exp_pos 1))
  obtain ⟨k, hk1, hk_upper, hk_lower⟩ :=
    (eventually_ge_atTop 1 |>.and (hupper.and (hpow_top.eventually_gt_atTop (|L| + 1)))).exists
  set n : ℕ := 4 ^ k
  have hn_ge1 : 1 ≤ n := Nat.one_le_pow k 4 (by norm_num)
  have hy_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_ge1
  have hsum_n : Summable (fun m : ℕ ↦ nonBorelAbelSeq m / (m ! : ℝ) * (n : ℝ) ^ m) := by
    simpa only [n, Nat.cast_pow, Nat.cast_ofNat] using hconv.1 ((4 : ℝ) ^ k) (by positivity)
  have hterm_le_tsum := hsum_n.le_tsum n fun m _ ↦
    mul_nonneg (div_nonneg (nonBorelAbelSeq_nonneg m) (Nat.cast_nonneg _)) (pow_nonneg hy_pos.le m)
  have hsqrt_n : Real.sqrt (n : ℝ) = (2 : ℝ) ^ k := by
    have hn_eq : (n : ℝ) = ((2 : ℝ) ^ k) ^ 2 := by
      simp only [n, Nat.cast_pow, Nat.cast_ofNat]; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [hn_eq, Real.sqrt_sq (by positivity)]
  have hprod_le :
      (n ! : ℝ) ≤ Real.exp 1 * (2 : ℝ) ^ k * ((n : ℝ) ^ n * Real.exp (-(n : ℝ))) := by
    refine (factorial_le_exp_mul_sqrt_mul_pow n hn_ge1).trans_eq ?_
    rw [hsqrt_n, div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]; ring
  have hterm_ge :
      (Real.exp 1)⁻¹ * (3 / 2 : ℝ) ^ k ≤
        Real.exp (-(n : ℝ)) * (nonBorelAbelSeq n / (n ! : ℝ) * (n : ℝ) ^ n) := by
    have hseq_ge : (3 : ℝ) ^ k ≤ nonBorelAbelSeq n := by
      rw [nonBorelAbelSeq_pow_four hk1]; linarith
    have hinv_le := inv_anti₀ (Nat.cast_pos.2 (Nat.factorial_pos n) : (0 : ℝ) < n !) hprod_le
    have hmul := mul_le_mul_of_nonneg_left hinv_le
      (by positivity : 0 ≤ Real.exp (-(n : ℝ)) * (n : ℝ) ^ n * (3 : ℝ) ^ k)
    have hsimp_lhs :
        Real.exp (-(n : ℝ)) * (n : ℝ) ^ n * (3 : ℝ) ^ k *
            (Real.exp 1 * (2 : ℝ) ^ k * ((n : ℝ) ^ n * Real.exp (-(n : ℝ))))⁻¹ =
          (Real.exp 1)⁻¹ * (3 / 2 : ℝ) ^ k := by
      rw [div_pow]
      field_simp [(Real.exp_pos _).ne', (pow_pos hy_pos n).ne',
        (by positivity : (2 : ℝ) ^ k ≠ 0), (Real.exp_pos 1).ne']
    rw [hsimp_lhs] at hmul
    refine hmul.trans ?_
    rw [show Real.exp (-(n : ℝ)) * (n : ℝ) ^ n * (3 : ℝ) ^ k * (n ! : ℝ)⁻¹ =
        (3 : ℝ) ^ k * (Real.exp (-(n : ℝ)) * (n : ℝ) ^ n * (n ! : ℝ)⁻¹) by ring]
    rw [show Real.exp (-(n : ℝ)) * (nonBorelAbelSeq n / (n ! : ℝ) * (n : ℝ) ^ n) =
        nonBorelAbelSeq n * (Real.exp (-(n : ℝ)) * (n : ℝ) ^ n * (n ! : ℝ)⁻¹) by
      rw [div_eq_mul_inv]; ring]
    exact mul_le_mul_of_nonneg_right hseq_ge (by positivity)
  have hlower :
      (Real.exp 1)⁻¹ * (3 / 2 : ℝ) ^ k ≤
        Real.exp (-((4 : ℝ) ^ k)) *
          ∑' m : ℕ, nonBorelAbelSeq m / (m ! : ℝ) * ((4 : ℝ) ^ k) ^ m := by
    rw [← (by simp [n] : (n : ℝ) = (4 : ℝ) ^ k)]
    exact hterm_ge.trans (mul_le_mul_of_nonneg_left hterm_le_tsum (Real.exp_pos _).le)
  linarith

/-- Existence of a nonnegative sequence `α` that is (strongly) Abel convergent to `1` but not
Borel convergent to any real limit. -/
theorem exists_nonneg_abel_to_one_not_borel :
    ∃ α : ℕ → ℝ,
      (∀ m : ℕ, 0 ≤ α m) ∧
      abelMethod.IsConvergentTo α 1 ∧
      (∀ y : ℝ, 0 < y → y < 1 → Summable (fun m : ℕ ↦ |α m - 1| * y ^ m)) ∧
      Tendsto (fun y : ℝ ↦ (1 - y) * ∑' m : ℕ, |α m - 1| * y ^ m) (𝓝[<] 1) (𝓝 0) ∧
      (∀ L : ℝ, ¬ borelMethod.IsConvergentTo α L) :=
  ⟨nonBorelAbelSeq, nonBorelAbelSeq_nonneg, abelMethod_isConvergentTo_nonBorelAbelSeq,
    fun _ hy0 hy1 ↦ summable_abs_nonBorelAbelSeq_sub_one_mul_pow hy0.le hy1,
    tendsto_one_sub_mul_tsum_abs_nonBorelAbelSeq_sub_one,
    not_borelMethod_isConvergentTo_nonBorelAbelSeq⟩

end Papers.arxiv_2510_12568
