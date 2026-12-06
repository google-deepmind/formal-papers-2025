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

public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2510_12568.IntegralSummabilityKorovkin

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Rates of Convergence via Exponential Moduli of Continuity

This module formalizes the moduli of continuity and quantitative rate-of-convergence theorems
from Section 5 ("Rates of the Convergence") of Dilek Söylemez and Mehmet Ünver, *"On Korovkin-type
theorems including exponential test functions on infinite intervals through power series
convergence"* (`arXiv:2510.12568`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_12568.omegaCompact`: the usual compact-interval modulus of continuity
  `ω(φ, δ)` on `[0, a] ⊆ [0, ∞)` via `Metric.modulusOfContinuityOn`.
* `Papers.arxiv_2510_12568.expModulus`: Holhoş's exponential modulus of continuity
  `\hat{ω}(φ, δ)` on `C_*[0, ∞)` via `Metric.modulusOfContinuity` on `extendToUnitInterval φ`,
  with `expModulus_eq_sSup`, `tendsto_expModulus_nhds_zero`, and `omegaCompact_le_expModulus`.
* `Papers.arxiv_2510_12568.abs_extendToUnitInterval_sub_le` and
  `Papers.arxiv_2510_12568.abs_sub_le_one_add_sq_div_sq_mul_expModulus`: quadratic modulus
  estimates Eq. (5.3) and Eq. (5.4) (`main.tex:1109-1118`).
* `Papers.arxiv_2510_12568.expSecondMoment`, `Papers.arxiv_2510_12568.expKorovkinScale`, and
  `Papers.arxiv_2510_12568.isLittleO_korovkin_exp_of_posLinearMap`: quantitative modulus-based
  convergence rates for arbitrary families of positive linear operators `CConv →ₚ[ℝ] BConv`.
* `Papers.arxiv_2510_12568.isLittleO_powerSeries_korovkin_rate` and
  `Papers.arxiv_2510_12568.isLittleO_integral_powerSeries_korovkin_rate`: repaired quantitative
  rate Theorems 5 and 6 (`main.tex:1124-1211`) for power series and integral-power-series
  averaging.

## Source correspondence

* Section 5, Eq. (5.1) (`main.tex:1094-1098`): `omegaCompact`.
* Section 5, Eq. (5.2) (`main.tex:1101-1105`): `expModulus`, `expModulus_eq_sSup`.
* Section 5, Eqs. (5.3) and (5.4) (`main.tex:1109-1118`): `abs_extendToUnitInterval_sub_le`,
  `abs_sub_le_one_add_sq_div_sq_mul_expModulus`.
* Section 5, Theorem 5 (`main.tex:1124-1148`): `isLittleO_powerSeries_korovkin_rate`,
  `tendsto_powerSeries_korovkin_rate_div`.
* Section 5, Theorem 6 (`main.tex:1188-1211`): `isLittleO_integral_powerSeries_korovkin_rate`,
  `tendsto_integral_powerSeries_korovkin_rate_div`.

## Formalization Notes

* In Section 5 (Theorem 5 at `main.tex:1124-1148` and Theorem 6 at `main.tex:1188-1211`), the
  source sets `δ = √‖R_m μ‖_∞` with `μ(t) = sup_{ξ ≥ 0} (e^{-t} - e^{-ξ})^2` (which forces
  `μ(t) ≥ 1/4` identically and leaves `m` unbound), writes a stray `m!` and missing `p_m` / `∑`
  in Theorem 5, and writes global `max_{y > 0}` / `max_{s ≥ 0}` instead of pointwise maxima. Both
  theorems are repaired here using `expKorovkinScale` on the averaged operators `powerSeriesOpAvg`
  / `integralPowerSeriesOp` and pointwise `max`. Counterexamples to the unamended displays appear
  in `ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open Asymptotics Filter Finset Metric Set Topology

open scoped ENNReal

namespace Papers.arxiv_2510_12568

/-! ### 1. Compact-Interval and Exponential Moduli of Continuity -/

/-- Compact-interval modulus of continuity `ω(φ, δ)` of `φ ∈ C_*[0, ∞)` on `[0, a]`, defined
via `Metric.modulusOfContinuityOn`. -/
@[expose, nolint defsWithUnderscore] def omegaCompact (φ : CConv) (a δ : ℝ) : ℝ :=
  Metric.modulusOfContinuityOn (fun t : HalfLine ↦ φ.1 t) {t : HalfLine | (t : ℝ) ≤ a} δ

/-- Definitional unfolding of `omegaCompact`. -/
theorem omegaCompact_def (φ : CConv) (a δ : ℝ) :
    omegaCompact φ a δ =
      Metric.modulusOfContinuityOn (fun t : HalfLine ↦ φ.1 t) {t : HalfLine | (t : ℝ) ≤ a} δ :=
  rfl

/-- Nonnegativity of `omegaCompact`. -/
theorem omegaCompact_nonneg (φ : CConv) (a δ : ℝ) : 0 ≤ omegaCompact φ a δ :=
  Metric.modulusOfContinuityOn_nonneg _ _ δ

/-- Vanishing of `omegaCompact φ a δ` for `δ ≤ 0`. -/
@[simp]
theorem omegaCompact_of_nonpos (φ : CConv) (a : ℝ) {δ : ℝ} (hδ : δ ≤ 0) :
    omegaCompact φ a δ = 0 :=
  Metric.modulusOfContinuityOn_of_nonpos _ _ hδ

/-- Compactness of `{t : HalfLine | (t : ℝ) ≤ a}` inside `[0, ∞)`. -/
theorem isCompact_halfLine_Iic (a : ℝ) : IsCompact {t : HalfLine | (t : ℝ) ≤ a} := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : (Subtype.val '' {t : HalfLine | (t : ℝ) ≤ a}) = Set.Icc (0 : ℝ) a := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Icc]
    exact ⟨fun ⟨y, hy0, hya, hyx⟩ ↦ hyx ▸ ⟨hy0, hya⟩, fun ⟨hx0, hxa⟩ ↦ ⟨x, hx0, hxa, rfl⟩⟩
  rw [himg]
  exact isCompact_Icc

/-- Right-limit `omegaCompact φ a δ → 0` as `δ → 0⁺`. -/
theorem tendsto_omegaCompact_nhdsWithin_zero (φ : CConv) (a : ℝ) :
    Tendsto (omegaCompact φ a) (𝓝[>] 0) (𝓝 0) :=
  Metric.tendsto_modulusOfContinuityOn_of_isCompact (isCompact_halfLine_Iic a)
    φ.1.continuous.continuousOn

/-- Full limit `omegaCompact φ a δ → 0` as `δ → 0`. -/
theorem tendsto_omegaCompact_nhds_zero (φ : CConv) (a : ℝ) :
    Tendsto (omegaCompact φ a) (𝓝 0) (𝓝 0) := by
  have hle : Tendsto (omegaCompact φ a) (𝓝[≤] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (omegaCompact_of_nonpos φ a hδ).symm
  have hdom : (𝓝 (0 : ℝ)) = 𝓝[≤] 0 ⊔ 𝓝[>] 0 := by
    rw [← nhdsWithin_univ (0 : ℝ), ← Set.Iic_union_Ioi, nhdsWithin_union]
  exact (hle.sup (tendsto_omegaCompact_nhdsWithin_zero φ a)).mono_left hdom.le

/-- Supremum formula matching Eq. (5.1) (`main.tex:1094-1098`) for `0 ≤ δ`. -/
theorem omegaCompact_eq_sSup (φ : CConv) (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    omegaCompact φ a δ =
      sSup {r : ℝ | ∃ t ξ : HalfLine,
        (t : ℝ) ≤ a ∧ (ξ : ℝ) ≤ a ∧ |(t : ℝ) - (ξ : ℝ)| ≤ δ ∧ r = |φ.1 t - φ.1 ξ|} := by
  rw [omegaCompact_def, Metric.modulusOfContinuityOn_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Subtype.dist_eq, Real.dist_eq,
    max_eq_right hδ, Real.norm_eq_abs]
  exact ⟨fun ⟨t, ξ, ⟨ht, hξ, hdist⟩, hr⟩ ↦ ⟨t, ξ, ht, hξ, hdist, hr.symm⟩,
    fun ⟨t, ξ, ht, hξ, hdist, hr⟩ ↦ ⟨t, ξ, ⟨ht, hξ, hdist⟩, hr.symm⟩⟩

/-- Holhoş's exponential modulus of continuity `\hat{ω}(φ, δ)` on `C_*[0, ∞)`, realized as
`Metric.modulusOfContinuity (extendToUnitInterval φ) δ`. -/
@[expose, nolint defsWithUnderscore] def expModulus (φ : CConv) (δ : ℝ) : ℝ :=
  Metric.modulusOfContinuity (extendToUnitInterval φ) δ

/-- Definitional unfolding of `expModulus`. -/
theorem expModulus_def (φ : CConv) (δ : ℝ) :
    expModulus φ δ = Metric.modulusOfContinuity (extendToUnitInterval φ) δ :=
  rfl

/-- Nonnegativity of `expModulus`. -/
theorem expModulus_nonneg (φ : CConv) (δ : ℝ) : 0 ≤ expModulus φ δ :=
  Metric.modulusOfContinuity_nonneg _ δ

/-- Vanishing of `expModulus φ δ` for `δ ≤ 0`. -/
@[simp]
theorem expModulus_of_nonpos (φ : CConv) {δ : ℝ} (hδ : δ ≤ 0) : expModulus φ δ = 0 :=
  Metric.modulusOfContinuity_of_nonpos _ hδ

/-- Vanishing of `expModulus` on constant functions `cConvConst c`. -/
@[simp]
theorem expModulus_const (c δ : ℝ) : expModulus (cConvConst c) δ = 0 := by
  have heq : ⇑(extendToUnitInterval (cConvConst c)) = fun _ : Set.Icc (0 : ℝ) 1 ↦ c := by
    ext u
    by_cases hu : (u : ℝ) = 0
    · have hu0 : u = 0 := Subtype.ext hu
      rw [hu0, extendToUnitInterval_zero, cConvLim_const]
    · rw [extendToUnitInterval_of_pos _ (lt_of_le_of_ne u.2.1 (Ne.symm hu)), cConvConst_apply]
  rw [expModulus_def, Metric.modulusOfContinuity_def]
  change Metric.modulusOfContinuityOn (⇑(extendToUnitInterval (cConvConst c))) Set.univ δ = 0
  rw [heq, Metric.modulusOfContinuityOn_const]

/-- Monotonicity of `δ ↦ expModulus φ δ`. -/
theorem expModulus_mono (φ : CConv) : Monotone (expModulus φ) := by
  have hbdd : Bornology.IsBounded ((extendToUnitInterval φ) '' Set.univ) :=
    (isCompact_univ.image (extendToUnitInterval φ).continuous).isBounded
  exact Metric.modulusOfContinuityOn_mono hbdd

/-- Uniform bound `expModulus φ δ ≤ 2 * ‖φ‖`. -/
theorem expModulus_le_two_mul_norm (φ : CConv) (δ : ℝ) : expModulus φ δ ≤ 2 * ‖φ‖ := by
  have hbdd : Bornology.IsBounded ((extendToUnitInterval φ) '' Set.univ) :=
    (isCompact_univ.image (extendToUnitInterval φ).continuous).isBounded
  rw [expModulus_def, Metric.modulusOfContinuity_apply,
    Metric.modulusOfContinuityOn_le_iff hbdd (by positivity)]
  intro u _ v _ _
  rw [Real.norm_eq_abs]
  calc |extendToUnitInterval φ u - extendToUnitInterval φ v|
      ≤ |extendToUnitInterval φ u| + |extendToUnitInterval φ v| := abs_sub _ _
    _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (abs_extendToUnitInterval_le_norm φ u)
        (abs_extendToUnitInterval_le_norm φ v)
    _ = 2 * ‖φ‖ := by ring

/-- Right-limit `expModulus φ δ → 0` as `δ → 0⁺`. -/
theorem tendsto_expModulus_nhdsWithin_zero (φ : CConv) :
    Tendsto (expModulus φ) (𝓝[>] 0) (𝓝 0) :=
  Metric.tendsto_modulusOfContinuity_of_compactSpace (extendToUnitInterval φ)

/-- Full limit `expModulus φ δ → 0` as `δ → 0`. -/
theorem tendsto_expModulus_nhds_zero (φ : CConv) :
    Tendsto (expModulus φ) (𝓝 0) (𝓝 0) := by
  have hle : Tendsto (expModulus φ) (𝓝[≤] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (expModulus_of_nonpos φ hδ).symm
  have hdom : (𝓝 (0 : ℝ)) = 𝓝[≤] 0 ⊔ 𝓝[>] 0 := by
    rw [← nhdsWithin_univ (0 : ℝ), ← Set.Iic_union_Ioi, nhdsWithin_union]
  exact (hle.sup (tendsto_expModulus_nhdsWithin_zero φ)).mono_left hdom.le

private lemma exists_halfLine_near_expModulus (φ : CConv) {u v : Set.Icc (0 : ℝ) 1}
    {δ ε : ℝ} (hdist : |(u : ℝ) - (v : ℝ)| ≤ δ) (hε : 0 < ε) :
    ∃ t ξ : HalfLine,
      |Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))| ≤ δ ∧
        |(extendToUnitInterval φ) u - (extendToUnitInterval φ) v| - ε < |φ.1 t - φ.1 ξ| := by
  let g := extendToUnitInterval φ
  have expPoint : ∀ w : Set.Icc (0 : ℝ) 1, 0 < (w : ℝ) →
      ∃ t : HalfLine, Real.exp (-(t : ℝ)) = (w : ℝ) ∧ φ.1 t = g w := by
    intro w hw
    refine ⟨⟨-Real.log (w : ℝ), neg_nonneg.mpr (Real.log_nonpos w.2.1 w.2.2)⟩, ?_, ?_⟩
    · simp [Real.exp_log hw]
    · exact (extendToUnitInterval_of_pos φ hw).symm
  have approxZero : ∀ {v u : Set.Icc (0 : ℝ) 1},
      (u : ℝ) = 0 → 0 < (v : ℝ) → |(u : ℝ) - (v : ℝ)| ≤ δ →
      ∃ t ξ : HalfLine,
        |Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))| ≤ δ ∧ |g u - g v| - ε < |φ.1 t - φ.1 ξ| := by
    intro v u hu0 hvpos huv
    have hv_le_δ : (v : ℝ) ≤ δ := by
      simpa only [hu0, zero_sub, abs_neg, abs_of_pos hvpos] using huv
    obtain ⟨ξ, hξexp, hξval⟩ := expPoint v hvpos
    have hlim_zero : Tendsto (fun s : ℕ ↦ (v : ℝ) / ((s : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq : Tendsto (fun s : ℕ ↦
        (⟨(v : ℝ) / ((s : ℝ) + 2), by positivity,
          div_le_one_of_le₀ (v.2.2.trans (by linarith)) (by positivity)⟩ :
          Set.Icc (0 : ℝ) 1))
        atTop (𝓝 ⟨0, le_rfl, zero_le_one⟩) :=
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hlim_zero
    have hu_eq : u = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hu0
    have hlim_diff : Tendsto (fun s : ℕ ↦
        |g ⟨(v : ℝ) / ((s : ℝ) + 2), by positivity,
          div_le_one_of_le₀ (v.2.2.trans (by linarith)) (by positivity)⟩ - g v|)
        atTop (𝓝 |g u - g v|) := by
      rw [hu_eq]
      exact ((g.continuous.continuousAt.tendsto.comp hseq).sub tendsto_const_nhds).abs
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hlim_diff (ε / 2) (by positivity)
    have hs_lt : |g u - g v| - ε <
        |g ⟨(v : ℝ) / ((s : ℝ) + 2), by positivity,
          div_le_one_of_le₀ (v.2.2.trans (by linarith)) (by positivity)⟩ - g v| := by
      have hab := hs s le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hab
      linarith [(abs_sub_lt_iff.mp hab).1]
    let w : Set.Icc (0 : ℝ) 1 := ⟨(v : ℝ) / ((s : ℝ) + 2), by positivity,
      div_le_one_of_le₀ (v.2.2.trans (by linarith)) (by positivity)⟩
    have hwpos : 0 < (w : ℝ) := div_pos hvpos (by positivity)
    obtain ⟨t, htexp, htval⟩ := expPoint w hwpos
    refine ⟨t, ξ, ?_, ?_⟩
    · rw [htexp, hξexp]
      have hw_le_v : (w : ℝ) ≤ (v : ℝ) := div_le_self hvpos.le (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hw_le_v), neg_sub]
      exact (sub_le_self (v : ℝ) hwpos.le).trans hv_le_δ
    · rwa [htval, hξval]
  by_cases hu0 : (u : ℝ) = 0 <;> by_cases hv0 : (v : ℝ) = 0
  · have hδ0 : 0 ≤ δ := (abs_nonneg ((u : ℝ) - (v : ℝ))).trans hdist
    have hu' : u = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hu0
    have hv' : v = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hv0
    refine ⟨halfLineZero, halfLineZero, by simpa only [sub_self, abs_zero] using hδ0, ?_⟩
    rw [hu', hv', sub_self, abs_zero, sub_self, abs_zero]
    linarith
  · exact approxZero hu0 (lt_of_le_of_ne v.2.1 (Ne.symm hv0)) hdist
  · have hdist' : |(v : ℝ) - (u : ℝ)| ≤ δ := by rwa [abs_sub_comm]
    obtain ⟨t, ξ, h1, h2⟩ := approxZero hv0 (lt_of_le_of_ne u.2.1 (Ne.symm hu0)) hdist'
    refine ⟨ξ, t, ?_, ?_⟩
    · rwa [abs_sub_comm]
    · rwa [abs_sub_comm (φ.1 t), abs_sub_comm (g v)] at h2
  · obtain ⟨t, htexp, htval⟩ := expPoint u (lt_of_le_of_ne u.2.1 (Ne.symm hu0))
    obtain ⟨ξ, hξexp, hξval⟩ := expPoint v (lt_of_le_of_ne v.2.1 (Ne.symm hv0))
    refine ⟨t, ξ, ?_, ?_⟩
    · simpa only [htexp, hξexp] using hdist
    · change |g u - g v| - ε < _
      rw [htval, hξval]
      linarith

/-- Exact agreement of `expModulus φ δ` with Holhoş's supremum definition Eq. (5.2)
(`main.tex:1101`) for `δ ≥ 0`. -/
theorem expModulus_eq_sSup (φ : CConv) {δ : ℝ} (hδ : 0 ≤ δ) :
    expModulus φ δ =
      sSup {r : ℝ | ∃ t ξ : HalfLine,
        |Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))| ≤ δ ∧ r = |φ.1 t - φ.1 ξ|} := by
  let S : Set ℝ := {r : ℝ | ∃ t ξ : HalfLine,
    |Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))| ≤ δ ∧ r = |φ.1 t - φ.1 ξ|}
  have hS_bdd : BddAbove S := by
    refine ⟨2 * ‖φ‖, ?_⟩
    rintro r ⟨t, ξ, -, rfl⟩
    have ht := cConv_abs_apply_le_norm φ t
    have hξ := cConv_abs_apply_le_norm φ ξ
    exact (abs_sub _ _).trans (by linarith)
  have hS_nonneg : 0 ≤ sSup S :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, -, rfl⟩; exact abs_nonneg _)
  refine le_antisymm ?_ ?_
  · have hbdd : Bornology.IsBounded ((extendToUnitInterval φ) '' Set.univ) :=
      (isCompact_univ.image (extendToUnitInterval φ).continuous).isBounded
    rw [expModulus_def, Metric.modulusOfContinuity_apply,
      Metric.modulusOfContinuityOn_le_iff hbdd hS_nonneg]
    intro u _ v _ huv
    rw [max_eq_right hδ, Subtype.dist_eq, Real.dist_eq] at huv
    rw [Real.norm_eq_abs]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨t, ξ, hle, hlt⟩ := exists_halfLine_near_expModulus φ huv hε
    have hmem : |φ.1 t - φ.1 ξ| ≤ sSup S :=
      le_csSup hS_bdd ⟨t, ξ, hle, rfl⟩
    linarith
  · refine Real.sSup_le ?_ (expModulus_nonneg φ δ)
    rintro r ⟨t, ξ, hle, rfl⟩
    let u : Set.Icc (0 : ℝ) 1 :=
      ⟨Real.exp (-(t : ℝ)), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2)⟩
    let v : Set.Icc (0 : ℝ) 1 :=
      ⟨Real.exp (-(ξ : ℝ)), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ξ.2)⟩
    have hbdd : Bornology.IsBounded ((extendToUnitInterval φ) '' Set.univ) :=
      (isCompact_univ.image (extendToUnitInterval φ).continuous).isBounded
    have hnorm := Metric.norm_sub_le_modulusOfContinuityOn hbdd (Set.mem_univ u) (Set.mem_univ v)
      (by simpa only [Subtype.dist_eq, Real.dist_eq, u, v] using hle)
    simpa only [expModulus_def, Metric.modulusOfContinuity_apply, Real.norm_eq_abs, u, v,
      extendToUnitInterval_exp] using hnorm

private lemma abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  have hexp_le : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hexp_x1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have h1_sub : 1 - Real.exp (-(y - x)) ≤ y - x := by
    linarith [Real.add_one_le_exp (-(y - x))]
  have hdiff_eq : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, hdiff_eq]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    hexp_x1).trans h1_sub

/-- Comparison between the compact-interval modulus and the exponential modulus:
`ω(φ, δ) ≤ \hat{ω}(φ, δ)` for every `a, δ : ℝ` (`main.tex`, Section 5). -/
theorem omegaCompact_le_expModulus (φ : CConv) (a δ : ℝ) :
    omegaCompact φ a δ ≤ expModulus φ δ := by
  by_cases hδ : δ ≤ 0
  · rw [omegaCompact_of_nonpos φ a hδ, expModulus_of_nonpos φ hδ]
  · have hδ0 : 0 ≤ δ := (not_le.mp hδ).le
    rw [expModulus_eq_sSup φ hδ0]
    have hS_bdd : BddAbove {r : ℝ | ∃ t ξ : HalfLine,
        |Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))| ≤ δ ∧ r = |φ.1 t - φ.1 ξ|} := by
      refine ⟨2 * ‖φ‖, ?_⟩
      rintro r ⟨t, ξ, -, rfl⟩
      have ht := cConv_abs_apply_le_norm φ t
      have hξ := cConv_abs_apply_le_norm φ ξ
      exact (abs_sub _ _).trans (by linarith)
    have hbdd_on : Bornology.IsBounded
        ((fun t : HalfLine ↦ φ.1 t) '' {t : HalfLine | (t : ℝ) ≤ a}) :=
      ((isCompact_halfLine_Iic a).image φ.1.continuous).isBounded
    rw [omegaCompact_def, Metric.modulusOfContinuityOn_le_iff hbdd_on (Real.sSup_nonneg (by
      rintro _ ⟨_, _, -, rfl⟩; exact abs_nonneg _))]
    intro t _ ξ _ hdist
    rw [max_eq_right hδ0, Subtype.dist_eq, Real.dist_eq] at hdist
    rw [Real.norm_eq_abs]
    refine le_csSup hS_bdd ⟨t, ξ, ?_, rfl⟩
    exact (abs_exp_neg_sub_exp_neg_le t.2 ξ.2).trans hdist

/-- Exact bound `\hat{ω}(φ_1, δ) ≤ max 0 δ` for `φ_1(t) = e^{-t}`. -/
theorem expModulus_expTestFun_one_le (δ : ℝ) : expModulus (expTestFun 1) δ ≤ max 0 δ := by
  by_cases hδ : δ ≤ 0
  · rw [expModulus_of_nonpos _ hδ, max_eq_left hδ]
  · have hδ0 : 0 ≤ δ := (not_le.mp hδ).le
    rw [expModulus_eq_sSup _ hδ0, max_eq_right hδ0]
    refine Real.sSup_le ?_ hδ0
    rintro r ⟨t, ξ, hle, rfl⟩
    simpa only [expTestFun_one_apply] using hle

/-! ### 2. Quadratic Exponential Modulus Inequalities (Eqs. (5.3) and (5.4)) -/

private lemma extend_unitInterval_modulus_eq (φ : CConv) (δ : ℝ) :
    expModulus φ δ = Metric.modulusOfContinuityOn
      (fun u : ℝ ↦ extendToUnitInterval φ (Set.projIcc (0 : ℝ) 1 zero_le_one u))
      (Set.Icc (0 : ℝ) 1) δ := by
  rw [expModulus_def, ← Metric.modulusOfContinuity_comp_subtype (Set.Icc (0 : ℝ) 1) δ]
  congr 1
  ext u
  simp [Set.projIcc_of_mem zero_le_one u.2]

private lemma isBounded_extend_unitInterval (φ : CConv) :
    Bornology.IsBounded
      ((fun u : ℝ ↦ extendToUnitInterval φ (Set.projIcc (0 : ℝ) 1 zero_le_one u)) ''
        Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn
    ((extendToUnitInterval φ).continuous.comp continuous_projIcc).continuousOn).isBounded

/-- Inequality Eq. (5.3) (`main.tex:1109`): for `g = extendToUnitInterval φ`, `u, v ∈ [0, 1]`, and
`δ > 0`, `|g(u) - g(v)| ≤ (1 + (u - v)^2 / δ^2) * \hat{ω}(φ, δ)`. -/
theorem abs_extendToUnitInterval_sub_le (φ : CConv) (u v : Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : 0 < δ) :
    |extendToUnitInterval φ u - extendToUnitInterval φ v| ≤
      (1 + ((u : ℝ) - (v : ℝ)) ^ 2 / δ ^ 2) * expModulus φ δ := by
  have hb := Metric.norm_sub_le_one_add_sq_div_sq_mul_modulusOfContinuityOn
    (convex_Icc (0 : ℝ) 1) (isBounded_extend_unitInterval φ) u.2 v.2 hδ
  rw [Real.norm_eq_abs, Set.projIcc_of_mem zero_le_one u.2, Set.projIcc_of_mem zero_le_one v.2,
    ← extend_unitInterval_modulus_eq φ δ] at hb
  simpa only [Real.norm_eq_abs, Subtype.coe_eta, sq_abs] using hb

/-- Inequality Eq. (5.4) (`main.tex:1114`): for `φ ∈ C_*[0, ∞)`, `t, ξ ≥ 0`, and `δ > 0`,
`|φ(t) - φ(ξ)| ≤ (1 + (e^{-t} - e^{-ξ})^2 / δ^2) * \hat{ω}(φ, δ)`. -/
theorem abs_sub_le_one_add_sq_div_sq_mul_expModulus (φ : CConv) (t ξ : HalfLine) {δ : ℝ}
    (hδ : 0 < δ) :
    |φ.1 t - φ.1 ξ| ≤
      (1 + (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2 / δ ^ 2) * expModulus φ δ := by
  let u : Set.Icc (0 : ℝ) 1 :=
    ⟨Real.exp (-(t : ℝ)), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2)⟩
  let v : Set.Icc (0 : ℝ) 1 :=
    ⟨Real.exp (-(ξ : ℝ)), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ξ.2)⟩
  simpa only [u, v, extendToUnitInterval_exp] using abs_extendToUnitInterval_sub_le φ u v hδ

/-! ### 3. Quantitative Korovkin Scale and Operator Estimates -/

/-- Supremum second exponential moment `sup_{ξ ≥ 0} T((e^{-t} - e^{-ξ})^2)(ξ)` of a positive
linear operator `T : CConv →ₚ[ℝ] BConv`. -/
@[expose, nolint defsWithUnderscore] def expSecondMoment (T : CConv →ₚ[ℝ] BConv) : ℝ :=
  ⨆ ξ : HalfLine, (T (korovkinQuadFun ξ)).1 ξ

/-- Definitional unfolding of `expSecondMoment`. -/
theorem expSecondMoment_def (T : CConv →ₚ[ℝ] BConv) :
    expSecondMoment T = ⨆ ξ : HalfLine, (T (korovkinQuadFun ξ)).1 ξ :=
  rfl

private lemma expSecondMoment_bddAbove (T : CConv →ₚ[ℝ] BConv) :
    BddAbove (Set.range fun ξ : HalfLine ↦ (T (korovkinQuadFun ξ)).1 ξ) := by
  refine ⟨‖T (expTestFun 0) - expTestFunB 0‖ + 2 * ‖T (expTestFun 1) - expTestFunB 1‖ +
    ‖T (expTestFun 2) - expTestFunB 2‖, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact (korovkinQuadFun_posLinearMap_apply_le T ξ).trans (add_le_add (add_le_add
    (bConv_abs_apply_le_norm _ ξ) (mul_le_mul_of_nonneg_left (bConv_abs_apply_le_norm _ ξ)
      zero_le_two)) (bConv_abs_apply_le_norm _ ξ))

/-- Nonnegativity `0 ≤ expSecondMoment T`. -/
theorem expSecondMoment_nonneg (T : CConv →ₚ[ℝ] BConv) : 0 ≤ expSecondMoment T := by
  have hnonneg : 0 ≤ (T (korovkinQuadFun halfLineZero)).1 halfLineZero :=
    (bConv_nonneg_iff.mp (T.map_nonneg (korovkinQuadFun_nonneg halfLineZero))) halfLineZero
  exact hnonneg.trans (le_ciSup (expSecondMoment_bddAbove T) halfLineZero)

/-- Pointwise domination `(T (korovkinQuadFun ξ)).1 ξ ≤ expSecondMoment T`. -/
theorem apply_korovkinQuadFun_le_expSecondMoment (T : CConv →ₚ[ℝ] BConv) (ξ : HalfLine) :
    (T (korovkinQuadFun ξ)).1 ξ ≤ expSecondMoment T :=
  le_ciSup (expSecondMoment_bddAbove T) ξ

/-- Upper bound of `expSecondMoment T` by the three exponential test errors. -/
theorem expSecondMoment_le_testFuns (T : CConv →ₚ[ℝ] BConv) :
    expSecondMoment T ≤
      ‖T (expTestFun 0) - expTestFunB 0‖ + 2 * ‖T (expTestFun 1) - expTestFunB 1‖ +
        ‖T (expTestFun 2) - expTestFunB 2‖ := by
  refine ciSup_le fun ξ ↦ ?_
  exact (korovkinQuadFun_posLinearMap_apply_le T ξ).trans (add_le_add (add_le_add
    (bConv_abs_apply_le_norm _ ξ) (mul_le_mul_of_nonneg_left (bConv_abs_apply_le_norm _ ξ)
      zero_le_two)) (bConv_abs_apply_le_norm _ ξ))

/-- Canonical quantitative scale `δ(T) = √(sup_{ξ ≥ 0} T((e^{-t} - e^{-ξ})^2)(ξ))` for a
positive linear operator `T : CConv →ₚ[ℝ] BConv`. -/
@[expose, nolint defsWithUnderscore] def expKorovkinScale (T : CConv →ₚ[ℝ] BConv) : ℝ :=
  Real.sqrt (expSecondMoment T)

/-- Definitional unfolding of `expKorovkinScale`. -/
theorem expKorovkinScale_def (T : CConv →ₚ[ℝ] BConv) :
    expKorovkinScale T = Real.sqrt (expSecondMoment T) :=
  rfl

/-- Nonnegativity `0 ≤ expKorovkinScale T`. -/
theorem expKorovkinScale_nonneg (T : CConv →ₚ[ℝ] BConv) : 0 ≤ expKorovkinScale T :=
  Real.sqrt_nonneg _

/-- Identity `(expKorovkinScale T)^2 = expSecondMoment T`. -/
theorem expKorovkinScale_sq (T : CConv →ₚ[ℝ] BConv) :
    expKorovkinScale T ^ 2 = expSecondMoment T :=
  Real.sq_sqrt (expSecondMoment_nonneg T)

/-- Quantitative modulus-of-continuity norm bound for any positive linear operator
`T : CConv →ₚ[ℝ] BConv`, holding unconditionally even when `expKorovkinScale T = 0`. -/
theorem norm_posLinearMap_sub_le_expModulus (T : CConv →ₚ[ℝ] BConv) (φ : CConv) :
    ‖T φ - cConvToBConv φ‖ ≤
      expModulus φ (expKorovkinScale T) * ‖T (expTestFun 0) - expTestFunB 0‖ +
        2 * expModulus φ (expKorovkinScale T) +
        ‖φ‖ * ‖T (expTestFun 0) - expTestFunB 0‖ := by
  have hpt : ∀ (ξ : HalfLine) {δ : ℝ} (hδ : 0 < δ),
      |(T φ - cConvToBConv φ).1 ξ| ≤
        expModulus φ δ * |(T (expTestFun 0) - expTestFunB 0).1 ξ| +
          (1 + (T (korovkinQuadFun ξ)).1 ξ / δ ^ 2) * expModulus φ δ +
          ‖φ‖ * |(T (expTestFun 0) - expTestFunB 0).1 ξ| := by
    intro ξ δ hδ
    let ω : ℝ := expModulus φ δ
    have hω0 : 0 ≤ ω := expModulus_nonneg φ δ
    let ψ : CConv := φ - φ.1 ξ • (1 : CConv)
    let g : CConv := ω • expTestFun 0 + (ω / δ ^ 2) • korovkinQuadFun ξ
    have hle : ψ ≤ g := by
      rw [cConv_le_iff]
      intro t
      have hosc := (le_abs_self _).trans (abs_sub_le_one_add_sq_div_sq_mul_expModulus φ t ξ hδ)
      simpa only [ψ, g, ω, Submodule.coe_sub, Submodule.coe_smul, FunLike.coe_sub,
        FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, cConv_one_apply, smul_eq_mul, mul_one,
        Submodule.coe_add, FunLike.coe_add, Pi.add_apply, expTestFun_zero, korovkinQuadFun_apply]
        using hosc.trans_eq (by ring)
    have hneg : -g ≤ ψ := by
      rw [cConv_le_iff]
      intro t
      have hosc := (neg_le_abs _).trans (abs_sub_le_one_add_sq_div_sq_mul_expModulus φ t ξ hδ)
      have hosc' : -(ω + (ω / δ ^ 2) * (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2) ≤
          φ.1 t - φ.1 ξ := by
        linarith [show (1 + (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2 / δ ^ 2) * ω =
          ω + (ω / δ ^ 2) * (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2 by ring]
      simpa only [ψ, g, ω, Submodule.coe_neg, Submodule.coe_add, Submodule.coe_smul,
        FunLike.coe_neg, FunLike.coe_add, FunLike.coe_smul, Pi.neg_apply, Pi.add_apply,
        Pi.smul_apply, expTestFun_zero, cConv_one_apply, smul_eq_mul, mul_one,
        korovkinQuadFun_apply, Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply] using hosc'
    have hTneg : -(T g) ≤ T ψ := by
      rw [← map_neg]
      exact OrderHomClass.mono T hneg
    have hTψ : |(T ψ).1 ξ| ≤ (T g).1 ξ :=
      abs_le.mpr ⟨(bConv_le_iff.mp hTneg) ξ, (bConv_le_iff.mp (OrderHomClass.mono T hle)) ξ⟩
    have hdiff_eq : (T φ - cConvToBConv φ).1 ξ =
        (T ψ).1 ξ + φ.1 ξ * (T (expTestFun 0) - expTestFunB 0).1 ξ := by
      have hTψ_eq : (T ψ).1 ξ = (T φ).1 ξ - φ.1 ξ * (T (expTestFun 0)).1 ξ := by
        have h : T ψ = T φ - φ.1 ξ • T (expTestFun 0) := by
          simp only [ψ, map_sub, map_smul, expTestFun_zero]
        rw [h]; rfl
      have h0 : (T (expTestFun 0) - expTestFunB 0).1 ξ = (T (expTestFun 0)).1 ξ - 1 := by
        have h1 : (expTestFunB 0).1 ξ = 1 := by rw [expTestFunB_zero, bConv_one_apply]
        rw [← h1]; rfl
      have hlhs : (T φ - cConvToBConv φ).1 ξ = (T φ).1 ξ - φ.1 ξ := by
        have h1 : (cConvToBConv φ).1 ξ = φ.1 ξ := cConvToBConv_apply φ ξ
        rw [← h1]; rfl
      rw [hlhs, hTψ_eq, h0]; ring
    have hsplit : |(T φ - cConvToBConv φ).1 ξ| ≤
        |(T ψ).1 ξ| + ‖φ‖ * |(T (expTestFun 0) - expTestFunB 0).1 ξ| := by
      rw [hdiff_eq]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (cConv_abs_apply_le_norm φ ξ) (abs_nonneg _)
    have hTg_eq : (T g).1 ξ =
        ω * (T (expTestFun 0)).1 ξ + (ω / δ ^ 2) * (T (korovkinQuadFun ξ)).1 ξ := by
      have h : T g = ω • T (expTestFun 0) + (ω / δ ^ 2) • T (korovkinQuadFun ξ) := by
        simp only [g, map_add, map_smul]
      rw [h]; rfl
    have hT0_le : (T (expTestFun 0)).1 ξ ≤ 1 + |(T (expTestFun 0) - expTestFunB 0).1 ξ| := by
      have h1 : (expTestFunB 0).1 ξ = 1 := by rw [expTestFunB_zero, bConv_one_apply]
      have h0 : (T (expTestFun 0) - expTestFunB 0).1 ξ = (T (expTestFun 0)).1 ξ - 1 := by
        rw [← h1]; rfl
      linarith [le_abs_self ((T (expTestFun 0) - expTestFunB 0).1 ξ)]
    have hTg_le : (T g).1 ξ ≤
        ω * |(T (expTestFun 0) - expTestFunB 0).1 ξ| +
          (1 + (T (korovkinQuadFun ξ)).1 ξ / δ ^ 2) * ω := by
      have hmul : ω * (T (expTestFun 0)).1 ξ ≤
          ω * (1 + |(T (expTestFun 0) - expTestFunB 0).1 ξ|) :=
        mul_le_mul_of_nonneg_left hT0_le hω0
      have hre : (ω / δ ^ 2) * (T (korovkinQuadFun ξ)).1 ξ =
          ((T (korovkinQuadFun ξ)).1 ξ / δ ^ 2) * ω := by ring
      rw [hTg_eq, hre]
      linarith
    linarith [hsplit, hTψ, hTg_le]
  rw [bConv_norm_le_iff]
  intro ξ
  by_cases hδ : 0 < expKorovkinScale T
  · have hmom_pos : 0 < expSecondMoment T := by
      rw [← expKorovkinScale_sq T]
      exact sq_pos_of_pos hδ
    have hdiv : (T (korovkinQuadFun ξ)).1 ξ / expKorovkinScale T ^ 2 ≤ 1 := by
      rw [expKorovkinScale_sq, div_le_one hmom_pos]
      exact apply_korovkinQuadFun_le_expSecondMoment T ξ
    have h0 := bConv_abs_apply_le_norm (T (expTestFun 0) - expTestFunB 0) ξ
    have h1 := hpt ξ hδ
    have hmul1 : expModulus φ (expKorovkinScale T) * |(T (expTestFun 0) - expTestFunB 0).1 ξ| ≤
        expModulus φ (expKorovkinScale T) * ‖T (expTestFun 0) - expTestFunB 0‖ :=
      mul_le_mul_of_nonneg_left h0 (expModulus_nonneg _ _)
    have hmul2 : (1 + (T (korovkinQuadFun ξ)).1 ξ / expKorovkinScale T ^ 2) *
          expModulus φ (expKorovkinScale T) ≤
        2 * expModulus φ (expKorovkinScale T) :=
      mul_le_mul_of_nonneg_right (by linarith) (expModulus_nonneg _ _)
    have hmul3 : ‖φ‖ * |(T (expTestFun 0) - expTestFunB 0).1 ξ| ≤
        ‖φ‖ * ‖T (expTestFun 0) - expTestFunB 0‖ :=
      mul_le_mul_of_nonneg_left h0 (norm_nonneg φ)
    linarith
  · have hscale0 : expKorovkinScale T = 0 :=
      le_antisymm (not_lt.mp hδ) (expKorovkinScale_nonneg T)
    have hmom0 : expSecondMoment T = 0 := by
      rw [← expKorovkinScale_sq T, hscale0, sq, mul_zero]
    have hq_le : (T (korovkinQuadFun ξ)).1 ξ ≤ 0 :=
      (apply_korovkinQuadFun_le_expSecondMoment T ξ).trans_eq hmom0
    have hq0 : (T (korovkinQuadFun ξ)).1 ξ = 0 :=
      le_antisymm hq_le ((bConv_nonneg_iff.mp (T.map_nonneg (korovkinQuadFun_nonneg ξ))) ξ)
    have hmod0 : expModulus φ (expKorovkinScale T) = 0 := by
      rw [hscale0, expModulus_of_nonpos φ le_rfl]
    rw [hmod0, zero_mul, mul_zero, zero_add, zero_add]
    have hlim : Tendsto (fun δ : ℝ ↦
        expModulus φ δ * |(T (expTestFun 0) - expTestFunB 0).1 ξ| +
          1 * expModulus φ δ + ‖φ‖ * |(T (expTestFun 0) - expTestFunB 0).1 ξ|)
        (𝓝[>] 0) (𝓝 (0 * |(T (expTestFun 0) - expTestFunB 0).1 ξ| +
          1 * 0 + ‖φ‖ * |(T (expTestFun 0) - expTestFunB 0).1 ξ|)) := by
      have hw := tendsto_expModulus_nhdsWithin_zero φ
      exact ((hw.mul_const _).add (tendsto_const_nhds.mul hw)).add tendsto_const_nhds
    simp only [zero_mul, mul_zero, zero_add] at hlim
    have hbound : |(T φ - cConvToBConv φ).1 ξ| ≤
        ‖φ‖ * |(T (expTestFun 0) - expTestFunB 0).1 ξ| :=
      ge_of_tendsto hlim (by
        filter_upwards [self_mem_nhdsWithin] with δ hδpos
        have h1 := hpt ξ hδpos
        rwa [hq0, zero_div, add_zero] at h1)
    exact hbound.trans (mul_le_mul_of_nonneg_left (bConv_abs_apply_le_norm _ ξ) (norm_nonneg φ))

/-- Linearized modulus norm bound `‖T φ - φ‖ ≤ 3 ‖φ‖ ‖T φ_0 - φ_0‖ + 2 \hat{ω}(φ, δ(T))`. -/
theorem norm_posLinearMap_sub_le_linear (T : CConv →ₚ[ℝ] BConv) (φ : CConv) :
    ‖T φ - cConvToBConv φ‖ ≤
      3 * ‖φ‖ * ‖T (expTestFun 0) - expTestFunB 0‖ + 2 * expModulus φ (expKorovkinScale T) := by
  have h1 := norm_posLinearMap_sub_le_expModulus T φ
  have h2 := expModulus_le_two_mul_norm φ (expKorovkinScale T)
  have hmul : expModulus φ (expKorovkinScale T) * ‖T (expTestFun 0) - expTestFunB 0‖ ≤
      (2 * ‖φ‖) * ‖T (expTestFun 0) - expTestFunB 0‖ :=
    mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  linarith

/-- General filter rate-of-convergence Korovkin theorem for families of positive linear operators
`L : ι → CConv →ₚ[ℝ] BConv`. -/
theorem isLittleO_korovkin_exp_of_posLinearMap {ι : Type*} (L : ι → CConv →ₚ[ℝ] BConv)
    (F : Filter ι) {s₁ s₂ : ι → ℝ} (hs₁ : ∀ᶠ i in F, 0 ≤ s₁ i) (hs₂ : ∀ᶠ i in F, 0 ≤ s₂ i)
    (h0 : (fun i : ι ↦ ‖L i (expTestFun 0) - expTestFunB 0‖) =o[F] s₁) (φ : CConv)
    (hω : (fun i : ι ↦ expModulus φ (expKorovkinScale (L i))) =o[F] s₂) :
    (fun i : ι ↦ ‖L i φ - cConvToBConv φ‖) =o[F] (fun i : ι ↦ max (s₁ i) (s₂ i)) := by
  have he : ∀ᶠ i in F, ‖L i φ - cConvToBConv φ‖ ≤
      (3 * ‖φ‖ + 1) * ‖L i (expTestFun 0) - expTestFunB 0‖ +
        2 * expModulus φ (expKorovkinScale (L i)) := by
    refine Eventually.of_forall fun i ↦ ?_
    have hlin := norm_posLinearMap_sub_le_linear (L i) φ
    linarith [norm_nonneg (L i (expTestFun 0) - expTestFunB 0)]
  rw [Asymptotics.isLittleO_iff] at h0 hω ⊢
  intro c hc
  have h1 := h0 (by positivity : 0 < c / (2 * (3 * ‖φ‖ + 1)))
  have h2 := hω (by positivity : 0 < c / 4)
  filter_upwards [hs₁, hs₂, he, h1, h2] with i hi1 hi2 hie hf1 hf2
  have hmax : 0 ≤ max (s₁ i) (s₂ i) := hi1.trans (le_max_left _ _)
  simp_rw [Real.norm_eq_abs] at hf1 hf2 ⊢
  rw [abs_of_nonneg hi1] at hf1
  rw [abs_of_nonneg hi2] at hf2
  rw [abs_of_nonneg (norm_nonneg _)] at hf1 ⊢
  rw [abs_of_nonneg (expModulus_nonneg _ _)] at hf2
  rw [abs_of_nonneg hmax]
  calc ‖L i φ - cConvToBConv φ‖
      ≤ (3 * ‖φ‖ + 1) * ‖L i (expTestFun 0) - expTestFunB 0‖ +
          2 * expModulus φ (expKorovkinScale (L i)) := hie
    _ ≤ (3 * ‖φ‖ + 1) * ((c / (2 * (3 * ‖φ‖ + 1))) * s₁ i) + 2 * ((c / 4) * s₂ i) :=
        add_le_add (mul_le_mul_of_nonneg_left hf1 (by positivity))
          (mul_le_mul_of_nonneg_left hf2 zero_le_two)
    _ ≤ (3 * ‖φ‖ + 1) * ((c / (2 * (3 * ‖φ‖ + 1))) * max (s₁ i) (s₂ i)) +
          2 * ((c / 4) * max (s₁ i) (s₂ i)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = c * max (s₁ i) (s₂ i) := by
        have hpos : 3 * ‖φ‖ + 1 ≠ 0 := by positivity
        field_simp [hpos]
        ring

/-! ### 4. Repaired Theorem 5 (`main.tex:1124`) and Theorem 6 (`main.tex:1188`) -/

/-- Repaired **Theorem 5** (`main.tex:1124-1148`): quantitative convergence rate for Korovkin
approximation via a power series method `P` (`0 < y → R⁻`), using `expKorovkinScale` on the
averaged operator `powerSeriesOpAvg P R y` and pointwise `max (ς y) (lam y)`. -/
theorem isLittleO_powerSeries_korovkin_rate (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv)
    (hsum : ∀ {y : ℝ}, 0 < y → ENNReal.ofReal y < P.radius →
      Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m))
    {ς lam : ℝ → ℝ} (hς : ∀ y : ℝ, 0 ≤ y → 0 < ς y) (hlam : ∀ y : ℝ, 0 ≤ y → 0 < lam y)
    (h0 : (fun y : ℝ ↦ (P.eval y)⁻¹ * ‖∑' m : ℕ, (P.coeff m * y ^ m) •
        (R m (expTestFun 0) - expTestFunB 0)‖) =o[P.leftFilter] ς)
    (φ : CConv)
    (hω : (fun y : ℝ ↦ if hy : 0 < y ∧ ENNReal.ofReal y < P.radius then
        expModulus φ (expKorovkinScale (powerSeriesOpAvg P R y hy.1.le hy.2 (hsum hy.1 hy.2)))
      else 0) =o[P.leftFilter] lam) :
    (fun y : ℝ ↦ (P.eval y)⁻¹ * ‖∑' m : ℕ, (P.coeff m * y ^ m) •
        (R m φ - cConvToBConv φ)‖) =o[P.leftFilter] (fun y : ℝ ↦ max (ς y) (lam y)) := by
  classical
  let L : ℝ → CConv →ₚ[ℝ] BConv := fun y ↦
    if hy : 0 < y ∧ ENNReal.ofReal y < P.radius then
      powerSeriesOpAvg P R y hy.1.le hy.2 (hsum hy.1 hy.2)
    else
      cConvToBConv
  have hexp0 : expTestFunB 0 = cConvToBConv (expTestFun 0) := by simp
  have hL0 : (fun y : ℝ ↦ ‖L y (expTestFun 0) - expTestFunB 0‖) =o[P.leftFilter] ς := by
    refine h0.congr' ?_ EventuallyEq.rfl
    filter_upwards [P.eventually_mem_Ioo_leftFilter] with y hy
    have hLy : L y = powerSeriesOpAvg P R y hy.1.le hy.2 (hsum hy.1 hy.2) := by
      dsimp [L]; split_ifs; rfl
    rw [hLy, hexp0, norm_powerSeriesOpAvg_sub P R y hy.1.le hy.2 (hsum hy.1 hy.2) (expTestFun 0)]
  have hLω : (fun y : ℝ ↦ expModulus φ (expKorovkinScale (L y))) =o[P.leftFilter] lam := by
    refine hω.congr' ?_ EventuallyEq.rfl
    filter_upwards [P.eventually_mem_Ioo_leftFilter] with y hy
    have hLy : L y = powerSeriesOpAvg P R y hy.1.le hy.2 (hsum hy.1 hy.2) := by
      dsimp [L]; split_ifs; rfl
    simp only [hy, and_self, ↓reduceDIte, hLy]
  have hs₁ : ∀ᶠ y in P.leftFilter, 0 ≤ ς y := by
    filter_upwards [P.eventually_mem_Ioo_leftFilter] with y hy
    exact (hς y hy.1.le).le
  have hs₂ : ∀ᶠ y in P.leftFilter, 0 ≤ lam y := by
    filter_upwards [P.eventually_mem_Ioo_leftFilter] with y hy
    exact (hlam y hy.1.le).le
  have hres := isLittleO_korovkin_exp_of_posLinearMap L P.leftFilter hs₁ hs₂ hL0 φ hLω
  refine hres.congr' ?_ EventuallyEq.rfl
  filter_upwards [P.eventually_mem_Ioo_leftFilter] with y hy
  have hLy : L y = powerSeriesOpAvg P R y hy.1.le hy.2 (hsum hy.1 hy.2) := by
    dsimp [L]; split_ifs; rfl
  rw [hLy, norm_powerSeriesOpAvg_sub P R y hy.1.le hy.2 (hsum hy.1 hy.2) φ]

/-- Quotient formulation of **Theorem 5** (`main.tex:1124-1148`): the ratio of the uniform
power-series approximation error to `max (ς y) (lam y)` tends to `0` along `P.leftFilter`. -/
theorem tendsto_powerSeries_korovkin_rate_div (P : PowerSeriesMethod)
    (R : ℕ → CConv →ₚ[ℝ] BConv)
    (hsum : ∀ {y : ℝ}, 0 < y → ENNReal.ofReal y < P.radius →
      Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m))
    {ς lam : ℝ → ℝ} (hς : ∀ y : ℝ, 0 ≤ y → 0 < ς y) (hlam : ∀ y : ℝ, 0 ≤ y → 0 < lam y)
    (h0 : (fun y : ℝ ↦ (P.eval y)⁻¹ * ‖∑' m : ℕ, (P.coeff m * y ^ m) •
        (R m (expTestFun 0) - expTestFunB 0)‖) =o[P.leftFilter] ς)
    (φ : CConv)
    (hω : (fun y : ℝ ↦ if hy : 0 < y ∧ ENNReal.ofReal y < P.radius then
        expModulus φ (expKorovkinScale (powerSeriesOpAvg P R y hy.1.le hy.2 (hsum hy.1 hy.2)))
      else 0) =o[P.leftFilter] lam) :
    Tendsto (fun y : ℝ ↦ ((P.eval y)⁻¹ * ‖∑' m : ℕ, (P.coeff m * y ^ m) •
        (R m φ - cConvToBConv φ)‖) / max (ς y) (lam y))
      P.leftFilter (𝓝 0) :=
  (isLittleO_powerSeries_korovkin_rate P R hsum hς hlam h0 φ hω).tendsto_div_nhds_zero

/-- Repaired **Theorem 6** (`main.tex:1188-1211`): quantitative convergence rate for Korovkin
approximation via a regular integral summability method `K` and a non-polynomial Borel-type power
series method `P`, using `expKorovkinScale` on `integralPowerSeriesOp K P hR R hM` and pointwise
`max (π₁ s) (π₂ s)`, for any positive functions `π₁, π₂` on `[0, ∞)` (generalizing positive
non-increasing functions). -/
theorem isLittleO_integral_powerSeries_korovkin_rate (K : IntegralSummabilityMethod)
    (P : PowerSeriesMethod) (hR : P.radius = ⊤) (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ}
    (hM : UniformPowerSeriesBound P R M)
    {π₁ π₂ : ℝ → ℝ} (hπ₁ : ∀ s : ℝ, 0 ≤ s → 0 < π₁ s) (hπ₂ : ∀ s : ℝ, 0 ≤ s → 0 < π₂ s)
    (h0 : (fun s : ℝ ↦
        ‖integralPowerSeriesOp K P hR R hM (max 0 s) (le_max_left 0 s) (expTestFun 0) -
          expTestFunB 0‖) =o[atTop] π₁)
    (φ : CConv)
    (hω : (fun s : ℝ ↦ expModulus φ (expKorovkinScale
        (integralPowerSeriesOp K P hR R hM (max 0 s) (le_max_left 0 s)))) =o[atTop] π₂) :
    (fun s : ℝ ↦
        ‖integralPowerSeriesOp K P hR R hM (max 0 s) (le_max_left 0 s) φ - cConvToBConv φ‖)
      =o[atTop] (fun s : ℝ ↦ max (π₁ s) (π₂ s)) :=
  isLittleO_korovkin_exp_of_posLinearMap
    (fun s : ℝ ↦ integralPowerSeriesOp K P hR R hM (max 0 s) (le_max_left 0 s))
    atTop
    ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ (hπ₁ s hs).le)
    ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ (hπ₂ s hs).le)
    h0 φ hω

/-- Quotient formulation of **Theorem 6** (`main.tex:1188-1211`): the ratio of
`‖ℱ_{P, R}^s φ - φ‖` to `max (π₁ s) (π₂ s)` tends to `0` as `s → ∞`. -/
theorem tendsto_integral_powerSeries_korovkin_rate_div (K : IntegralSummabilityMethod)
    (P : PowerSeriesMethod) (hR : P.radius = ⊤) (R : ℕ → CConv →ₚ[ℝ] BConv) {M : ℝ}
    (hM : UniformPowerSeriesBound P R M)
    {π₁ π₂ : ℝ → ℝ} (hπ₁ : ∀ s : ℝ, 0 ≤ s → 0 < π₁ s) (hπ₂ : ∀ s : ℝ, 0 ≤ s → 0 < π₂ s)
    (h0 : (fun s : ℝ ↦
        ‖integralPowerSeriesOp K P hR R hM (max 0 s) (le_max_left 0 s) (expTestFun 0) -
          expTestFunB 0‖) =o[atTop] π₁)
    (φ : CConv)
    (hω : (fun s : ℝ ↦ expModulus φ (expKorovkinScale
        (integralPowerSeriesOp K P hR R hM (max 0 s) (le_max_left 0 s)))) =o[atTop] π₂) :
    Tendsto (fun s : ℝ ↦
        ‖integralPowerSeriesOp K P hR R hM (max 0 s) (le_max_left 0 s) φ - cConvToBConv φ‖ /
          max (π₁ s) (π₂ s))
      atTop (𝓝 0) :=
  (isLittleO_integral_powerSeries_korovkin_rate K P hR R hM hπ₁ hπ₂ h0 φ hω).tendsto_div_nhds_zero

end Papers.arxiv_2510_12568

end
