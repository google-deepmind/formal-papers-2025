module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanStayBall
public import Mathlib.Probability.BrownianMotion.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Grid Modulus of Continuity and $L^2$ Oscillation Bound for Brownian Motion

This module formalizes the grid-partition Brownian oscillation functional `gridOsc` and its
polynomial-loss $L^2$ expectation bound (Solo--Wang 2021, Lemma 1, cited in the convergence
analysis of the exponential Euler--Maruyama scheme): for a one-dimensional Brownian motion
`B` on `[0, T]` with uniform mesh size `δ = T / M`, the squared maximum grid increment
`Z = max_{0 ≤ k < M} sup_{0 ≤ s ≤ δ} |B (k δ + s) - B (k δ)|` satisfies
`E[Z^2] = O(δ^{1 - ε})` for every `ε > 0`.

## Main declarations

* `gridOsc`, `gridOsc_def`, `gridOsc_zero`, `gridOsc_of_pos`, `gridOsc_zero_time`,
  `gridOsc_nonneg`, `gridOsc_eq_sup'_Icc`, `gridOsc_ge_abs_sub_add`, `gridOsc_ge_abs_sub`:
  grid oscillation functional and pointwise bounds along continuous sample paths.
* `gridOscRat`, `gridOsc_eq_gridOscRat_of_continuous`, `gridOsc_ae_eq_gridOscRat`,
  `aemeasurable_gridOsc`, `aestronglyMeasurable_gridOsc`: countable rational-grid
  representation and measurability.
* `probReal_gridOsc_gt_le`: exponential tail bound via Bachelier reflection and union bound.
* `integral_sq_gridOsc_le_log`, `integrable_sq_gridOsc`, `memLp_gridOsc`,
  `integral_sq_gridOsc_le`: layer-cake $L^2$ integrability and explicit `O(δ^{1 - ε})` bound.
* `memLp_sum_gridOsc`, `integrable_sq_sum_gridOsc`, `integral_sq_sum_gridOsc_le_card_mul_sum`,
  `integral_sq_sum_gridOsc_le`: multidimensional `Fin d` sum variants used for the Brownian
  increment error term `Δ_f`.

## Source correspondence

* Appendix C (Proof of Lemma 2, term `Δ_f`) of Wang and Solo (arXiv:2504.12631v1),
  formalizing the invoked Solo--Wang (2021) Lemma 1 under standard Lean axioms.

## Formalization Notes

* None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_12631

/-! ### 1. Grid Oscillation Functional -/

section GridOscDef

variable {Ω : Type*}

/-- Maximum Brownian increment over a uniform `M`-step partition of `[0, T]`, defined for
`M > 0` and `δ = T / M` as
`max_{k : Fin M} sup_{s ∈ [0, δ]} |B (k * δ + s) ω - B (k * δ) ω|`, and `0` when `M = 0`. -/
def gridOsc (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (M : ℕ) (ω : Ω) : ℝ :=
  if hM : M = 0 then 0
  else
    let δ : ℝ≥0 := T / M
    Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hM⟩, Finset.mem_univ _⟩ fun k : Fin M ↦
      sSup ((fun s : ℝ≥0 ↦
        |B (((k : ℕ) : ℝ≥0) * δ + s) ω - B (((k : ℕ) : ℝ≥0) * δ) ω|) '' Icc 0 δ)

/-- Definitional unfolding of `gridOsc`. -/
theorem gridOsc_def (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (M : ℕ) :
    gridOsc B T M = fun ω ↦
      if hM : M = 0 then 0
      else
        let δ : ℝ≥0 := T / M
        Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hM⟩, Finset.mem_univ _⟩ fun k : Fin M ↦
          sSup ((fun s : ℝ≥0 ↦
            |B (((k : ℕ) : ℝ≥0) * δ + s) ω - B (((k : ℕ) : ℝ≥0) * δ) ω|) '' Icc 0 δ) := by
  rfl

/-- For `M = 0`, `gridOsc` vanishes identically. -/
@[simp]
theorem gridOsc_zero (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    gridOsc B T 0 ω = 0 := by
  rw [gridOsc_def]; simp

/-- Explicit supremum formula for `gridOsc` when `0 < M`. -/
theorem gridOsc_of_pos (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) {M : ℕ} (hM : 0 < M) (ω : Ω) :
    gridOsc B T M ω =
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun k : Fin M ↦
        sSup ((fun s : ℝ≥0 ↦
          |B (((k : ℕ) : ℝ≥0) * (T / M) + s) ω -
            B (((k : ℕ) : ℝ≥0) * (T / M)) ω|) '' Icc 0 (T / M)) := by
  rw [gridOsc_def]; simp only [hM.ne', ↓reduceDIte]

/-- On horizon `T = 0`, `gridOsc` vanishes identically. -/
@[simp]
theorem gridOsc_zero_time (B : ℝ≥0 → Ω → ℝ) (M : ℕ) (ω : Ω) :
    gridOsc B 0 M ω = 0 := by
  by_cases hM : M = 0
  · subst hM; exact gridOsc_zero B 0 ω
  · rw [gridOsc_of_pos B 0 (Nat.pos_of_ne_zero hM)]
    refine Finset.sup'_eq_of_forall _ _ fun k _ ↦ ?_
    have him : ((fun s : ℝ≥0 ↦
        |B (((k : ℕ) : ℝ≥0) * (0 / (M : ℝ≥0)) + s) ω -
          B (((k : ℕ) : ℝ≥0) * (0 / (M : ℝ≥0))) ω|) '' Icc 0 (0 / (M : ℝ≥0))) = {0} := by
      ext y; simp [Icc_self]
    rw [him, csSup_singleton]

/-- `gridOsc` is always nonnegative. -/
theorem gridOsc_nonneg (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (M : ℕ) (ω : Ω) :
    0 ≤ gridOsc B T M ω := by
  by_cases hM : M = 0
  · subst hM; rw [gridOsc_zero]
  · have hpos : 0 < M := Nat.pos_of_ne_zero hM
    rw [gridOsc_of_pos B T hpos]
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (⟨0, hpos⟩ : Fin M)))
    exact Real.sSup_nonneg (by rintro _ ⟨s, _, rfl⟩; exact abs_nonneg _)

private lemma gridPt_succ_eq (T : ℝ≥0) (M k : ℕ) :
    (((k + 1 : ℕ) : ℝ≥0) * (T / M)) = (k : ℝ≥0) * (T / M) + T / M := by
  push_cast; ring

/-- Equivalent expression of `gridOsc` taking `sSup` directly over each subinterval
`[((k : ℕ) : ℝ≥0) * (T / M), (((k : ℕ) + 1 : ℕ) : ℝ≥0) * (T / M)]`. -/
theorem gridOsc_eq_sup'_Icc (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) {M : ℕ} (hM : 0 < M) (ω : Ω) :
    gridOsc B T M ω =
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun k : Fin M ↦
        sSup ((fun t : ℝ≥0 ↦
          |B t ω - B (((k : ℕ) : ℝ≥0) * (T / M)) ω|) ''
            Icc (((k : ℕ) : ℝ≥0) * (T / M)) ((((k : ℕ) + 1 : ℕ) : ℝ≥0) * (T / M))) := by
  rw [gridOsc_of_pos B T hM]
  refine Finset.sup'_congr _ rfl fun k _ ↦ congrArg sSup ?_
  ext y
  constructor
  · rintro ⟨s, ⟨_, hsδ⟩, rfl⟩
    refine ⟨((k : ℕ) : ℝ≥0) * (T / M) + s, ⟨le_self_add, ?_⟩, rfl⟩
    rw [gridPt_succ_eq]; exact add_le_add_right hsδ _
  · rintro ⟨t, ⟨hlo, hhi⟩, rfl⟩
    refine ⟨t - ((k : ℕ) : ℝ≥0) * (T / M), ⟨zero_le, ?_⟩, ?_⟩
    · rw [gridPt_succ_eq] at hhi; exact tsub_le_iff_left.mpr hhi
    · dsimp only; rw [add_tsub_cancel_of_le hlo]

/-- Pointwise increment bound on `[0, T / M]` for continuous sample paths. -/
theorem gridOsc_ge_abs_sub_add {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {M : ℕ} {ω : Ω}
    (hω : Continuous (B · ω)) (k : Fin M) {s : ℝ≥0} (hs : s ∈ Icc 0 (T / M)) :
    |B (((k : ℕ) : ℝ≥0) * (T / M) + s) ω - B (((k : ℕ) : ℝ≥0) * (T / M)) ω| ≤
      gridOsc B T M ω := by
  rw [gridOsc_of_pos B T k.pos]
  have hcont : Continuous fun u : ℝ≥0 ↦
      |B (((k : ℕ) : ℝ≥0) * (T / M) + u) ω - B (((k : ℕ) : ℝ≥0) * (T / M)) ω| :=
    continuous_abs.comp ((hω.comp (continuous_const.add continuous_id)).sub continuous_const)
  have hle : |B (((k : ℕ) : ℝ≥0) * (T / M) + s) ω - B (((k : ℕ) : ℝ≥0) * (T / M)) ω| ≤
      sSup ((fun u : ℝ≥0 ↦
        |B (((k : ℕ) : ℝ≥0) * (T / M) + u) ω -
          B (((k : ℕ) : ℝ≥0) * (T / M)) ω|) '' Icc 0 (T / M)) :=
    le_csSup (isCompact_Icc.bddAbove_image hcont.continuousOn) ⟨s, hs, rfl⟩
  exact (Finset.le_sup'_iff _).mpr ⟨k, Finset.mem_univ k, hle⟩

/-- Pointwise increment bound on `[k * (T / M), (k + 1) * (T / M)]` for continuous paths. -/
theorem gridOsc_ge_abs_sub {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {M : ℕ} {ω : Ω}
    (hω : Continuous (B · ω)) (k : Fin M) {t : ℝ≥0}
    (ht : t ∈ Icc (((k : ℕ) : ℝ≥0) * (T / M)) ((((k : ℕ) + 1 : ℕ) : ℝ≥0) * (T / M))) :
    |B t ω - B (((k : ℕ) : ℝ≥0) * (T / M)) ω| ≤ gridOsc B T M ω := by
  have hs : t - ((k : ℕ) : ℝ≥0) * (T / M) ∈ Icc 0 (T / M) :=
    ⟨zero_le, tsub_le_iff_left.mpr (gridPt_succ_eq T M k ▸ ht.2)⟩
  simpa only [add_tsub_cancel_of_le ht.1] using gridOsc_ge_abs_sub_add hω k hs

end GridOscDef

/-! ### 2. Rational-Grid Representation, Measurability, and Tail Bound -/

section RationalAndTail

variable {Ω : Type*}

/-- Countable rational-time counterpart of `gridOsc`, taking the supremum over `k : Fin M` and
`q ∈ ratGridIcc 0 (T / M)`. -/
def gridOscRat (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (M : ℕ) (ω : Ω) : ℝ :=
  if M = 0 then 0
  else
    let δ : ℝ≥0 := T / M
    ⨆ p : Fin M × ratGridIcc 0 δ,
      |B (((p.1 : ℕ) : ℝ≥0) * δ + p.2.1) ω - B (((p.1 : ℕ) : ℝ≥0) * δ) ω|

/-- Definitional unfolding of `gridOscRat`. -/
theorem gridOscRat_def (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (M : ℕ) :
    gridOscRat B T M = fun ω ↦
      if M = 0 then 0
      else
        let δ : ℝ≥0 := T / M
        ⨆ p : Fin M × ratGridIcc 0 δ,
          |B (((p.1 : ℕ) : ℝ≥0) * δ + p.2.1) ω - B (((p.1 : ℕ) : ℝ≥0) * δ) ω| := by
  rfl

/-- For `M = 0`, `gridOscRat` vanishes identically. -/
@[simp]
theorem gridOscRat_zero (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    gridOscRat B T 0 ω = 0 := by
  rw [gridOscRat_def]; simp

/-- Explicit countable supremum formula for `gridOscRat` when `0 < M`. -/
theorem gridOscRat_of_pos (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) {M : ℕ} (hM : 0 < M) (ω : Ω) :
    gridOscRat B T M ω =
      ⨆ p : Fin M × ratGridIcc 0 (T / M),
        |B (((p.1 : ℕ) : ℝ≥0) * (T / M) + p.2.1) ω -
          B (((p.1 : ℕ) : ℝ≥0) * (T / M)) ω| := by
  rw [gridOscRat_def]; simp only [hM.ne', ↓reduceIte]

private lemma icc_zero_subset_closure_ratGridIcc (δ : ℝ≥0) :
    Icc 0 δ ⊆ closure (ratGridIcc 0 δ) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · exact subset_closure (mem_ratGridIcc_iff.mpr ⟨Or.inl rfl, le_rfl, zero_le⟩)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq1, hq2⟩ :=
    exists_rat_btwn (max_lt (NNReal.coe_pos.mpr hs_pos) (sub_lt_self (s : ℝ) hε))
  have hq_nn : 0 ≤ (q : ℝ) := ((le_max_left _ _).trans_lt hq1).le
  have hq_le_s : Real.toNNReal (q : ℝ) ≤ s := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_nn]; exact hq2.le
  refine ⟨Real.toNNReal (q : ℝ),
    mem_ratGridIcc_iff.mpr ⟨Or.inr (Or.inr ⟨q, rfl⟩), zero_le, hq_le_s.trans hs.2⟩, ?_⟩
  rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_nn, abs_of_nonneg (sub_nonneg.mpr hq2.le)]
  linarith [(le_max_right _ _).trans_lt hq1]

/-- For every continuous sample path `B · ω`, `gridOsc` agrees with `gridOscRat`. -/
theorem gridOsc_eq_gridOscRat_of_continuous (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (M : ℕ) {ω : Ω}
    (hω : Continuous (B · ω)) :
    gridOsc B T M ω = gridOscRat B T M ω := by
  by_cases hM : M = 0
  · subst hM; simp
  have hpos : 0 < M := Nat.pos_of_ne_zero hM
  let δ : ℝ≥0 := T / M
  let g : Fin M → ℝ≥0 → ℝ := fun k s ↦
    |B (((k : ℕ) : ℝ≥0) * δ + s) ω - B (((k : ℕ) : ℝ≥0) * δ) ω|
  have hg_cont (k : Fin M) : Continuous (g k) :=
    continuous_abs.comp ((hω.comp (continuous_const.add continuous_id)).sub continuous_const)
  have : Nonempty (Fin M × ratGridIcc 0 δ) :=
    ⟨⟨⟨0, hpos⟩, ⟨0, mem_ratGridIcc_iff.mpr ⟨Or.inl rfl, le_rfl, zero_le⟩⟩⟩⟩
  have hbdd : BddAbove (range fun p : Fin M × ratGridIcc 0 δ ↦ g p.1 p.2.1) :=
    ⟨gridOsc B T M ω, by
      rintro _ ⟨p, rfl⟩; exact gridOsc_ge_abs_sub_add hω p.1 (mem_ratGridIcc_iff.mp p.2.2).2⟩
  have hrat_le : gridOscRat B T M ω ≤ gridOsc B T M ω := by
    rw [gridOscRat_of_pos B T hpos]
    exact ciSup_le fun p ↦ gridOsc_ge_abs_sub_add hω p.1 (mem_ratGridIcc_iff.mp p.2.2).2
  have hle_rat : gridOsc B T M ω ≤ gridOscRat B T M ω := by
    rw [gridOsc_of_pos B T hpos]
    refine Finset.sup'_le _ _ fun k _ ↦ csSup_le ⟨g k 0, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsub : ratGridIcc 0 δ ⊆ {u : ℝ≥0 | g k u ≤ gridOscRat B T M ω} := fun u hu ↦ by
      rw [mem_ofPred_eq, gridOscRat_of_pos B T hpos]; exact le_ciSup hbdd ⟨k, ⟨u, hu⟩⟩
    exact closure_minimal hsub (isClosed_le (hg_cont k) continuous_const)
      (icc_zero_subset_closure_ratGridIcc δ hs)
  exact le_antisymm hle_rat hrat_le

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- For any Brownian motion `IsBrownianReal B P`, `gridOsc B T M` and `gridOscRat B T M` are
`P`-almost surely equal. -/
theorem gridOsc_ae_eq_gridOscRat (hB : IsBrownianReal B P) (T : ℝ≥0) (M : ℕ) :
    gridOsc B T M =ᵐ[P] gridOscRat B T M :=
  hB.cont.mono fun _ hω ↦ gridOsc_eq_gridOscRat_of_continuous B T M hω

/-- `gridOscRat B T M` is `P`-a.e. measurable for any `IsBrownianReal B P`. -/
theorem aemeasurable_gridOscRat (hB : IsBrownianReal B P) (T : ℝ≥0) (M : ℕ) :
    AEMeasurable (gridOscRat B T M) P := by
  by_cases hM : M = 0
  · subst hM; simpa only [gridOscRat_def, ↓reduceIte] using aemeasurable_const
  have hfun : gridOscRat B T M = fun ω ↦
      ⨆ p : Fin M × ratGridIcc 0 (T / M),
        |B (((p.1 : ℕ) : ℝ≥0) * (T / M) + p.2.1) ω -
          B (((p.1 : ℕ) : ℝ≥0) * (T / M)) ω| :=
    funext (gridOscRat_of_pos B T (Nat.pos_of_ne_zero hM))
  rw [hfun]
  have : Countable (ratGridIcc 0 (T / M)) := (countable_ratGridIcc 0 (T / M)).to_subtype
  exact AEMeasurable.iSup fun p ↦
    continuous_abs.measurable.comp_aemeasurable ((hB.aemeasurable _).sub (hB.aemeasurable _))

/-- `gridOsc B T M` is `P`-a.e. measurable for any `IsBrownianReal B P`. -/
theorem aemeasurable_gridOsc (hB : IsBrownianReal B P) (T : ℝ≥0) (M : ℕ) :
    AEMeasurable (gridOsc B T M) P :=
  (aemeasurable_gridOscRat hB T M).congr (gridOsc_ae_eq_gridOscRat hB T M).symm

/-- `gridOsc B T M` is `P`-a.e. strongly measurable for any `IsBrownianReal B P`. -/
theorem aestronglyMeasurable_gridOsc (hB : IsBrownianReal B P) (T : ℝ≥0) (M : ℕ) :
    AEStronglyMeasurable (gridOsc B T M) P :=
  (aemeasurable_gridOsc hB T M).aestronglyMeasurable

/-- **Exponential tail bound for `gridOsc`**: for `IsBrownianReal B P`, any `T : ℝ≥0`, `M : ℕ`,
and `a > 0`,
`P.real {ω | a < gridOsc B T M ω} ≤ 4 * (M : ℝ) * Real.exp (-a ^ 2 / (2 * ((T / M : ℝ≥0) : ℝ)))`.
-/
theorem probReal_gridOsc_gt_le (hB : IsBrownianReal B P) (T : ℝ≥0) (M : ℕ)
    {a : ℝ} (ha : 0 < a) :
    P.real {ω | a < gridOsc B T M ω} ≤
      4 * (M : ℝ) * Real.exp (-a ^ 2 / (2 * ((T / M : ℝ≥0) : ℝ))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  by_cases hM : M = 0
  · subst hM
    have hempty : {ω | a < gridOsc B T 0 ω} = ∅ := by ext ω; simp [ha.not_gt]
    rw [hempty, measureReal_empty]; simp
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
  by_cases hT : T = 0
  · subst hT
    have hempty : {ω | a < gridOsc B 0 M ω} = ∅ := by ext ω; simp [ha.not_gt]
    rw [hempty, measureReal_empty]; positivity
  set δ : ℝ≥0 := T / M
  have hδ_pos : 0 < δ := div_pos (pos_iff_ne_zero.mpr hT) (Nat.cast_pos.mpr hM_pos)
  have hsub_ae : {ω | a < gridOsc B T M ω} ≤ᵐ[P]
      ⋃ k : Fin M,
        {ω | ∃ s : ℝ≥0, s ≤ δ ∧
          a < |B (((k : ℕ) : ℝ≥0) * δ + s) ω - B (((k : ℕ) : ℝ≥0) * δ) ω|} := by
    filter_upwards [hB.cont] with ω hω hlt
    rw [gridOsc_of_pos B T hM_pos] at hlt
    have hex : ∃ k : Fin M, a < sSup ((fun s : ℝ≥0 ↦
        |B (((k : ℕ) : ℝ≥0) * δ + s) ω - B (((k : ℕ) : ℝ≥0) * δ) ω|) '' Icc 0 δ) := by
      by_contra hno; push Not at hno
      exact hlt.not_ge (Finset.sup'_le _ _ fun k _ ↦ hno k)
    obtain ⟨k, hk⟩ := hex
    have hcont : Continuous fun u : ℝ≥0 ↦
        |B (((k : ℕ) : ℝ≥0) * δ + u) ω - B (((k : ℕ) : ℝ≥0) * δ) ω| :=
      continuous_abs.comp ((hω.comp (continuous_const.add continuous_id)).sub continuous_const)
    have hne : ((fun u : ℝ≥0 ↦
        |B (((k : ℕ) : ℝ≥0) * δ + u) ω - B (((k : ℕ) : ℝ≥0) * δ) ω|) '' Icc 0 δ).Nonempty :=
      ⟨_, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩
    rw [lt_csSup_iff (isCompact_Icc.bddAbove_image hcont.continuousOn) hne] at hk
    obtain ⟨_, ⟨s, hs, rfl⟩, haks⟩ := hk
    exact mem_iUnion.mpr ⟨k, s, hs.2, haks⟩
  have hmono : P.real {ω | a < gridOsc B T M ω} ≤
      P.real (⋃ k : Fin M, {ω | ∃ s : ℝ≥0, s ≤ δ ∧
        a < |B (((k : ℕ) : ℝ≥0) * δ + s) ω - B (((k : ℕ) : ℝ≥0) * δ) ω|}) := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  calc P.real {ω | a < gridOsc B T M ω}
      ≤ _ := hmono
    _ ≤ ∑ k : Fin M, P.real {ω | ∃ s : ℝ≥0, s ≤ δ ∧
          a < |B (((k : ℕ) : ℝ≥0) * δ + s) ω - B (((k : ℕ) : ℝ≥0) * δ) ω|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin M, 4 * Real.exp (-a ^ 2 / (2 * (δ : ℝ))) := Finset.sum_le_sum fun k _ ↦
        (hB.shift (((k : ℕ) : ℝ≥0) * δ)).probReal_exit_Icc_le_four_mul_exp ha hδ_pos
    _ = 4 * (M : ℝ) * Real.exp (-a ^ 2 / (2 * ((T / M : ℝ≥0) : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end RationalAndTail

/-! ### 3. Layer-Cake Integrability and Squared Expectation Bounds -/

section L2Bounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma lintegral_sq_gridOsc_le_log (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {M : ℕ} (hM : 0 < M) :
    ∫⁻ ω, ENNReal.ofReal ((gridOsc B T M ω) ^ 2) ∂P ≤
      ENNReal.ofReal (2 * ((T / M : ℝ≥0) : ℝ) * Real.log (2 * (M : ℝ) + 2) +
        4 * ((T / M : ℝ≥0) : ℝ)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  set δ : ℝ≥0 := T / M
  set δ_r : ℝ := (δ : ℝ)
  have hδ_pos : 0 < δ_r := NNReal.coe_pos.mpr (div_pos hT (Nat.cast_pos.mpr hM))
  have hlog_pos : 0 < Real.log (2 * (M : ℝ) + 2) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * M + 2))
  set R2 : ℝ := 2 * δ_r * Real.log (2 * (M : ℝ) + 2)
  have hR2_pos : 0 < R2 := by positivity
  rw [lintegral_eq_lintegral_meas_lt P (Eventually.of_forall fun ω ↦ sq_nonneg _)
    ((aemeasurable_gridOsc hB T M).pow_const 2)]
  have hsplit : Ioi (0 : ℝ) ⊆ Ioc 0 R2 ∪ Ioi R2 := fun u hu ↦
    (le_or_gt u R2).elim (fun h ↦ Or.inl ⟨hu, h⟩) Or.inr
  have hpart1 : ∫⁻ u in Ioc 0 R2, P {ω | u < (gridOsc B T M ω) ^ 2} ≤ ENNReal.ofReal R2 :=
    (lintegral_mono fun _ ↦ prob_le_one).trans (by simp [Real.volume_Ioc])
  let a : ℝ := -(1 / (2 * δ_r))
  have ha_neg : a < 0 := neg_lt_zero.mpr (by positivity)
  have hpart2 : ∫⁻ u in Ioi R2, P {ω | u < (gridOsc B T M ω) ^ 2} ≤
      ENNReal.ofReal (4 * δ_r) := by
    have hint : IntegrableOn (fun u : ℝ ↦ 4 * (M : ℝ) * Real.exp (a * u)) (Ioi R2) :=
      (integrableOn_exp_mul_Ioi ha_neg R2).const_mul (4 * (M : ℝ))
    have hpt : ∀ u ∈ Ioi R2,
        P {ω | u < (gridOsc B T M ω) ^ 2} ≤
          ENNReal.ofReal (4 * (M : ℝ) * Real.exp (a * u)) := by
      intro u hu
      have hu_pos : 0 < u := hR2_pos.trans hu
      have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hset : {ω | u < (gridOsc B T M ω) ^ 2} = {ω | Real.sqrt u < gridOsc B T M ω} := by
        ext ω; simp only [mem_ofPred_eq]
        exact ⟨fun h ↦ (Real.sqrt_sq (gridOsc_nonneg B T M ω)) ▸ Real.sqrt_lt_sqrt hu_pos.le h,
          fun h ↦ Real.sq_sqrt hu_pos.le ▸ pow_lt_pow_left₀ h hsqrt_pos.le two_ne_zero⟩
      have htail := probReal_gridOsc_gt_le hB T M hsqrt_pos
      have hexp_eq : -(Real.sqrt u) ^ 2 / (2 * ((T / M : ℝ≥0) : ℝ)) = a * u := by
        rw [Real.sq_sqrt hu_pos.le]; simp only [a, δ_r, δ]; ring
      rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      refine ENNReal.ofReal_le_ofReal ?_; rwa [hexp_eq] at htail
    have heval : ∫⁻ u in Ioi R2, ENNReal.ofReal (4 * (M : ℝ) * Real.exp (a * u)) =
        ENNReal.ofReal (∫ u in Ioi R2, 4 * (M : ℝ) * Real.exp (a * u)) :=
      (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)).symm
    have hcalc : ∫ u in Ioi R2, 4 * (M : ℝ) * Real.exp (a * u) =
        8 * (M : ℝ) / (2 * (M : ℝ) + 2) * δ_r := by
      rw [integral_const_mul, integral_exp_mul_Ioi ha_neg R2,
        show a * R2 = -Real.log (2 * (M : ℝ) + 2) by simp only [a, R2]; field_simp [hδ_pos.ne'],
        Real.exp_neg, Real.exp_log (by linarith : 0 < 2 * (M : ℝ) + 2)]
      simp only [a]; field_simp [hδ_pos.ne', (by linarith : (2 * (M : ℝ) + 2) ≠ 0)]; ring
    have hbd : 8 * (M : ℝ) / (2 * (M : ℝ) + 2) * δ_r ≤ 4 * δ_r :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith)) hδ_pos.le
    exact (setLIntegral_mono' (μ := volume) measurableSet_Ioi hpt).trans
      (heval.le.trans (by rw [hcalc]; exact ENNReal.ofReal_le_ofReal hbd))
  calc ∫⁻ u in Ioi 0, P {ω | u < (gridOsc B T M ω) ^ 2}
      ≤ ∫⁻ u in Ioc 0 R2 ∪ Ioi R2, P {ω | u < (gridOsc B T M ω) ^ 2} := lintegral_mono_set hsplit
    _ ≤ (∫⁻ u in Ioc 0 R2, P {ω | u < (gridOsc B T M ω) ^ 2}) +
          ∫⁻ u in Ioi R2, P {ω | u < (gridOsc B T M ω) ^ 2} := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal R2 + ENNReal.ofReal (4 * δ_r) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (R2 + 4 * δ_r) := (ENNReal.ofReal_add hR2_pos.le (by positivity)).symm

/-- **Logarithmic $L^2$ expectation bound** for `gridOsc` (Solo--Wang 2021, Lemma 1). -/
theorem integral_sq_gridOsc_le_log (hB : IsBrownianReal B P) (T : ℝ≥0) (M : ℕ) :
    ∫ ω, (gridOsc B T M ω) ^ 2 ∂P ≤
      2 * ((T / M : ℝ≥0) : ℝ) * Real.log (2 * (M : ℝ) + 2) + 4 * ((T / M : ℝ≥0) : ℝ) := by
  by_cases hM : M = 0
  · subst hM; simp
  by_cases hT : T = 0
  · subst hT; simp
  have hlin := lintegral_sq_gridOsc_le_log hB (pos_iff_ne_zero.mpr hT) (Nat.pos_of_ne_zero hM)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg _)
    ((aemeasurable_gridOsc hB T M).pow_const 2).aestronglyMeasurable]
  have hrhs_nn : 0 ≤
      2 * ((T / M : ℝ≥0) : ℝ) * Real.log (2 * (M : ℝ) + 2) + 4 * ((T / M : ℝ≥0) : ℝ) := by
    have hlog : 0 ≤ Real.log (2 * (M : ℝ) + 2) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * M + 2))
    positivity
  simpa only [ENNReal.toReal_ofReal hrhs_nn] using
    ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hlin

/-- Square-integrability of `(gridOsc B T M ·) ^ 2` for any `IsBrownianReal B P`. -/
theorem integrable_sq_gridOsc (hB : IsBrownianReal B P) (T : ℝ≥0) (M : ℕ) :
    Integrable (fun ω ↦ (gridOsc B T M ω) ^ 2) P := by
  by_cases hM : M = 0
  · subst hM; exact (integrable_zero Ω ℝ P).congr (Eventually.of_forall fun ω ↦ by simp)
  by_cases hT : T = 0
  · subst hT; exact (integrable_zero Ω ℝ P).congr (Eventually.of_forall fun ω ↦ by simp)
  refine ⟨((aemeasurable_gridOsc hB T M).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun ω ↦ (‖(gridOsc B T M ω) ^ 2‖ₑ : ℝ≥0∞)) =
      fun ω ↦ ENNReal.ofReal ((gridOsc B T M ω) ^ 2) from
    funext fun ω ↦ Real.eNorm_of_nonneg (sq_nonneg _)]
  exact (lintegral_sq_gridOsc_le_log hB (pos_iff_ne_zero.mpr hT)
    (Nat.pos_of_ne_zero hM)).trans_lt ENNReal.ofReal_lt_top

/-- `gridOsc B T M` lies in `L^2(P)` for any `IsBrownianReal B P`. -/
theorem memLp_gridOsc (hB : IsBrownianReal B P) (T : ℝ≥0) (M : ℕ) :
    MemLp (gridOsc B T M) 2 P :=
  (memLp_two_iff_integrable_sq (aestronglyMeasurable_gridOsc hB T M)).mpr
    (integrable_sq_gridOsc hB T M)

/-- **Main squared-oscillation expectation bound (Solo--Wang 2021, Lemma 1)**:
for `IsBrownianReal B P`, `0 < T`, `ε > 0`, and `0 < M`,
`∫ ω, (gridOsc B T M ω) ^ 2 ∂P ≤ C * ((T / M : ℝ≥0) : ℝ) ^ (1 - ε)` with explicit
`M`-independent constant `C = 2 * (4 * (T : ℝ)) ^ ε / ε + 4 * (T : ℝ) ^ ε`. -/
theorem integral_sq_gridOsc_le (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hM : 0 < M) :
    ∫ ω, (gridOsc B T M ω) ^ 2 ∂P ≤
      (2 * (4 * (T : ℝ)) ^ ε / ε + 4 * (T : ℝ) ^ ε) *
        ((T / M : ℝ≥0) : ℝ) ^ (1 - ε) := by
  set δ_r : ℝ := ((T / M : ℝ≥0) : ℝ)
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hδ_eq : δ_r = (T : ℝ) / (M : ℝ) := by simp [δ_r]
  have hδ_pos : 0 < δ_r := by rw [hδ_eq]; exact div_pos hT_pos hM_pos
  have hδ_le_T : δ_r ≤ (T : ℝ) := by rw [hδ_eq]; exact div_le_self hT_pos.le hM_ge
  have hδ_split : δ_r = δ_r ^ ε * δ_r ^ (1 - ε) := by
    rw [← Real.rpow_add hδ_pos, add_sub_cancel, Real.rpow_one]
  set u : ℝ := 4 * (T : ℝ) / δ_r
  have hu_pos : 0 < u := by positivity
  have hu_eq : u = 4 * (M : ℝ) := by
    simp only [u, hδ_eq]; field_simp [hT_pos.ne', hM_pos.ne']
  have hlog_le_rpow : Real.log (2 * (M : ℝ) + 2) ≤ u ^ ε / ε := by
    have h1 : Real.log (2 * (M : ℝ) + 2) ≤ Real.log u :=
      Real.log_le_log (by linarith) (by rw [hu_eq]; linarith)
    have h2 : ε * Real.log u ≤ u ^ ε := by
      rw [← Real.log_rpow hu_pos ε]
      exact Real.log_le_self (Real.rpow_pos_of_pos hu_pos ε).le
    exact h1.trans ((le_div_iff₀' hε).mpr h2)
  have hterm1 : 2 * δ_r * Real.log (2 * (M : ℝ) + 2) ≤
      (2 * (4 * (T : ℝ)) ^ ε / ε) * δ_r ^ (1 - ε) := by
    have hpow : δ_r * u ^ ε = (4 * (T : ℝ)) ^ ε * δ_r ^ (1 - ε) := by
      have hδ_eps_ne : δ_r ^ ε ≠ 0 := (Real.rpow_pos_of_pos hδ_pos ε).ne'
      calc δ_r * u ^ ε
          = (δ_r ^ ε * δ_r ^ (1 - ε)) * ((4 * (T : ℝ)) ^ ε / δ_r ^ ε) := by
            rw [Real.div_rpow (by positivity) hδ_pos.le ε, ← hδ_split]
        _ = (4 * (T : ℝ)) ^ ε * δ_r ^ (1 - ε) := by field_simp [hδ_eps_ne]
    calc 2 * δ_r * Real.log (2 * (M : ℝ) + 2)
        ≤ 2 * δ_r * (u ^ ε / ε) := mul_le_mul_of_nonneg_left hlog_le_rpow (by positivity)
      _ = 2 * (δ_r * u ^ ε) / ε := by ring
      _ = (2 * (4 * (T : ℝ)) ^ ε / ε) * δ_r ^ (1 - ε) := by rw [hpow]; ring
  have hterm2 : 4 * δ_r ≤ (4 * (T : ℝ) ^ ε) * δ_r ^ (1 - ε) := by
    have hδ_pow_le : δ_r ^ ε ≤ (T : ℝ) ^ ε := Real.rpow_le_rpow hδ_pos.le hδ_le_T hε.le
    calc 4 * δ_r = 4 * (δ_r ^ ε * δ_r ^ (1 - ε)) := by rw [← hδ_split]
      _ ≤ 4 * ((T : ℝ) ^ ε * δ_r ^ (1 - ε)) := by gcongr
      _ = (4 * (T : ℝ) ^ ε) * δ_r ^ (1 - ε) := by ring
  calc ∫ ω, (gridOsc B T M ω) ^ 2 ∂P
      ≤ 2 * δ_r * Real.log (2 * (M : ℝ) + 2) + 4 * δ_r := integral_sq_gridOsc_le_log hB T M
    _ ≤ (2 * (4 * (T : ℝ)) ^ ε / ε) * δ_r ^ (1 - ε) +
          (4 * (T : ℝ) ^ ε) * δ_r ^ (1 - ε) := add_le_add hterm1 hterm2
    _ = (2 * (4 * (T : ℝ)) ^ ε / ε + 4 * (T : ℝ) ^ ε) * δ_r ^ (1 - ε) := by ring

/-- `∑ j : Fin d, gridOsc (W j) T M` lies in `L^2(P)` when each coordinate is Brownian. -/
theorem memLp_sum_gridOsc {d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (T : ℝ≥0) (M : ℕ) :
    MemLp (fun ω ↦ ∑ j : Fin d, gridOsc (W j) T M ω) 2 P :=
  memLp_finsetSum Finset.univ fun j _ ↦ memLp_gridOsc (hW j) T M

/-- The squared sum `(∑ j : Fin d, gridOsc (W j) T M ·) ^ 2` is `P`-integrable. -/
theorem integrable_sq_sum_gridOsc {d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (T : ℝ≥0) (M : ℕ) :
    Integrable (fun ω ↦ (∑ j : Fin d, gridOsc (W j) T M ω) ^ 2) P :=
  (memLp_sum_gridOsc hW T M).integrable_sq

/-- Cauchy--Schwarz reduction of the squared coordinate-oscillation sum to `d` times the
sum of single-coordinate squared expectations. -/
theorem integral_sq_sum_gridOsc_le_card_mul_sum {d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (T : ℝ≥0) (M : ℕ) :
    ∫ ω, (∑ j : Fin d, gridOsc (W j) T M ω) ^ 2 ∂P ≤
      (d : ℝ) * ∑ j : Fin d, ∫ ω, (gridOsc (W j) T M ω) ^ 2 ∂P := by
  have hint_rhs : Integrable (fun ω ↦ (d : ℝ) * ∑ j : Fin d, (gridOsc (W j) T M ω) ^ 2) P :=
    (integrable_finsetSum Finset.univ fun j _ ↦ integrable_sq_gridOsc (hW j) T M).const_mul _
  have hpt : ∀ ω, (∑ j : Fin d, gridOsc (W j) T M ω) ^ 2 ≤
      (d : ℝ) * ∑ j : Fin d, (gridOsc (W j) T M ω) ^ 2 := fun ω ↦ by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ gridOsc (W j) T M ω)
  calc ∫ ω, (∑ j : Fin d, gridOsc (W j) T M ω) ^ 2 ∂P
      ≤ ∫ ω, (d : ℝ) * ∑ j : Fin d, (gridOsc (W j) T M ω) ^ 2 ∂P :=
        integral_mono (integrable_sq_sum_gridOsc hW T M) hint_rhs hpt
    _ = (d : ℝ) * ∑ j : Fin d, ∫ ω, (gridOsc (W j) T M ω) ^ 2 ∂P := by
        rw [integral_const_mul,
          integral_finsetSum Finset.univ fun j _ ↦ integrable_sq_gridOsc (hW j) T M]

/-- **Multidimensional sum squared-oscillation bound**: for `W : Fin d → ℝ≥0 → Ω → ℝ` with
each coordinate `IsBrownianReal (W j) P`, `0 < T`, `ε > 0`, and `0 < M`,
`∫ ω, (∑ j : Fin d, gridOsc (W j) T M ω) ^ 2 ∂P ≤ d^2 * C * ((T / M : ℝ≥0) : ℝ) ^ (1 - ε)`.
-/
theorem integral_sq_sum_gridOsc_le {d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) {T : ℝ≥0} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    {M : ℕ} (hM : 0 < M) :
    ∫ ω, (∑ j : Fin d, gridOsc (W j) T M ω) ^ 2 ∂P ≤
      (d : ℝ) ^ 2 * (2 * (4 * (T : ℝ)) ^ ε / ε + 4 * (T : ℝ) ^ ε) *
        ((T / M : ℝ≥0) : ℝ) ^ (1 - ε) := by
  calc ∫ ω, (∑ j : Fin d, gridOsc (W j) T M ω) ^ 2 ∂P
      ≤ (d : ℝ) * ∑ j : Fin d, ∫ ω, (gridOsc (W j) T M ω) ^ 2 ∂P :=
        integral_sq_sum_gridOsc_le_card_mul_sum hW T M
    _ ≤ (d : ℝ) * ∑ _j : Fin d,
          (2 * (4 * (T : ℝ)) ^ ε / ε + 4 * (T : ℝ) ^ ε) * ((T / M : ℝ≥0) : ℝ) ^ (1 - ε) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ integral_sq_gridOsc_le (hW j) hT hε hM) (Nat.cast_nonneg d)
    _ = (d : ℝ) ^ 2 * (2 * (4 * (T : ℝ)) ^ ε / ε + 4 * (T : ℝ) ^ ε) *
          ((T / M : ℝ≥0) : ℝ) ^ (1 - ε) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end L2Bounds

end Papers.arxiv_2504_12631
