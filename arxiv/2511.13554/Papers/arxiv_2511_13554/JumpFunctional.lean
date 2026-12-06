module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.Compactness
public import Papers.arxiv_2511_13554.UniformMomentBounds

import Papers.arxiv_2511_13554.DeterministicLemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Jump Functional, Skorokhod Continuity, and Scheme Jump Vanishing

This module formalizes the left-limit and maximum-jump functional on `SkorokhodD01`, establishes
its $J_1$-Lipschitz continuity (Lemma 5.11), proves closedness of
continuous/monotone/nonnegative/integer-valued path subsets and continuity of subtraction at a
continuous path together with the step-modulus addition bound, and derives the Poisson tail bound
and asymptotic vanishing of jumps exceeding `1` for the Hawkes iVi simulation scheme
(Lemma 5.6), under standard Lean axioms.

## Main declarations

* Section 1 (Lemma 5.11):
  `Papers.arxiv_2511_13554.leftLimAt`, `Papers.arxiv_2511_13554.jumpAt`,
  `Papers.arxiv_2511_13554.maxJumpFunctional`,
  `Papers.arxiv_2511_13554.lipschitzWith_maxJumpFunctional`,
  `Papers.arxiv_2511_13554.continuous_maxJumpFunctional`,
  `Papers.arxiv_2511_13554.continuous_iff_maxJumpFunctional_eq_zero`,
  `Papers.arxiv_2511_13554.maxJumpFunctional_flatRightInterpD01`.
* Section 2 (closed sets, subtraction continuity, and classical modulus):
  `Papers.arxiv_2511_13554.isClosed_continuous_skorokhodD01`,
  `Papers.arxiv_2511_13554.isClosed_monotone_skorokhodD01`,
  `Papers.arxiv_2511_13554.isClosed_nonneg_skorokhodD01`,
  `Papers.arxiv_2511_13554.isClosed_eval_zero_eq_zero`,
  `Papers.arxiv_2511_13554.isClosed_nat_valued_skorokhodD01`,
  `Papers.arxiv_2511_13554.tendsto_uniform_of_tendsto_continuous`,
  `Papers.arxiv_2511_13554.continuousAt_sub_of_continuous_snd`,
  `Papers.arxiv_2511_13554.contModulus01`,
  `Papers.arxiv_2511_13554.skorokhodStepModulus_le_contModulus01`,
  `Papers.arxiv_2511_13554.skorokhodStepModulus_add_le`.
* Section 3 (Lemma 5.6):
  `Papers.arxiv_2511_13554.HawkesIviScheme.maxJumpFunctional_schemeCountD01`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.maxJumpFunctional_schemeLambdaD01`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.one_lt_maxJumpFunctional_schemeCountD01_iff`,
  `Papers.arxiv_2511_13554.poissonMeasure_real_two_le`,
  `HawkesIviScheme.measureReal_maxJumpFunctional_schemeCountD01_gt_one_le`,
  `Papers.arxiv_2511_13554.contModulusOnIcc`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.maxJumpFunctional_schemeLambdaD01_le`,
  `Papers.arxiv_2511_13554.tendsto_integral_maxJumpFunctional_schemeLambdaD01`,
  `Papers.arxiv_2511_13554.tendsto_measureReal_maxJumpFunctional_schemeCountD01_gt_one`.

## Source correspondence

* Lemma 5.11 (`main.tex` L1382–1405):
  `leftLimAt`, `jumpAt`, `maxJumpFunctional`, `lipschitzWith_maxJumpFunctional`,
  `continuous_maxJumpFunctional`.
* Lemma 5.6 (`main.tex` L1109–1158):
  `poissonMeasure_real_two_le`,
  `HawkesIviScheme.measureReal_maxJumpFunctional_schemeCountD01_gt_one_le`,
  `HawkesIviScheme.maxJumpFunctional_schemeLambdaD01_le`,
  `tendsto_integral_maxJumpFunctional_schemeLambdaD01`,
  `tendsto_measureReal_maxJumpFunctional_schemeCountD01_gt_one`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2511_13554

local notation "I" => Set.Icc (0 : ℝ) 1

/-! ### 1. Left Limits, Jumps, and `maxJumpFunctional` -/

section JumpFunctional

/-- Left limit of a càdlàg path `f : SkorokhodD01` at `t ∈ [0, 1]`, returning `f 0` at `t = 0`. -/
@[nolint defsWithUnderscore]
def leftLimAt (f : SkorokhodD01) (t : I) : ℝ :=
  if ht : (0 : I) < t then Classical.choose (f.isCadlag.exists_tendsto_nhdsLT ht) else f 0

/-- At `t = 0`, the left limit is `f 0`. -/
@[simp]
theorem leftLimAt_zero (f : SkorokhodD01) : leftLimAt f 0 = f 0 := by
  rw [leftLimAt]
  split_ifs with h
  · exact absurd h (lt_irrefl 0)
  · rfl

/-- For `0 < t`, `f` converges to `leftLimAt f t` along `𝓝[<] t`. -/
theorem tendsto_nhdsLT_leftLimAt (f : SkorokhodD01) {t : I} (ht : 0 < t) :
    Tendsto f (𝓝[<] t) (𝓝 (leftLimAt f t)) := by
  rw [leftLimAt]
  split_ifs
  exact Classical.choose_spec (f.isCadlag.exists_tendsto_nhdsLT ht)

/-- Uniqueness of the left limit at `0 < t` in `[0, 1]`. -/
theorem leftLimAt_eq_of_tendsto_nhdsLT {f : SkorokhodD01} {t : I} {L : ℝ} (ht : 0 < t)
    (h : Tendsto f (𝓝[<] t) (𝓝 L)) : leftLimAt f t = L := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  exact tendsto_nhds_unique (tendsto_nhdsLT_leftLimAt f ht) h

/-- Left limits commute with strictly increasing time changes on `[0, 1]`. -/
theorem leftLimAt_comp_timeChange01 (f : SkorokhodD01) (lam : TimeChange01) (t : I) :
    leftLimAt ⟨f ∘ lam, lam.isCadlagOnIcc_comp f.isCadlag⟩ t = leftLimAt f (lam t) := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht
  · rw [← ht0, lam.map_zero, leftLimAt_zero, leftLimAt_zero,
      SkorokhodD01.mk_apply, Function.comp_apply, lam.map_zero]
  · have hlam_pos : 0 < lam t := by simpa only [lam.map_zero] using lam.strictMono ht
    exact leftLimAt_eq_of_tendsto_nhdsLT ht
      ((tendsto_nhdsLT_leftLimAt f hlam_pos).comp (lam.tendsto_nhdsLT t))

/-- A càdlàg path on `[0, 1]` is continuous at `t` iff `leftLimAt f t = f t`. -/
theorem continuousAt_iff_leftLimAt_eq (f : SkorokhodD01) (t : I) :
    ContinuousAt (f : I → ℝ) t ↔ leftLimAt f t = f t := by
  constructor
  · intro hf
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht
    · rw [← ht0, leftLimAt_zero]
    · exact leftLimAt_eq_of_tendsto_nhdsLT ht (hf.tendsto.mono_left nhdsWithin_le_nhds)
  · intro h
    have huniv : (Set.Iio t ∪ {t}) ∪ Set.Ioi t = Set.univ := by
      ext s
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
        iff_true]
      rcases lt_trichotomy s t with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inl (Or.inr heq)
      · exact Or.inr hgt
    rw [ContinuousAt, ← nhdsWithin_univ, ← huniv, nhdsWithin_union, nhdsWithin_union]
    refine Tendsto.sup (Tendsto.sup ?_ ?_) ?_
    · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht
      · have hempty : Set.Iio t = ∅ := by
          ext s
          simp only [Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
          rw [← ht0]
          exact unitInterval.nonneg'
        rw [hempty, nhdsWithin_empty]
        exact tendsto_bot
      · rw [← h]
        exact tendsto_nhdsLT_leftLimAt f ht
    · rw [nhdsWithin_singleton]
      exact tendsto_pure_nhds f t
    · rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with ht1 | ht
      · have hempty : Set.Ioi t = ∅ := by
          ext s
          simp only [Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
          rw [ht1]
          exact unitInterval.le_one'
        rw [hempty, nhdsWithin_empty]
        exact tendsto_bot
      · exact f.isCadlag.tendsto_nhdsGT ht

/-- Jump `Δf(t) = f(t) - f(t-)` of `f : SkorokhodD01` at `t ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
def jumpAt (f : SkorokhodD01) (t : I) : ℝ := f t - leftLimAt f t

theorem jumpAt_def (f : SkorokhodD01) (t : I) : jumpAt f t = f t - leftLimAt f t := by
  rw [jumpAt]

/-- At `t = 0`, the jump is `0`. -/
@[simp]
theorem jumpAt_zero (f : SkorokhodD01) : jumpAt f 0 = 0 := by
  rw [jumpAt_def, leftLimAt_zero, sub_self]

/-- Jumps commute with strictly increasing time changes on `[0, 1]`. -/
theorem jumpAt_comp_timeChange01 (f : SkorokhodD01) (lam : TimeChange01) (t : I) :
    jumpAt ⟨f ∘ lam, lam.isCadlagOnIcc_comp f.isCadlag⟩ t = jumpAt f (lam t) := by
  rw [jumpAt_def, jumpAt_def, leftLimAt_comp_timeChange01]
  rfl

/-- A càdlàg path on `[0, 1]` is continuous iff every jump is zero. -/
theorem continuous_iff_forall_jumpAt_eq_zero (f : SkorokhodD01) :
    Continuous (f : I → ℝ) ↔ ∀ t : I, jumpAt f t = 0 := by
  rw [continuous_iff_continuousAt]
  refine forall_congr' fun t ↦ ?_
  rw [continuousAt_iff_leftLimAt_eq, jumpAt_def, sub_eq_zero, eq_comm]

/-- Maximum jump functional `f ↦ sup_{t ∈ [0, 1]} |Δf(t)|` on `SkorokhodD01`. -/
@[nolint defsWithUnderscore]
def maxJumpFunctional (f : SkorokhodD01) : ℝ := sSup (Set.range fun t : I ↦ |jumpAt f t|)

theorem maxJumpFunctional_def (f : SkorokhodD01) :
    maxJumpFunctional f = sSup (Set.range fun t : I ↦ |jumpAt f t|) := by
  rw [maxJumpFunctional]

private lemma abs_leftLimAt_le_supAbsFunctional (f : SkorokhodD01) (t : I) :
    |leftLimAt f t| ≤ supAbsFunctional f := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht
  · rw [← ht0, leftLimAt_zero]
    exact abs_apply_le_supAbsFunctional f 0
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    exact le_of_tendsto (tendsto_nhdsLT_leftLimAt f ht).abs
      (Eventually.of_forall fun s ↦ abs_apply_le_supAbsFunctional f s)

private lemma bddAbove_range_abs_jumpAt (f : SkorokhodD01) :
    BddAbove (Set.range fun t : I ↦ |jumpAt f t|) := by
  refine ⟨2 * supAbsFunctional f, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [jumpAt_def]
  linarith [abs_sub (f t) (leftLimAt f t), abs_apply_le_supAbsFunctional f t,
    abs_leftLimAt_le_supAbsFunctional f t]

/-- `maxJumpFunctional f` is nonnegative. -/
theorem maxJumpFunctional_nonneg (f : SkorokhodD01) : 0 ≤ maxJumpFunctional f := by
  rw [maxJumpFunctional_def]
  exact le_csSup_of_le (bddAbove_range_abs_jumpAt f) ⟨0, rfl⟩ (abs_nonneg _)

/-- Every jump magnitude is bounded by `maxJumpFunctional f`. -/
theorem abs_jumpAt_le_maxJumpFunctional (f : SkorokhodD01) (t : I) :
    |jumpAt f t| ≤ maxJumpFunctional f := by
  rw [maxJumpFunctional_def]
  exact le_csSup (bddAbove_range_abs_jumpAt f) ⟨t, rfl⟩

/-- Upper bound for `maxJumpFunctional f` from a uniform jump bound. -/
theorem maxJumpFunctional_le {f : SkorokhodD01} {c : ℝ} (hc : ∀ t : I, |jumpAt f t| ≤ c) :
    maxJumpFunctional f ≤ c := by
  rw [maxJumpFunctional_def]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hc t)

@[simp]
theorem maxJumpFunctional_const (c : ℝ) : maxJumpFunctional (SkorokhodD01.const c) = 0 := by
  refine le_antisymm (maxJumpFunctional_le fun t ↦ ?_) (maxJumpFunctional_nonneg _)
  have hc : Continuous (SkorokhodD01.const c : I → ℝ) := continuous_const
  rw [(continuous_iff_forall_jumpAt_eq_zero _).mp hc t, abs_zero]

@[simp]
theorem maxJumpFunctional_zero : maxJumpFunctional 0 = 0 := maxJumpFunctional_const 0

@[simp]
theorem maxJumpFunctional_neg (f : SkorokhodD01) :
    maxJumpFunctional (-f) = maxJumpFunctional f := by
  have hlim : ∀ t : I, leftLimAt (-f) t = -leftLimAt f t := fun t ↦ by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht
    · rw [← ht0, leftLimAt_zero, leftLimAt_zero]; rfl
    · exact leftLimAt_eq_of_tendsto_nhdsLT ht ((tendsto_nhdsLT_leftLimAt f ht).neg)
  have hjump : ∀ t : I, |jumpAt (-f) t| = |jumpAt f t| := fun t ↦ by
    rw [jumpAt_def, jumpAt_def, hlim t, SkorokhodD01.neg_apply,
      show -f t - -leftLimAt f t = -(f t - leftLimAt f t) by ring, abs_neg]
  simp only [maxJumpFunctional_def, hjump]

/-- `maxJumpFunctional` is invariant under strictly increasing time changes of `[0, 1]`. -/
theorem maxJumpFunctional_comp_timeChange01 (f : SkorokhodD01) (lam : TimeChange01) :
    maxJumpFunctional ⟨f ∘ lam, lam.isCadlagOnIcc_comp f.isCadlag⟩ = maxJumpFunctional f := by
  refine le_antisymm (maxJumpFunctional_le fun t ↦ ?_) (maxJumpFunctional_le fun t ↦ ?_)
  · rw [jumpAt_comp_timeChange01]
    exact abs_jumpAt_le_maxJumpFunctional f (lam t)
  · have h := abs_jumpAt_le_maxJumpFunctional
      ⟨f ∘ lam, lam.isCadlagOnIcc_comp f.isCadlag⟩ (lam⁻¹ t)
    rwa [jumpAt_comp_timeChange01, lam.apply_inv_apply] at h

private lemma maxJumpFunctional_sub_le_two_mul_cost (f g : SkorokhodD01) (lam : TimeChange01) :
    maxJumpFunctional f - maxJumpFunctional g ≤ 2 * skorokhodJ1Cost f g lam := by
  let f_lam : SkorokhodD01 := ⟨f ∘ lam, lam.isCadlagOnIcc_comp f.isCadlag⟩
  rw [← maxJumpFunctional_comp_timeChange01 f lam]
  refine sub_le_iff_le_add.mpr (maxJumpFunctional_le fun t ↦ ?_)
  have hval : ∀ s : I, |f_lam s - g s| ≤ skorokhodJ1Cost f g lam := fun s ↦
    abs_apply_sub_le_skorokhodJ1Cost f g lam s
  have hleft : |leftLimAt f_lam t - leftLimAt g t| ≤ skorokhodJ1Cost f g lam := by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht
    · rw [← ht0, leftLimAt_zero, leftLimAt_zero]
      exact hval 0
    · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
      exact le_of_tendsto
        ((tendsto_nhdsLT_leftLimAt f_lam ht).sub (tendsto_nhdsLT_leftLimAt g ht)).abs
        (Eventually.of_forall hval)
  have hjump : |jumpAt f_lam t - jumpAt g t| ≤ 2 * skorokhodJ1Cost f g lam := by
    rw [jumpAt_def, jumpAt_def,
      show (f_lam t - leftLimAt f_lam t) - (g t - leftLimAt g t) =
        (f_lam t - g t) - (leftLimAt f_lam t - leftLimAt g t) by ring]
    exact (abs_sub _ _).trans (by linarith [hval t, hleft])
  change |jumpAt f_lam t| ≤ 2 * skorokhodJ1Cost f g lam + maxJumpFunctional g
  calc |jumpAt f_lam t|
      = |(jumpAt f_lam t - jumpAt g t) + jumpAt g t| := by ring_nf
    _ ≤ |jumpAt f_lam t - jumpAt g t| + |jumpAt g t| := abs_add_le _ _
    _ ≤ 2 * skorokhodJ1Cost f g lam + maxJumpFunctional g :=
        add_le_add hjump (abs_jumpAt_le_maxJumpFunctional g t)

/-- Explicit $2$-Lipschitz bound `|maxJumpFunctional f - maxJumpFunctional g| ≤ 2 * dist f g`. -/
theorem abs_maxJumpFunctional_sub_le (f g : SkorokhodD01) :
    |maxJumpFunctional f - maxJumpFunctional g| ≤ 2 * dist f g := by
  rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2), SkorokhodD01.dist_eq, skorokhodJ1Dist_def]
  refine le_ciInf fun lam ↦ ?_
  rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
  exact abs_sub_le_iff.mpr ⟨maxJumpFunctional_sub_le_two_mul_cost f g lam, by
    simpa [skorokhodJ1Cost_inv] using maxJumpFunctional_sub_le_two_mul_cost g f lam⁻¹⟩

/-- `maxJumpFunctional` is `2`-Lipschitz for Billingsley's $J_1$ metric. -/
theorem lipschitzWith_maxJumpFunctional : LipschitzWith 2 maxJumpFunctional :=
  lipschitzWith_iff_dist_le_mul.mpr fun f g ↦ by
    simpa [Real.dist_eq] using abs_maxJumpFunctional_sub_le f g

/-- `maxJumpFunctional` is continuous for the Skorokhod $J_1$ topology
(Lemma 5.11). -/
@[continuity, fun_prop]
theorem continuous_maxJumpFunctional : Continuous maxJumpFunctional :=
  lipschitzWith_maxJumpFunctional.continuous

/-- A path in `SkorokhodD01` is continuous iff `maxJumpFunctional f = 0`. -/
theorem continuous_iff_maxJumpFunctional_eq_zero (f : SkorokhodD01) :
    Continuous (f : I → ℝ) ↔ maxJumpFunctional f = 0 := by
  rw [continuous_iff_forall_jumpAt_eq_zero]
  refine ⟨fun h ↦ le_antisymm (maxJumpFunctional_le fun t ↦ by simp [h t])
    (maxJumpFunctional_nonneg f), fun h t ↦ ?_⟩
  have hle := abs_jumpAt_le_maxJumpFunctional f t
  rw [h] at hle
  exact abs_nonpos_iff.mp hle

private lemma exists_nat_lt_and_le_add_one_of_pos {x : ℝ} (hx : 0 < x) :
    ∃ m : ℕ, (m : ℝ) < x ∧ x ≤ (m : ℝ) + 1 := by
  rcases eq_or_lt_of_le (Nat.floor_le hx.le) with hfl | hlt
  · have hpos : 0 < ⌊x⌋₊ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hfl; linarith
    refine ⟨⌊x⌋₊ - 1, ?_, ?_⟩ <;> (rw [Nat.cast_sub hpos]; push_cast; linarith)
  · exact ⟨⌊x⌋₊, hlt, (Nat.lt_floor_add_one x).le⟩

private lemma leftLimAt_flatRightInterpD01_of_lt {a : ℕ → ℝ} {n m : ℕ} (hn : 0 < n) {t : I}
    (ht : 0 < t) (hm1 : (m : ℝ) < (n : ℝ) * (t : ℝ)) (hm2 : (n : ℝ) * (t : ℝ) ≤ (m : ℝ) + 1) :
    leftLimAt (flatRightInterpD01 a n) t = a m := by
  refine leftLimAt_eq_of_tendsto_nhdsLT ht ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hopen : IsOpen {s : I | (m : ℝ) < (n : ℝ) * (s : ℝ)} :=
    isOpen_lt continuous_const (by fun_prop)
  have hmem : {s : I | (m : ℝ) < (n : ℝ) * (s : ℝ)} ∈ 𝓝[<] t :=
    nhdsWithin_le_nhds (hopen.mem_nhds hm1)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hmem, self_mem_nhdsWithin] with s hs1 hs2
  have hlt : (n : ℝ) * (s : ℝ) < (m : ℝ) + 1 :=
    (mul_lt_mul_of_pos_left hs2 hn_pos).trans_le hm2
  have hfl : ⌊(n : ℝ) * (s : ℝ)⌋₊ = m :=
    (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) s.2.1)).mpr ⟨hs1.le, hlt⟩
  simp [flatRightInterpD01_apply, hfl]

/-- Exact evaluation of `maxJumpFunctional` on a flat-right interpolation `flatRightInterpD01 a n`
for `n ≥ 1`. -/
theorem maxJumpFunctional_flatRightInterpD01 (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    maxJumpFunctional (flatRightInterpD01 a n) =
      (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn⟩ (fun i ↦ |a (i + 1) - a i|) := by
  have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
  refine le_antisymm (maxJumpFunctional_le fun t ↦ ?_) (Finset.sup'_le hne _ fun i hi ↦ ?_)
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht
    · rw [← ht0, jumpAt_zero, abs_zero]
      exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |a (i + 1) - a i|)
        (Finset.mem_range.mpr hn))
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hx_pos : 0 < (n : ℝ) * (t : ℝ) := mul_pos hn_pos ht
      obtain ⟨m, hm1, hm2⟩ := exists_nat_lt_and_le_add_one_of_pos hx_pos
      have hleft := leftLimAt_flatRightInterpD01_of_lt (a := a) hn ht hm1 hm2
      rw [jumpAt_def, hleft, flatRightInterpD01_apply]
      rcases lt_or_eq_of_le hm2 with hlt | heq
      · have hfl : ⌊(n : ℝ) * (t : ℝ)⌋₊ = m :=
          (Nat.floor_eq_iff (mul_nonneg hn_pos.le t.2.1)).mpr ⟨hm1.le, hlt⟩
        rw [hfl, sub_self, abs_zero]
        exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |a (i + 1) - a i|)
          (Finset.mem_range.mpr hn))
      · have hfl : ⌊(n : ℝ) * (t : ℝ)⌋₊ = m + 1 := by
          rw [heq, ← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]
        have hm_lt : m < n := by
          have hle : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
            push_cast; rw [← heq]
            simpa using mul_le_mul_of_nonneg_left t.2.2 hn_pos.le
          exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.cast_le.mp hle))
        rw [hfl]
        exact Finset.le_sup' (fun i ↦ |a (i + 1) - a i|) (Finset.mem_range.mpr hm_lt)
  · have hi_lt : i < n := Finset.mem_range.mp hi
    let t : I := ⟨((i + 1 : ℕ) : ℝ) / (n : ℝ),
      unitInterval.div_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_le.mpr hi_lt)⟩
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have ht_pos : 0 < t := Subtype.coe_lt_coe.mp
      (div_pos (Nat.cast_pos.mpr (Nat.succ_pos i)) (Nat.cast_pos.mpr hn))
    have hmul : (n : ℝ) * (t : ℝ) = (i : ℝ) + 1 := by
      change (n : ℝ) * (((i + 1 : ℕ) : ℝ) / (n : ℝ)) = (i : ℝ) + 1
      rw [mul_div_cancel₀ _ hn_ne]
      push_cast; rfl
    have hleft := leftLimAt_flatRightInterpD01_of_lt (a := a) hn ht_pos
      (by rw [hmul]; linarith) (by rw [hmul])
    have hfl : ⌊(n : ℝ) * (t : ℝ)⌋₊ = i + 1 := by
      rw [hmul, ← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]
    calc |a (i + 1) - a i|
        = |jumpAt (flatRightInterpD01 a n) t| := by
          rw [jumpAt_def, hleft, flatRightInterpD01_apply, hfl]
      _ ≤ maxJumpFunctional (flatRightInterpD01 a n) :=
          abs_jumpAt_le_maxJumpFunctional _ t

end JumpFunctional

/-! ### 2. Closed Sets, Subtraction Continuity, and Classical Modulus on `[0, 1]` -/

section TopologyAndModulus

/-- The subspace of continuous functions is closed in `SkorokhodD01`. -/
theorem isClosed_continuous_skorokhodD01 :
    IsClosed {f : SkorokhodD01 | Continuous (f : I → ℝ)} := by
  have heq : {f : SkorokhodD01 | Continuous (f : I → ℝ)} = maxJumpFunctional ⁻¹' {0} := by
    ext f
    exact continuous_iff_maxJumpFunctional_eq_zero f
  rw [heq]
  exact isClosed_singleton.preimage continuous_maxJumpFunctional

/-- The subset of monotone paths is closed in `SkorokhodD01`. -/
theorem isClosed_monotone_skorokhodD01 :
    IsClosed {f : SkorokhodD01 | Monotone (f : I → ℝ)} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro f hf
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Monotone, not_forall, not_le] at hf
  rcases hf with ⟨s, t, hst, hlt⟩
  let η : ℝ := (f s - f t) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hlt)
  refine ⟨η, hη, fun g hgf hg ↦ ?_⟩
  have hgf_dist : skorokhodJ1Dist g f < η := by
    simpa [SkorokhodD01.dist_eq] using Metric.mem_ball.mp hgf
  rcases exists_timeChange01_skorokhodJ1Cost_lt hgf_dist with ⟨lam, hlam⟩
  have hs_err : |g (lam s) - f s| < η :=
    (abs_apply_sub_le_skorokhodJ1Cost g f lam s).trans_lt hlam
  have ht_err : |g (lam t) - f t| < η :=
    (abs_apply_sub_le_skorokhodJ1Cost g f lam t).trans_lt hlam
  have hmono_st : g (lam s) ≤ g (lam t) := hg (lam.monotone hst)
  have hη_eq : η = (f s - f t) / 2 := rfl
  linarith [(abs_lt.mp hs_err).1, (abs_lt.mp ht_err).2, hη_eq]

/-- The subset of nonnegative paths is closed in `SkorokhodD01`. -/
theorem isClosed_nonneg_skorokhodD01 :
    IsClosed {f : SkorokhodD01 | ∀ t : I, 0 ≤ f t} := by
  have heq : {f : SkorokhodD01 | ∀ t : I, 0 ≤ f t} = infFunctional ⁻¹' Set.Ici 0 := by
    ext f
    exact ⟨fun h ↦ le_infFunctional h, fun h t ↦ h.trans (infFunctional_le f t)⟩
  rw [heq]
  exact isClosed_Ici.preimage continuous_infFunctional

/-- The subset `{f | f 0 = 0}` is closed in `SkorokhodD01`. -/
theorem isClosed_eval_zero_eq_zero : IsClosed {f : SkorokhodD01 | f 0 = 0} :=
  isClosed_singleton.preimage continuous_eval_zero

private lemma exists_pos_dist_natCast_of_notMem {x : ℝ} (hx : ∀ m : ℕ, x ≠ (m : ℝ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ |x - (m : ℝ)| := by
  by_cases hx0 : x < 0
  · refine ⟨-x, neg_pos.mpr hx0, fun m ↦ ?_⟩
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have hx_nn : 0 ≤ x := not_lt.mp hx0
    let k := ⌊x⌋₊
    have hk_lt : (k : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx_nn) (hx k).symm
    have hlt_k1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    let η : ℝ := min (x - (k : ℝ)) ((k : ℝ) + 1 - x)
    refine ⟨η, lt_min (sub_pos.mpr hk_lt) (sub_pos.mpr hlt_k1), fun m ↦ ?_⟩
    rcases le_or_gt m k with hmk | hkm
    · have hm_lt : (m : ℝ) < x := (Nat.cast_le.mpr hmk).trans_lt hk_lt
      rw [abs_of_nonneg (sub_nonneg.mpr hm_lt.le)]
      have h1 : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
      linarith [min_le_left (x - (k : ℝ)) ((k : ℝ) + 1 - x)]
    · have hk1_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith [min_le_right (x - (k : ℝ)) ((k : ℝ) + 1 - x)]

/-- The subset of `ℕ`-valued paths is closed in `SkorokhodD01`. -/
theorem isClosed_nat_valued_skorokhodD01 :
    IsClosed {f : SkorokhodD01 | ∀ t : I, ∃ m : ℕ, f t = (m : ℝ)} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro f hf
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists] at hf
  rcases hf with ⟨t, ht⟩
  obtain ⟨η, hη, hη_le⟩ := exists_pos_dist_natCast_of_notMem ht
  refine ⟨η, hη, fun g hgf hg ↦ ?_⟩
  have hgf_dist : skorokhodJ1Dist g f < η := by
    simpa [SkorokhodD01.dist_eq] using Metric.mem_ball.mp hgf
  rcases exists_timeChange01_skorokhodJ1Cost_lt hgf_dist with ⟨lam, hlam⟩
  rcases hg (lam t) with ⟨m, hm⟩
  have herr : |g (lam t) - f t| < η :=
    (abs_apply_sub_le_skorokhodJ1Cost g f lam t).trans_lt hlam
  rw [hm, abs_sub_comm] at herr
  exact not_lt_of_ge (hη_le m) herr

/-- Convergence in $J_1$ to a continuous limit on `[0, 1]` implies uniform convergence. -/
theorem tendsto_uniform_of_tendsto_continuous {ι : Type*} {l : Filter ι}
    {f : ι → SkorokhodD01} {g : SkorokhodD01} (hfg : Tendsto f l (𝓝 g))
    (hg : Continuous (g : I → ℝ)) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ t : I, |f i t - g t| < ε := by
  intro ε hε
  have huc : UniformContinuous (g : I → ℝ) := CompactSpace.uniformContinuous_of_continuous hg
  rcases Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε) with ⟨δ, hδ, hgδ⟩
  let η : ℝ := min δ (ε / 2)
  have hη : 0 < η := lt_min hδ (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp hfg η hη] with i hi t
  have hdist : skorokhodJ1Dist (f i) g < η := by
    simpa [SkorokhodD01.dist_eq] using hi
  rcases exists_timeChange01_skorokhodJ1Cost_lt hdist with ⟨lam, hlam⟩
  let s : I := lam⁻¹ t
  have h1 : |f i t - g s| < ε / 2 := by
    have heq : f i t = f i (lam s) := by simp [s]
    rw [heq]
    exact (abs_apply_sub_le_skorokhodJ1Cost (f i) g lam s).trans_lt
      (hlam.trans_le (min_le_right _ _))
  have hs_dist : dist s t < δ := by
    change |(s : ℝ) - (t : ℝ)| < δ
    have heq : (t : ℝ) = (lam s : ℝ) := by simp [s]
    rw [heq, abs_sub_comm]
    exact (abs_timeChange_sub_le_skorokhodJ1Cost (f i) g lam s).trans_lt
      (hlam.trans_le (min_le_left _ _))
  have h2 : |g s - g t| < ε / 2 := by simpa [Real.dist_eq] using hgδ hs_dist
  linarith [abs_sub_le (f i t) (g s) (g t)]

/-- Subtraction `(q.1, q.2) ↦ q.2 - q.1` on `SkorokhodD01 × SkorokhodD01` is continuous at every
pair `p` whose first component `p.1` is continuous on `[0, 1]`. -/
theorem continuousAt_sub_of_continuous_snd {p : SkorokhodD01 × SkorokhodD01}
    (hf : Continuous (p.1 : I → ℝ)) :
    ContinuousAt (fun q : SkorokhodD01 × SkorokhodD01 ↦ q.2 - q.1) p := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have huc : UniformContinuous (p.1 : I → ℝ) := CompactSpace.uniformContinuous_of_continuous hf
  rcases Metric.uniformContinuous_iff.mp huc (ε / 4) (by positivity) with ⟨δ, hδ, hpδ⟩
  let η : ℝ := min (δ / 2) (ε / 4)
  have hη : 0 < η := lt_min (half_pos hδ) (by positivity)
  refine ⟨η, hη, fun q hqp ↦ ?_⟩
  have hqp' : max (dist q.1 p.1) (dist q.2 p.2) < η := by
    simpa [Prod.dist_eq] using hqp
  have hqp1 : skorokhodJ1Dist q.1 p.1 < η := by
    simpa [SkorokhodD01.dist_eq] using (le_max_left _ _).trans_lt hqp'
  have hqp2 : skorokhodJ1Dist q.2 p.2 < η := by
    simpa [SkorokhodD01.dist_eq] using (le_max_right _ _).trans_lt hqp'
  rcases exists_timeChange01_skorokhodJ1Cost_lt hqp1 with ⟨mu, hmu⟩
  rcases exists_timeChange01_skorokhodJ1Cost_lt hqp2 with ⟨lam, hlam⟩
  have hcost : skorokhodJ1Cost (q.2 - q.1) (p.2 - p.1) lam ≤ 3 * (ε / 4) := by
    refine skorokhodJ1Cost_le (fun t ↦ ?_) (fun t ↦ ?_)
    · exact (abs_timeChange_sub_le_skorokhodJ1Cost q.2 p.2 lam t).trans
        ((hlam.le.trans (min_le_right _ _)).trans (by linarith))
    · let s : I := mu⁻¹ (lam t)
      have hmus : mu s = lam t := mu.apply_inv_apply (lam t)
      have hs_dist : dist s t < δ := by
        change |(s : ℝ) - (t : ℝ)| < δ
        have h1 : |(s : ℝ) - (mu s : ℝ)| < η := by
          rw [abs_sub_comm]
          exact (abs_timeChange_sub_le_skorokhodJ1Cost q.1 p.1 mu s).trans_lt hmu
        have h2 : |(lam t : ℝ) - (t : ℝ)| < η :=
          (abs_timeChange_sub_le_skorokhodJ1Cost q.2 p.2 lam t).trans_lt hlam
        have hle : |(s : ℝ) - (t : ℝ)| ≤ |(s : ℝ) - (mu s : ℝ)| + |(lam t : ℝ) - (t : ℝ)| := by
          simpa [hmus] using abs_sub_le (s : ℝ) (mu s : ℝ) (t : ℝ)
        linarith [min_le_left (δ / 2) (ε / 4)]
      have hp1_diff : |p.1 s - p.1 t| < ε / 4 := by
        simpa [Real.dist_eq] using hpδ hs_dist
      have hq1_diff : |q.1 (lam t) - p.1 s| < ε / 4 := by
        rw [← hmus]
        exact (abs_apply_sub_le_skorokhodJ1Cost q.1 p.1 mu s).trans_lt
          (hmu.trans_le (min_le_right _ _))
      have hq2_diff : |q.2 (lam t) - p.2 t| < ε / 4 :=
        (abs_apply_sub_le_skorokhodJ1Cost q.2 p.2 lam t).trans_lt
          (hlam.trans_le (min_le_right _ _))
      have hsub_eq : |(q.2 - q.1) (lam t) - (p.2 - p.1) t| ≤
          |q.2 (lam t) - p.2 t| + |q.1 (lam t) - p.1 s| + |p.1 s - p.1 t| := by
        simp only [SkorokhodD01.sub_apply]
        have h0 : (q.2 (lam t) - q.1 (lam t)) - (p.2 t - p.1 t) =
            (q.2 (lam t) - p.2 t) - ((q.1 (lam t) - p.1 s) + (p.1 s - p.1 t)) := by ring
        rw [h0]
        linarith [abs_sub (q.2 (lam t) - p.2 t) ((q.1 (lam t) - p.1 s) + (p.1 s - p.1 t)),
          abs_add_le (q.1 (lam t) - p.1 s) (p.1 s - p.1 t)]
      linarith
  exact (skorokhodJ1Dist_le_cost (q.2 - q.1) (p.2 - p.1) lam).trans_lt
    (hcost.trans_lt (by linarith))

/-- Classical modulus of continuity on `[0, 1]` for `f : SkorokhodD01`. -/
@[nolint defsWithUnderscore]
def contModulus01 (f : SkorokhodD01) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s t : I, |(t : ℝ) - (s : ℝ)| ≤ δ ∧ r = |f t - f s|}

theorem contModulus01_def (f : SkorokhodD01) (δ : ℝ) :
    contModulus01 f δ = sSup {r : ℝ | ∃ s t : I, |(t : ℝ) - (s : ℝ)| ≤ δ ∧ r = |f t - f s|} := by
  rw [contModulus01]

private lemma bddAbove_contModulus01_set (f : SkorokhodD01) (δ : ℝ) :
    BddAbove {r : ℝ | ∃ s t : I, |(t : ℝ) - (s : ℝ)| ≤ δ ∧ r = |f t - f s|} := by
  refine ⟨2 * supAbsFunctional f, ?_⟩
  rintro _ ⟨s, t, _, rfl⟩
  linarith [abs_sub (f t) (f s), abs_apply_le_supAbsFunctional f t,
    abs_apply_le_supAbsFunctional f s]

/-- `contModulus01 f δ` is nonnegative. -/
theorem contModulus01_nonneg (f : SkorokhodD01) (δ : ℝ) : 0 ≤ contModulus01 f δ := by
  rw [contModulus01_def]
  exact Real.sSup_nonneg (by rintro _ ⟨s, t, _, rfl⟩; exact abs_nonneg _)

/-- Pairwise increments `|f t - f s|` with `|t - s| ≤ δ` are bounded by `contModulus01 f δ`. -/
theorem abs_sub_le_contModulus01 (f : SkorokhodD01) {δ : ℝ} {s t : I}
    (hδ : |(t : ℝ) - (s : ℝ)| ≤ δ) : |f t - f s| ≤ contModulus01 f δ := by
  rw [contModulus01_def]
  exact le_csSup (bddAbove_contModulus01_set f δ) ⟨s, t, hδ, rfl⟩

/-- Upper bound for `contModulus01 f δ` from a uniform increment bound. -/
theorem contModulus01_le {f : SkorokhodD01} {δ c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s t : I, |(t : ℝ) - (s : ℝ)| ≤ δ → |f t - f s| ≤ c) :
    contModulus01 f δ ≤ c := by
  rw [contModulus01_def]
  exact Real.sSup_le (by rintro _ ⟨s, t, hδ, rfl⟩; exact h s t hδ) hc

/-- Monotonicity of `contModulus01` in the lag `δ`. -/
theorem contModulus01_mono (f : SkorokhodD01) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    contModulus01 f δ₁ ≤ contModulus01 f δ₂ :=
  contModulus01_le (contModulus01_nonneg f δ₂) fun _ _ hle ↦
    abs_sub_le_contModulus01 f (hle.trans hδ)

@[simp]
theorem contModulus01_const (c δ : ℝ) : contModulus01 (SkorokhodD01.const c) δ = 0 :=
  le_antisymm (contModulus01_le le_rfl fun _ _ _ ↦ by simp) (contModulus01_nonneg _ δ)

@[simp]
theorem contModulus01_zero (δ : ℝ) : contModulus01 0 δ = 0 := contModulus01_const 0 δ

@[simp]
theorem contModulus01_neg (f : SkorokhodD01) (δ : ℝ) :
    contModulus01 (-f) δ = contModulus01 f δ := by
  refine le_antisymm ?_ ?_
  · refine contModulus01_le (contModulus01_nonneg f δ) fun s t hδ ↦ ?_
    rw [SkorokhodD01.neg_apply, SkorokhodD01.neg_apply,
      show -f t - -f s = -(f t - f s) by ring, abs_neg]
    exact abs_sub_le_contModulus01 f hδ
  · refine contModulus01_le (contModulus01_nonneg (-f) δ) fun s t hδ ↦ ?_
    have h := abs_sub_le_contModulus01 (-f) hδ
    rw [SkorokhodD01.neg_apply, SkorokhodD01.neg_apply,
      show -f t - -f s = -(f t - f s) by ring, abs_neg] at h
    exact h

private lemma exists_subdiv_interval {a b : I} {δ : ℝ} (hδ0 : 0 < δ)
    (hgap : δ < (b : ℝ) - (a : ℝ)) :
    ∃ (k : ℕ) (s : Fin (k + 2) → I),
      s 0 = a ∧ s (Fin.last (k + 1)) = b ∧
      (∀ j : Fin (k + 1), δ < (s j.succ : ℝ) - (s j.castSucc : ℝ)) ∧
      (∀ j : Fin (k + 1), (s j.succ : ℝ) - (s j.castSucc : ℝ) ≤ 2 * δ) := by
  let L : ℝ := (b : ℝ) - (a : ℝ)
  have hL : δ < L := hgap
  have hL_pos : 0 < L := hδ0.trans hL
  let m : ℕ := Nat.ceil (L / (2 * δ))
  have hx_pos : 0 < L / (2 * δ) := div_pos hL_pos (by linarith)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr hx_pos
  let k : ℕ := m - 1
  have hk_add : k + 1 = m := Nat.sub_add_cancel hm_pos
  have hmem : ∀ i ≤ m, (a : ℝ) + (i : ℝ) / (m : ℝ) * L ∈ I := fun i hi ↦ by
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have h01 : 0 ≤ (i : ℝ) / (m : ℝ) ∧ (i : ℝ) / (m : ℝ) ≤ 1 :=
      ⟨by positivity, (div_le_one hm_r).mpr (Nat.cast_le.mpr hi)⟩
    refine ⟨by nlinarith [a.2.1], ?_⟩
    have h1 : (a : ℝ) + (i : ℝ) / (m : ℝ) * L ≤ (a : ℝ) + 1 * L := by nlinarith
    linarith [b.2.2]
  let s : Fin (k + 2) → I := fun i ↦
    ⟨(a : ℝ) + (i.1 : ℝ) / (m : ℝ) * L, hmem i.1 (by omega)⟩
  have hgap_eq : ∀ j : Fin (k + 1), (s j.succ : ℝ) - (s j.castSucc : ℝ) = L / (m : ℝ) := by
    intro j
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
    change ((a : ℝ) + ((j.1 + 1 : ℕ) : ℝ) / (m : ℝ) * L) -
        ((a : ℝ) + (j.1 : ℝ) / (m : ℝ) * L) = L / (m : ℝ)
    push_cast
    field_simp [hm_ne]
    ring
  have hle_2δ : L / (m : ℝ) ≤ 2 * δ := by
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hceil : L / (2 * δ) ≤ (m : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hm_r]
    linarith [(div_le_iff₀ (show 0 < 2 * δ by linarith)).mp hceil]
  have hδ_lt : δ < L / (m : ℝ) := by
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    rw [lt_div_iff₀ hm_r]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm2
    · have hm_eq : m = 1 := hm1.symm
      rw [hm_eq]; simpa using hL
    · have hx_gt1 : 1 < L / (2 * δ) := by
        by_contra! hx_le
        have hcm : m ≤ 1 := Nat.ceil_le.mpr (by simpa using hx_le)
        omega
      have hceil_lt : (m : ℝ) < L / (2 * δ) + 1 := Nat.ceil_lt_add_one hx_pos.le
      have hhalf : L / (2 * δ) + L / (2 * δ) = L / δ := by ring
      have h1 : (m : ℝ) < L / δ := by linarith
      rw [mul_comm]
      exact (lt_div_iff₀ hδ0).mp h1
  refine ⟨k, s, Subtype.ext (by simp [s]), Subtype.ext ?_, ?_, ?_⟩
  · have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
    change (a : ℝ) + ((k + 1 : ℕ) : ℝ) / (m : ℝ) * L = (b : ℝ)
    rw [hk_add, div_self hm_ne, one_mul]
    simp [L]
  · intro j; rw [hgap_eq j]; exact hδ_lt
  · intro j; rw [hgap_eq j]; exact hle_2δ

private lemma append_subdiv_partition {k₀ k₁ : ℕ} {s₀ : Fin (k₀ + 2) → I}
    {s₁ : Fin (k₁ + 2) → I} (hmid : s₀ (Fin.last (k₀ + 1)) = s₁ 0) :
    ∃ (s : Fin (k₀ + k₁ + 3) → I),
      s 0 = s₀ 0 ∧ s (Fin.last (k₀ + k₁ + 2)) = s₁ (Fin.last (k₁ + 1)) ∧
      ∀ j : Fin (k₀ + k₁ + 2),
        (∃ j₀ : Fin (k₀ + 1), s j.castSucc = s₀ j₀.castSucc ∧ s j.succ = s₀ j₀.succ) ∨
        (∃ j₁ : Fin (k₁ + 1), s j.castSucc = s₁ j₁.castSucc ∧ s j.succ = s₁ j₁.succ) := by
  let s : Fin (k₀ + k₁ + 3) → I := fun i ↦
    if h : i.1 ≤ k₀ then s₀ ⟨i.1, by omega⟩ else s₁ ⟨i.1 - (k₀ + 1), by omega⟩
  refine ⟨s, ?_, ?_, fun j ↦ ?_⟩
  · simp [s]
  · have hno : ¬ (k₀ + k₁ + 2 ≤ k₀) := by omega
    simp only [s, Fin.val_last, hno, ↓reduceDIte]
    congr 1; apply Fin.ext; simp only [Fin.val_last]; omega
  · rcases lt_trichotomy j.1 k₀ with hlt | heq | hgt
    · have h1 : j.castSucc.1 ≤ k₀ := by simp; omega
      have h2 : j.succ.1 ≤ k₀ := by simp; omega
      refine Or.inl ⟨⟨j.1, by omega⟩, ?_, ?_⟩
      · dsimp only [s]; split_ifs with h
        · rfl
        · exact absurd h1 h
      · dsimp only [s]; split_ifs with h
        · rfl
        · exact absurd h2 h
    · have h1 : j.castSucc.1 ≤ k₀ := by simp; omega
      have h2 : ¬ (j.succ.1 ≤ k₀) := by simp; omega
      refine Or.inl ⟨Fin.last k₀, ?_, ?_⟩
      · dsimp only [s]; split_ifs with h
        · congr 1; exact Fin.ext (by simp [heq])
        · exact absurd h1 h
      · dsimp only [s]; split_ifs with h
        · exact absurd h h2
        · have heq_sub : j.succ.1 - (k₀ + 1) = 0 := by simp [heq]
          rw [show (⟨j.succ.1 - (k₀ + 1), by omega⟩ : Fin (k₁ + 2)) = 0 from Fin.ext heq_sub,
            ← hmid]
          exact congrArg s₀ (Fin.ext (by simp))
    · have h1 : ¬ (j.castSucc.1 ≤ k₀) := by simp; omega
      have h2 : ¬ (j.succ.1 ≤ k₀) := by simp; omega
      refine Or.inr ⟨⟨j.1 - (k₀ + 1), by omega⟩, ?_, ?_⟩
      · dsimp only [s]; split_ifs with h
        · exact absurd h h1
        · rfl
      · dsimp only [s]; split_ifs with h
        · exact absurd h h2
        · congr 1; exact Fin.ext (by simp; omega)

private lemma exists_refined_partition {f : SkorokhodD01} {δ c : ℝ} (hδ0 : 0 < δ) :
    ∀ (k : ℕ) (t : Fin (k + 2) → I),
      (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) →
      (∀ (j : Fin (k + 1)) (u v : I),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → |f u - f v| ≤ c) →
      ∃ (k' : ℕ) (s : Fin (k' + 2) → I),
        s 0 = t 0 ∧ s (Fin.last (k' + 1)) = t (Fin.last (k + 1)) ∧
        (∀ r : Fin (k' + 1), δ < (s r.succ : ℝ) - (s r.castSucc : ℝ)) ∧
        (∀ r : Fin (k' + 1), (s r.succ : ℝ) - (s r.castSucc : ℝ) ≤ 2 * δ) ∧
        (∀ (r : Fin (k' + 1)) (u v : I),
          s r.castSucc ≤ u → u < s r.succ → s r.castSucc ≤ v → v < s r.succ → |f u - f v| ≤ c) := by
  intro k
  induction k with
  | zero =>
    intro t hgap hosc
    obtain ⟨k₀, s₀, hs0, hs1, hsgap, hs2⟩ := exists_subdiv_interval hδ0 (hgap 0)
    have hs_mono : Monotone s₀ := (Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
      rw [← Subtype.coe_lt_coe]; linarith [hsgap j]).monotone
    refine ⟨k₀, s₀, hs0, hs1, hsgap, hs2, fun r u v hu1 hu2 hv1 hv2 ↦ ?_⟩
    have ht0_le : t 0 ≤ s₀ r.castSucc := hs0 ▸ hs_mono (Fin.zero_le _)
    have hs_le_t1 : s₀ r.succ ≤ t 1 := hs1 ▸ hs_mono (Fin.le_last _)
    exact hosc 0 u v (ht0_le.trans hu1) (hu2.trans_le hs_le_t1)
      (ht0_le.trans hv1) (hv2.trans_le hs_le_t1)
  | succ k ih =>
    intro t hgap hosc
    obtain ⟨k₀, s₀, hs0_0, hs0_1, hsgap0, hs2_0⟩ := exists_subdiv_interval hδ0 (hgap 0)
    have hs0_mono : Monotone s₀ := (Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
      rw [← Subtype.coe_lt_coe]; linarith [hsgap0 j]).monotone
    let tTail : Fin (k + 2) → I := Fin.tail t
    obtain ⟨k₁, s₁, hs1_0, hs1_1, hsgap1, hs2_1, hosc1⟩ := ih tTail
      (fun j ↦ hgap j.succ)
      (fun j u v hu1 hu2 hv1 hv2 ↦ hosc j.succ u v hu1 hu2 hv1 hv2)
    have hmid : s₀ (Fin.last (k₀ + 1)) = s₁ 0 := by
      rw [hs0_1, hs1_0]
      rfl
    obtain ⟨s, hs_0, hs_1, hcover⟩ := append_subdiv_partition hmid
    refine ⟨k₀ + k₁ + 1, s, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs_0, hs0_0]; rfl
    · rw [hs_1, hs1_1]; rfl
    · intro r
      rcases hcover r with ⟨j₀, hj1, hj2⟩ | ⟨j₁, hj1, hj2⟩
      · rw [hj1, hj2]; exact hsgap0 j₀
      · rw [hj1, hj2]; exact hsgap1 j₁
    · intro r
      rcases hcover r with ⟨j₀, hj1, hj2⟩ | ⟨j₁, hj1, hj2⟩
      · rw [hj1, hj2]; exact hs2_0 j₀
      · rw [hj1, hj2]; exact hs2_1 j₁
    · intro r u v hu1 hu2 hv1 hv2
      rcases hcover r with ⟨j₀, hj1, hj2⟩ | ⟨j₁, hj1, hj2⟩
      · rw [hj1] at hu1 hv1; rw [hj2] at hu2 hv2
        have ht0_le : t 0 ≤ s₀ j₀.castSucc := hs0_0 ▸ hs0_mono (Fin.zero_le _)
        have hs_le_t1 : s₀ j₀.succ ≤ t 1 := hs0_1 ▸ hs0_mono (Fin.le_last _)
        exact hosc 0 u v (ht0_le.trans hu1) (hu2.trans_le hs_le_t1)
          (ht0_le.trans hv1) (hv2.trans_le hs_le_t1)
      · rw [hj1] at hu1 hv1; rw [hj2] at hu2 hv2
        exact hosc1 j₁ u v hu1 hu2 hv1 hv2

/-- Step-modulus addition inequality: for `0 < δ < 1`,
`w'(f + g, δ) ≤ w'(f, δ) + contModulus01 g (2 * δ)`. -/
theorem skorokhodStepModulus_add_le (f g : SkorokhodD01) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    skorokhodStepModulus (f + g) δ ≤ skorokhodStepModulus f δ + contModulus01 g (2 * δ) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases exists_partition_of_skorokhodStepModulus_lt hδ1
      (lt_add_of_pos_right (skorokhodStepModulus f δ) hε) with
    ⟨k, t, ht0, ht1, hgap, hosc⟩
  obtain ⟨k', s, hs0, hs1, hsgap, hs2, hsosc⟩ := exists_refined_partition hδ0 k t hgap
    (fun j u v hu1 hu2 hv1 hv2 ↦ (hosc j u v hu1 hu2 hv1 hv2).le)
  have hle := skorokhodStepModulus_le_of_partition (f := f + g) (δ := δ)
    (c := skorokhodStepModulus f δ + ε + contModulus01 g (2 * δ))
    (by linarith [skorokhodStepModulus_nonneg f δ, contModulus01_nonneg g (2 * δ)])
    (hs0.trans ht0) (hs1.trans ht1) hsgap fun j u v hu1 hu2 hv1 hv2 ↦ ?_
  · exact hle.trans_eq (by ring)
  · have hdist : |(v : ℝ) - (u : ℝ)| ≤ 2 * δ := by
      have h1 : (s j.castSucc : ℝ) ≤ (u : ℝ) := hu1
      have h2 : (u : ℝ) ≤ (s j.succ : ℝ) := hu2.le
      have h3 : (s j.castSucc : ℝ) ≤ (v : ℝ) := hv1
      have h4 : (v : ℝ) ≤ (s j.succ : ℝ) := hv2.le
      exact abs_le.mpr ⟨by linarith [hs2 j], by linarith [hs2 j]⟩
    have hf_le : |f u - f v| ≤ skorokhodStepModulus f δ + ε := hsosc j u v hu1 hu2 hv1 hv2
    have hg_le : |g u - g v| ≤ contModulus01 g (2 * δ) := by
      rw [abs_sub_comm]
      exact abs_sub_le_contModulus01 g hdist
    rw [SkorokhodD01.add_apply, SkorokhodD01.add_apply]
    calc |(f u + g u) - (f v + g v)|
        = |(f u - f v) + (g u - g v)| := by ring_nf
      _ ≤ |f u - f v| + |g u - g v| := abs_add_le _ _
      _ ≤ (skorokhodStepModulus f δ + ε) + contModulus01 g (2 * δ) := add_le_add hf_le hg_le

/-- Comparison between Billingsley's step modulus and the classical modulus of continuity on
`[0, 1]`. -/
theorem skorokhodStepModulus_le_contModulus01 (f : SkorokhodD01) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    skorokhodStepModulus f δ ≤ contModulus01 f (2 * δ) := by
  simpa using skorokhodStepModulus_add_le 0 f hδ0 hδ1

end TopologyAndModulus

/-! ### 3. Scheme Jump Bounds and Vanishing of Multiple Jumps (Lemma 5.6) -/

section SchemeJumpBounds

/-- Poisson tail bound: `(poissonMeasure ⟨x, hx⟩).real {m : ℕ | 2 ≤ m} ≤ x ^ 2` for `0 ≤ x`. -/
theorem poissonMeasure_real_two_le {x : ℝ} (hx : 0 ≤ x) :
    (poissonMeasure ⟨x, hx⟩).real {m : ℕ | 2 ≤ m} ≤ x ^ 2 := by
  let r : ℝ≥0 := ⟨x, hx⟩
  have hcompl : ({0, 1} : Set ℕ)ᶜ = {m : ℕ | 2 ≤ m} := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    omega
  have hpair : ({0, 1} : Set ℕ) = {0} ∪ {1} := Set.insert_eq 0 {1}
  have hdisj : Disjoint ({0} : Set ℕ) {1} := by simp
  have hr : (r : ℝ) = x := rfl
  have hreal_eq : (poissonMeasure r).real {m : ℕ | 2 ≤ m} =
      1 - Real.exp (-x) - x * Real.exp (-x) := by
    rw [← hcompl, measureReal_compl (measurableSet_singleton 0 |>.union (measurableSet_singleton 1)
        |> fun _ ↦ (Set.toFinite _).measurableSet),
      probReal_univ, hpair,
      measureReal_union hdisj (measurableSet_singleton 1),
      poissonMeasure_real_singleton r 0, poissonMeasure_real_singleton r 1, hr]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      pow_one, Nat.factorial_one]
    ring
  rw [hreal_eq]
  let φ : ℝ → ℝ := fun y ↦ y ^ 2 - 1 + (1 + y) * Real.exp (-y)
  have hderiv : ∀ y : ℝ, HasDerivAt φ (y * (2 - Real.exp (-y))) y := fun y ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 y := by
      simpa using (hasDerivAt_id y).const_add 1
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_neg y).exp
    refine (h1.add (h2.mul h3)).congr_deriv ?_
    ring
  have hmono : MonotoneOn φ (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hderiv y).deriv]
    have hexp_le : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le)
    exact mul_nonneg hy.le (by linarith)
  have h0_le := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
  dsimp only [φ] at h0_le
  norm_num at h0_le
  linarith

/-- Classical modulus of continuity on `[0, T]` at lag `δ`. -/
@[nolint defsWithUnderscore]
def contModulusOnIcc (f : ℝ → ℝ) (T δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s ∈ Icc (0 : ℝ) T, ∃ t ∈ Icc (0 : ℝ) T, |t - s| ≤ δ ∧ r = |f t - f s|}

theorem contModulusOnIcc_def (f : ℝ → ℝ) (T δ : ℝ) :
    contModulusOnIcc f T δ =
      sSup {r : ℝ | ∃ s ∈ Icc (0 : ℝ) T, ∃ t ∈ Icc (0 : ℝ) T, |t - s| ≤ δ ∧ r = |f t - f s|} := by
  rw [contModulusOnIcc]

/-- `contModulusOnIcc f T δ` is nonnegative. -/
theorem contModulusOnIcc_nonneg (f : ℝ → ℝ) (T δ : ℝ) : 0 ≤ contModulusOnIcc f T δ := by
  rw [contModulusOnIcc_def]
  exact Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; exact abs_nonneg _)

/-- Increments on `[0, T]` with `|t - s| ≤ δ` are bounded by `contModulusOnIcc f T δ` when `f` is
continuous on `[0, T]`. -/
theorem abs_sub_le_contModulusOnIcc {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T))
    {δ s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hδ : |t - s| ≤ δ) :
    |f t - f s| ≤ contModulusOnIcc f T δ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hbdd : BddAbove {r : ℝ | ∃ s ∈ Icc (0 : ℝ) T, ∃ t ∈ Icc (0 : ℝ) T,
      |t - s| ≤ δ ∧ r = |f t - f s|} := by
    refine ⟨2 * B, ?_⟩
    rintro _ ⟨s', hs', t', ht', _, rfl⟩
    have h1 := hB s' hs'
    have h2 := hB t' ht'
    rw [Real.norm_eq_abs] at h1 h2
    linarith [abs_sub (f t') (f s')]
  rw [contModulusOnIcc_def]
  exact le_csSup hbdd ⟨s, hs, t, ht, hδ, rfl⟩

/-- Upper bound for `contModulusOnIcc f T δ` from a uniform increment bound. -/
theorem contModulusOnIcc_le {f : ℝ → ℝ} {T δ c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, |t - s| ≤ δ → |f t - f s| ≤ c) :
    contModulusOnIcc f T δ ≤ c := by
  rw [contModulusOnIcc_def]
  exact Real.sSup_le (by rintro _ ⟨s, hs, t, ht, hδ, rfl⟩; exact h s hs t ht hδ) hc

/-- Continuity at `0+` of `contModulusOnIcc f T` for continuous `f` on `[0, T]`. -/
theorem tendsto_contModulusOnIcc_nhdsGT_zero {f : ℝ → ℝ} {T : ℝ} (_hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) :
    Tendsto (contModulusOnIcc f T) (𝓝[>] 0) (𝓝 0) := by
  have huc : UniformContinuousOn f (Icc 0 T) := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with ⟨η, hη, hfη⟩
  refine ⟨η, hη, fun δ hδ_pos hδ_dist ↦ ?_⟩
  have hδ0 : 0 < δ := hδ_pos
  have hδ_lt : δ < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hδ_dist
    exact hδ_dist
  have hnn : 0 ≤ contModulusOnIcc f T δ := contModulusOnIcc_nonneg f T δ
  have hle : contModulusOnIcc f T δ ≤ ε / 2 := by
    refine contModulusOnIcc_le (half_pos hε).le fun s hs t ht hts ↦ ?_
    rw [abs_sub_comm]
    exact (hfη s hs t ht (by rw [Real.dist_eq, abs_sub_comm]; exact hts.trans_lt hδ_lt)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

namespace HawkesIviScheme

section JumpBounds

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ} (S : HawkesIviScheme P T g₀ K n)

/-- Maximum jump of `S.schemeCountD01 ω` equals `max_{0 ≤ i < n} N̂_{i,i+1}^n(ω)`. -/
theorem maxJumpFunctional_schemeCountD01 (ω : Ω) :
    maxJumpFunctional (S.schemeCountD01 ω) =
      (Finset.range n).sup' ⟨0, Finset.mem_range.mpr S.hn⟩ (fun i ↦ (S.Nhat i ω : ℝ)) := by
  rw [schemeCountD01_def, maxJumpFunctional_flatRightInterpD01 _ S.hn]
  refine Finset.sup'_congr ⟨0, Finset.mem_range.mpr S.hn⟩ rfl fun i _ ↦ ?_
  rw [Finset.sum_range_succ, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Maximum jump of `S.schemeLambdaD01 ω` equals `max_{0 ≤ i < n} Λ̂_{i,i+1}^n(ω)`. -/
theorem maxJumpFunctional_schemeLambdaD01 (ω : Ω) :
    maxJumpFunctional (S.schemeLambdaD01 ω) =
      (Finset.range n).sup' ⟨0, Finset.mem_range.mpr S.hn⟩ (fun i ↦ S.lamHat i ω) := by
  rw [schemeLambdaD01_def, maxJumpFunctional_flatRightInterpD01 _ S.hn]
  refine Finset.sup'_congr ⟨0, Finset.mem_range.mpr S.hn⟩ rfl fun i hi ↦ ?_
  rw [Finset.sum_range_succ, add_sub_cancel_left,
    abs_of_nonneg (S.lamHat_nonneg (Finset.mem_range.mp hi) ω)]

/-- `1 < maxJumpFunctional (S.schemeCountD01 ω)` iff at least one step has `2 ≤ N̂_{i,i+1}^n(ω)`. -/
theorem one_lt_maxJumpFunctional_schemeCountD01_iff (ω : Ω) :
    1 < maxJumpFunctional (S.schemeCountD01 ω) ↔ ∃ i < n, 2 ≤ S.Nhat i ω := by
  rw [S.maxJumpFunctional_schemeCountD01 ω]
  constructor
  · intro h
    by_contra! hall
    have hle : (Finset.range n).sup' ⟨0, Finset.mem_range.mpr S.hn⟩
        (fun i ↦ (S.Nhat i ω : ℝ)) ≤ 1 := by
      refine Finset.sup'_le _ _ fun i hi ↦ ?_
      have hi_le : S.Nhat i ω ≤ 1 := Nat.le_of_lt_succ (hall i (Finset.mem_range.mp hi))
      exact_mod_cast hi_le
    linarith
  · rintro ⟨i, hi, h2⟩
    calc (1 : ℝ) < (S.Nhat i ω : ℝ) := by exact_mod_cast (by omega : 1 < S.Nhat i ω)
      _ ≤ (Finset.range n).sup' ⟨0, Finset.mem_range.mpr S.hn⟩ (fun j ↦ (S.Nhat j ω : ℝ)) :=
        Finset.le_sup' (fun j ↦ (S.Nhat j ω : ℝ)) (Finset.mem_range.mpr hi)

private lemma memLp_maxJumpFunctional_schemeLambdaD01 :
    MemLp (fun ω ↦ maxJumpFunctional (S.schemeLambdaD01 ω)) 2 P := by
  have hm : AEStronglyMeasurable (fun ω ↦ maxJumpFunctional (S.schemeLambdaD01 ω)) P :=
    (continuous_maxJumpFunctional.measurable.comp S.measurable_schemeLambdaD01).aestronglyMeasurable
  refine (S.memLp_schemeLambda le_rfl).mono' hm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (maxJumpFunctional_nonneg _), S.maxJumpFunctional_schemeLambdaD01 ω]
  have hT_eq : S.schemeLambda T ω = ∑ i ∈ Finset.range n, S.lamHat i ω := by
    have h1 := S.schemeLambda_gridPt n ω
    rwa [gridPt_self T (Nat.one_le_iff_ne_zero.mp S.hn)] at h1
  rw [hT_eq]
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  exact Finset.single_le_sum (fun j hj ↦ S.lamHat_nonneg (Finset.mem_range.mp hj) ω) hi

/-- Main scheme jump probability bound (`main.tex` L1135):
`ℙ(sup ΔN^n > 1) ≤ ((k₀^n)^2 / (1 - k₀^n)^3) 𝔼[Λ_T^n] + 𝔼[Λ_T^n max_{0 ≤ j < n} Λ̂_{j,j+1}^n]`. -/
theorem measureReal_maxJumpFunctional_schemeCountD01_gt_one_le :
    P.real {ω | 1 < maxJumpFunctional (S.schemeCountD01 ω)} ≤
      (kernelWeight K T n 0 ^ 2 / (1 - kernelWeight K T n 0) ^ 3) * (∫ ω, S.schemeLambda T ω ∂P) +
        ∫ ω, S.schemeLambda T ω * maxJumpFunctional (S.schemeLambdaD01 ω) ∂P := by
  let k0 := kernelWeight K T n 0
  have hk0_nn : 0 ≤ k0 := kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn S.hn
  have h1k_pos : 0 < 1 - k0 := sub_pos.mpr S.hk0
  have hsub : {ω | 1 < maxJumpFunctional (S.schemeCountD01 ω)} ⊆
      ⋃ i ∈ Finset.range n, {ω | 2 ≤ S.Nhat i ω} := by
    intro ω hω
    obtain ⟨i, hi, h2⟩ := (S.one_lt_maxJumpFunctional_schemeCountD01_iff ω).mp hω
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, h2⟩
  have h_union : P.real {ω | 1 < maxJumpFunctional (S.schemeCountD01 ω)} ≤
      ∑ i ∈ Finset.range n, P.real {ω | 2 ≤ S.Nhat i ω} :=
    (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
  have hstep : ∀ i ∈ Finset.range n,
      P.real {ω | 2 ≤ S.Nhat i ω} ≤
        (k0 ^ 2 / (1 - k0) ^ 3) * (∫ ω, S.lamHat i ω ∂P) +
          ∫ ω, S.lamHat i ω * maxJumpFunctional (S.schemeLambdaD01 ω) ∂P := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hG_i : S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance ≤ m :=
      sup_le (S.rawFiltration.le _) (S.measurable_ξ i).comap_le
    let A2 : Set ℕ := {m : ℕ | 2 ≤ m}
    have hA2_meas : MeasurableSet A2 := MeasurableSet.of_discrete
    have hP_eq_int : P.real {ω | 2 ≤ S.Nhat i ω} =
        ∫ ω, A2.indicator (fun _ ↦ (1 : ℝ)) (S.Nhat i ω) ∂P := by
      have hind_eq : (fun ω ↦ A2.indicator (fun _ ↦ (1 : ℝ)) (S.Nhat i ω)) =
          {ω | 2 ≤ S.Nhat i ω}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        simp only [Set.indicator, Set.mem_ofPred_eq, A2]
      have hm_set : MeasurableSet {ω | 2 ≤ S.Nhat i ω} := S.measurable_Nhat i hA2_meas
      rw [hind_eq, integral_indicator hm_set, setIntegral_const, smul_eq_mul, mul_one]
    have hpois_int : Integrable (fun ω ↦ (poissonMeasure (S.ξ i ω).toNNReal).real A2) P := by
      have hm_p : Measurable (fun ω ↦ (poissonMeasure (S.ξ i ω).toNNReal).real A2) :=
        ((Measure.measurable_coe hA2_meas).comp
          (TauCeti.Probability.measurable_poissonMeasure.comp
            (measurable_real_toNNReal.comp (S.measurable_ξ i)))).ennreal_toReal
      refine Integrable.of_bound hm_p.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hP_le_xi2 : P.real {ω | 2 ≤ S.Nhat i ω} ≤ ∫ ω, S.ξ i ω ^ 2 ∂P := by
      have hlaw : P[fun ω ↦ A2.indicator (fun _ ↦ (1 : ℝ)) (S.Nhat i ω) |
            S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] =ᵐ[P]
          fun ω ↦ (poissonMeasure (S.ξ i ω).toNNReal).real A2 :=
        S.condLaw_Nhat i hi_lt A2 hA2_meas
      rw [hP_eq_int, ← integral_condExp hG_i, integral_congr_ae hlaw]
      refine integral_mono hpois_int (S.memLp_xi hi_lt).integrable_sq fun ω ↦ ?_
      have htail := poissonMeasure_real_two_le (NNReal.coe_nonneg (S.ξ i ω).toNNReal)
      have heq_r : (⟨((S.ξ i ω).toNNReal : ℝ), NNReal.coe_nonneg _⟩ : ℝ≥0) =
          (S.ξ i ω).toNNReal := Subtype.eta _ _
      rw [heq_r] at htail
      refine htail.trans ?_
      rw [coe_toNNReal']
      by_cases h0 : 0 ≤ S.ξ i ω
      · rw [max_eq_left h0]
      · rw [max_eq_right (not_le.mp h0).le]; norm_num; exact sq_nonneg _
    let κξ : Ω → Measure ℝ := fun ω ↦ igSchemeKernel (S.alpha i ω) k0
    have hκξ_meas : @Measurable Ω (Measure ℝ) (S.rawFiltration (gridPt T n i)) _ κξ :=
      (measurable_igSchemeKernel_left k0).comp (S.stronglyMeasurable_alpha_raw i).measurable
    have _ (ω : Ω) : IsProbabilityMeasure (κξ ω) := isProbabilityMeasure_igSchemeKernel S.hk0
    have hcond_xi2 := condExp_comp_ae_eq_of_condLaw (S.rawFiltration.le (gridPt T n i))
      (S.measurable_ξ i) hκξ_meas (S.condLaw_xi i hi_lt)
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)
      (fun ω ↦ (memLp_id_igSchemeKernel _ _ 2).integrable_sq) (S.memLp_xi hi_lt).integrable_sq
    have hα_L1 : Integrable (S.alpha i) P := (S.memLp_alpha hi_lt).integrable one_le_two
    have hα_sq : Integrable (fun ω ↦ (S.alpha i ω / (1 - k0)) ^ 2) P := by
      have heq : (fun ω ↦ (S.alpha i ω / (1 - k0)) ^ 2) =
          fun ω ↦ (1 - k0)⁻¹ ^ 2 * S.alpha i ω ^ 2 := by ext ω; ring
      rw [heq]
      exact (S.memLp_alpha hi_lt).integrable_sq.const_mul _
    have hExi2_eq : ∫ ω, S.ξ i ω ^ 2 ∂P =
        (k0 ^ 2 / (1 - k0) ^ 3) * (∫ ω, S.alpha i ω ∂P) +
          ∫ ω, (S.alpha i ω / (1 - k0)) ^ 2 ∂P := by
      rw [← integral_condExp (S.rawFiltration.le (gridPt T n i)), integral_congr_ae hcond_xi2]
      have h_ig : (fun ω ↦ ∫ x : ℝ, x ^ 2 ∂κξ ω) =
          fun ω ↦ k0 ^ 2 / (1 - k0) ^ 3 * S.alpha i ω + (S.alpha i ω / (1 - k0)) ^ 2 := by
        ext ω
        exact integral_sq_igSchemeKernel (S.alpha_nonneg hi_lt ω) hk0_nn S.hk0
      rw [h_ig, integral_add (hα_L1.const_mul _) hα_sq, integral_const_mul]
    have hEα_le : (k0 ^ 2 / (1 - k0) ^ 3) * (∫ ω, S.alpha i ω ∂P) ≤
        (k0 ^ 2 / (1 - k0) ^ 3) * (∫ ω, S.lamHat i ω ∂P) := by
      refine mul_le_mul_of_nonneg_left
        (integral_mono hα_L1 ((S.memLp_lamHat hi_lt).integrable one_le_two)
          fun ω ↦ S.alpha_le_lamHat ω)
        (by positivity)
    have hA_sq_le : ∫ ω, (S.alpha i ω / (1 - k0)) ^ 2 ∂P ≤ ∫ ω, S.lamHat i ω ^ 2 ∂P := by
      let A : Ω → ℝ := fun ω ↦ S.alpha i ω / (1 - k0)
      have hA_eq : A = fun ω ↦ (1 - k0)⁻¹ * S.alpha i ω := by
        ext ω; dsimp only [A]; rw [div_eq_inv_mul]
      have hm_i : S.filtration (gridPt T n i) ≤ m := S.filtration.le (gridPt T n i)
      have hA_sm : StronglyMeasurable[S.filtration (gridPt T n i)] A := by
        rw [hA_eq]
        exact ((S.stronglyMeasurable_alpha_raw i).mono
          (S.rawFiltration_le_filtration (gridPt T n i))).const_mul (1 - k0)⁻¹
      have hA_L2 : MemLp A 2 P := by
        rw [hA_eq]
        exact (S.memLp_alpha hi_lt).const_mul (1 - k0)⁻¹
      have hL_L2 : MemLp (S.lamHat i) 2 P := S.memLp_lamHat hi_lt
      have hN_int : Integrable (fun ω ↦ (S.Nhat i ω : ℝ)) P :=
        (S.memLp_Nhat hi_lt).integrable one_le_two
      have hL_int : Integrable (S.lamHat i) P := hL_L2.integrable one_le_two
      have hlam_eq : S.lamHat i = S.alpha i + fun ω ↦ k0 * (S.Nhat i ω : ℝ) := by
        ext ω; exact S.lamHat_def i ω
      have hadd := condExp_add hα_L1 (hN_int.const_mul k0) (S.filtration (gridPt T n i))
      have hsmul := condExp_smul (μ := P) k0 (fun ω ↦ (S.Nhat i ω : ℝ))
        (S.filtration (gridPt T n i))
      have hα_cond : P[S.alpha i | S.filtration (gridPt T n i)] = S.alpha i :=
        condExp_of_stronglyMeasurable hm_i
          ((S.stronglyMeasurable_alpha_raw i).mono
            (S.rawFiltration_le_filtration (gridPt T n i)))
          hα_L1
      have hcond_lam : P[S.lamHat i | S.filtration (gridPt T n i)] =ᵐ[P] A := by
        filter_upwards [hadd, hsmul, S.condExp_Nhat_eq le_rfl hi_lt] with ω haddω hsmulω hNω
        have h1 : P[S.lamHat i | S.filtration (gridPt T n i)] ω =
            S.alpha i ω + k0 * P[S.lamHat i | S.filtration (gridPt T n i)] ω := by
          have hadd' : P[S.alpha i + fun ω' ↦ k0 * (S.Nhat i ω' : ℝ) |
                S.filtration (gridPt T n i)] ω =
              P[S.alpha i | S.filtration (gridPt T n i)] ω +
                P[fun ω' ↦ k0 * (S.Nhat i ω' : ℝ) | S.filtration (gridPt T n i)] ω := haddω
          have hsmul' : P[fun ω' ↦ k0 * (S.Nhat i ω' : ℝ) | S.filtration (gridPt T n i)] ω =
              k0 * P[fun ω' ↦ (S.Nhat i ω' : ℝ) | S.filtration (gridPt T n i)] ω := hsmulω
          conv_lhs => rw [hlam_eq]
          rw [hadd', hα_cond, hsmul', hNω]
        have h2 : (1 - k0) * P[S.lamHat i | S.filtration (gridPt T n i)] ω = S.alpha i ω := by
          linarith
        exact eq_div_of_mul_eq h1k_pos.ne' (by linarith)
      have hcross_int : Integrable (fun ω ↦ A ω * S.lamHat i ω) P := hA_L2.integrable_mul hL_L2
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := S.filtration (gridPt T n i))
        hA_sm hcross_int hL_int
      have hcross_eq : ∫ ω, A ω * S.lamHat i ω ∂P = ∫ ω, A ω ^ 2 ∂P := by
        rw [← integral_condExp hm_i]
        refine integral_congr_ae ?_
        filter_upwards [hpull, hcond_lam] with ω hp hc
        have hp' : P[fun ω' ↦ A ω' * S.lamHat i ω' | S.filtration (gridPt T n i)] ω =
            A ω * P[S.lamHat i | S.filtration (gridPt T n i)] ω := hp
        rw [hp', hc, sq]
      have hdiff_nn : 0 ≤ ∫ ω, (S.lamHat i ω - A ω) ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hdiff_eq : ∫ ω, (S.lamHat i ω - A ω) ^ 2 ∂P =
          (∫ ω, S.lamHat i ω ^ 2 ∂P) - 2 * ∫ ω, A ω * S.lamHat i ω ∂P + ∫ ω, A ω ^ 2 ∂P := by
        have h1 : (fun ω ↦ (S.lamHat i ω - A ω) ^ 2) =
            fun ω ↦ (S.lamHat i ω ^ 2 - 2 * (A ω * S.lamHat i ω)) + A ω ^ 2 := by
          ext ω; ring
        have hint1 : Integrable (fun ω ↦ S.lamHat i ω ^ 2 - 2 * (A ω * S.lamHat i ω)) P :=
          hL_L2.integrable_sq.sub (hcross_int.const_mul 2)
        have hint2 : Integrable (fun ω ↦ 2 * (A ω * S.lamHat i ω)) P := hcross_int.const_mul 2
        rw [h1, integral_add hint1 hA_L2.integrable_sq,
          integral_sub hL_L2.integrable_sq hint2, integral_const_mul]
      linarith
    have hLam_sq_le : ∫ ω, S.lamHat i ω ^ 2 ∂P ≤
        ∫ ω, S.lamHat i ω * maxJumpFunctional (S.schemeLambdaD01 ω) ∂P := by
      refine integral_mono (S.memLp_lamHat hi_lt).integrable_sq
        ((S.memLp_lamHat hi_lt).integrable_mul S.memLp_maxJumpFunctional_schemeLambdaD01)
        fun ω ↦ ?_
      have hnn : 0 ≤ S.lamHat i ω := S.lamHat_nonneg hi_lt ω
      have hle_max : S.lamHat i ω ≤ maxJumpFunctional (S.schemeLambdaD01 ω) := by
        rw [S.maxJumpFunctional_schemeLambdaD01 ω]
        exact Finset.le_sup' (fun j ↦ S.lamHat j ω) hi
      calc S.lamHat i ω ^ 2 = S.lamHat i ω * S.lamHat i ω := sq _
        _ ≤ S.lamHat i ω * maxJumpFunctional (S.schemeLambdaD01 ω) :=
          mul_le_mul_of_nonneg_left hle_max hnn
    linarith [hP_le_xi2, hExi2_eq, hEα_le, hA_sq_le, hLam_sq_le]
  have hsum_lam : ∑ i ∈ Finset.range n, ∫ ω, S.lamHat i ω ∂P = ∫ ω, S.schemeLambda T ω ∂P := by
    rw [← integral_finsetSum (Finset.range n) (f := fun i ω ↦ S.lamHat i ω) fun i hi ↦
      (S.memLp_lamHat (Finset.mem_range.mp hi)).integrable one_le_two]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have h1 := S.schemeLambda_gridPt n ω
    rw [gridPt_self T (Nat.one_le_iff_ne_zero.mp S.hn)] at h1
    exact h1.symm
  have hsum_prod :
      ∑ i ∈ Finset.range n, ∫ ω, S.lamHat i ω * maxJumpFunctional (S.schemeLambdaD01 ω) ∂P =
        ∫ ω, S.schemeLambda T ω * maxJumpFunctional (S.schemeLambdaD01 ω) ∂P := by
    rw [← integral_finsetSum (Finset.range n)
      (f := fun i ω ↦ S.lamHat i ω * maxJumpFunctional (S.schemeLambdaD01 ω))
      fun i hi ↦ (S.memLp_lamHat (Finset.mem_range.mp hi)).integrable_mul
        S.memLp_maxJumpFunctional_schemeLambdaD01]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    have h1 := S.schemeLambda_gridPt n ω
    rw [gridPt_self T (Nat.one_le_iff_ne_zero.mp S.hn)] at h1
    rw [← Finset.sum_mul, h1]
  calc P.real {ω | 1 < maxJumpFunctional (S.schemeCountD01 ω)}
      ≤ ∑ i ∈ Finset.range n, P.real {ω | 2 ≤ S.Nhat i ω} := h_union
    _ ≤ ∑ i ∈ Finset.range n,
          ((k0 ^ 2 / (1 - k0) ^ 3) * (∫ ω, S.lamHat i ω ∂P) +
            ∫ ω, S.lamHat i ω * maxJumpFunctional (S.schemeLambdaD01 ω) ∂P) :=
        Finset.sum_le_sum hstep
    _ = (k0 ^ 2 / (1 - k0) ^ 3) * (∑ i ∈ Finset.range n, ∫ ω, S.lamHat i ω ∂P) +
          ∑ i ∈ Finset.range n, ∫ ω, S.lamHat i ω * maxJumpFunctional (S.schemeLambdaD01 ω) ∂P := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (k0 ^ 2 / (1 - k0) ^ 3) * (∫ ω, S.schemeLambda T ω ∂P) +
          ∫ ω, S.schemeLambda T ω * maxJumpFunctional (S.schemeLambdaD01 ω) ∂P := by
        rw [hsum_lam, hsum_prod]

/-- Pathwise upper bound on the maximum jump of `S.schemeLambdaD01 ω`. -/
theorem maxJumpFunctional_schemeLambdaD01_le (ω : Ω) :
    maxJumpFunctional (S.schemeLambdaD01 ω) ≤
      contModulusOnIcc (fun t ↦ ∫ s in (0 : ℝ)..t, g₀ s) T (T / n) +
        supAbsFunctional (S.schemeCountD01 ω) *
          ((∫ s in (0 : ℝ)..(T - T / n), |K (s + T / n) - K s|) + kernelWeight K T n 0) := by
  rw [S.maxJumpFunctional_schemeLambdaD01 ω]
  refine Finset.sup'_le ⟨0, Finset.mem_range.mpr S.hn⟩ _ fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hj1_le : j + 1 ≤ n := Nat.succ_le_of_lt hj_lt
  have hlam_diff : S.lamHat j ω =
      S.schemeLambda (gridPt T n (j + 1)) ω - S.schemeLambda (gridPt T n j) ω := by
    rw [S.schemeLambda_gridPt (j + 1) ω, S.schemeLambda_gridPt j ω, Finset.sum_range_succ,
      add_sub_cancel_left]
  have hvar := S.schemeLambda_gridPt_sub_le (Nat.lt_succ_self j) hj1_le ω
  rw [← hlam_diff] at hvar
  have hstep_eq : gridPt T n (j + 1) - gridPt T n j = T / (n : ℝ) := by
    rw [gridPt_sub_gridPt T n j (j + 1) (Nat.le_succ j)]
    simp [gridPt_def]
  have hk0_eq : ∫ s in (0 : ℝ)..(gridPt T n (j + 1) - gridPt T n j), K s =
      kernelWeight K T n 0 := by
    rw [hstep_eq, kernelWeight_def, gridPt_zero]
    simp [gridPt_def]
  have hG₀_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g₀ s) (Icc 0 T) := by
    have h_int : IntegrableOn g₀ (uIcc 0 T) volume := by
      rw [uIcc_of_le S.hT.le]
      exact S.hg₀_int
    have hcont := intervalIntegral.continuousOn_primitive_interval h_int
    rwa [uIcc_of_le S.hT.le] at hcont
  have hg₀_bound : ∫ s in gridPt T n j..gridPt T n (j + 1), g₀ s ≤
      contModulusOnIcc (fun t ↦ ∫ s in (0 : ℝ)..t, g₀ s) T (T / (n : ℝ)) := by
    have hg0_0j : IntervalIntegrable g₀ volume 0 (gridPt T n j) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (gridPt_nonneg S.hT.le n j)).mpr
        (S.hg₀_int.mono_set (Icc_subset_Icc_right (gridPt_le_T S.hT.le S.hn hj_lt.le)))
    have hg0_jj1 : IntervalIntegrable g₀ volume (gridPt T n j) (gridPt T n (j + 1)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (gridPt_mono S.hT.le n (Nat.le_succ j))).mpr
        (S.hg₀_int.mono_set fun s hs ↦ ⟨(gridPt_nonneg S.hT.le n j).trans hs.1,
          hs.2.trans (gridPt_le_T S.hT.le S.hn hj1_le)⟩)
    have heq : ∫ s in gridPt T n j..gridPt T n (j + 1), g₀ s =
        (∫ s in (0 : ℝ)..gridPt T n (j + 1), g₀ s) - ∫ s in (0 : ℝ)..gridPt T n j, g₀ s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hg0_0j hg0_jj1]
      ring
    rw [heq]
    refine (le_abs_self _).trans (abs_sub_le_contModulusOnIcc hG₀_cont
      ⟨gridPt_nonneg S.hT.le n j, gridPt_le_T S.hT.le S.hn hj_lt.le⟩
      ⟨gridPt_nonneg S.hT.le n (j + 1), gridPt_le_T S.hT.le S.hn hj1_le⟩ ?_)
    rw [hstep_eq, abs_of_nonneg (div_nonneg S.hT.le (Nat.cast_nonneg n))]
  have hk_bound : ∫ s in (0 : ℝ)..gridPt T n j, |K (s + gridPt T n (j + 1) - gridPt T n j) - K s| ≤
      ∫ s in (0 : ℝ)..(T - T / (n : ℝ)), |K (s + T / (n : ℝ)) - K s| := by
    have hfun : (fun s ↦ |K (s + gridPt T n (j + 1) - gridPt T n j) - K s|) =
        fun s ↦ |K (s + T / (n : ℝ)) - K s| := by
      ext s; rw [add_sub_assoc, hstep_eq]
    rw [hfun]
    have hj_le_sub : gridPt T n j ≤ T - T / (n : ℝ) := by
      have h1 : gridPt T n (j + 1) ≤ T := gridPt_le_T S.hT.le S.hn hj1_le
      linarith [hstep_eq]
    have h0_le_sub : 0 ≤ T - T / (n : ℝ) :=
      (gridPt_nonneg S.hT.le n j).trans hj_le_sub
    have hstep_nn : 0 ≤ T / (n : ℝ) := div_nonneg S.hT.le (Nat.cast_nonneg n)
    have hint_K : IntervalIntegrable (fun s ↦ |K (s + T / (n : ℝ)) - K s|)
        volume 0 (T - T / (n : ℝ)) := by
      have hK1 : IntervalIntegrable K volume 0 (T - T / (n : ℝ)) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le h0_le_sub]
        exact S.hK_int.mono_set (Icc_subset_Icc_right (sub_le_self T hstep_nn))
      have hK2 : IntervalIntegrable (fun s ↦ K (s + T / (n : ℝ))) volume 0 (T - T / (n : ℝ)) := by
        have hstep_le : T / (n : ℝ) ≤ T := div_le_self S.hT.le (Nat.one_le_cast.mpr S.hn)
        rw [IntervalIntegrable.comp_add_right_iff, zero_add, sub_add_cancel,
          intervalIntegrable_iff_integrableOn_Icc_of_le hstep_le]
        exact S.hK_int.mono_set (Icc_subset_Icc_left hstep_nn)
      exact (hK2.sub hK1).norm
    exact intervalIntegral.integral_mono_interval le_rfl (gridPt_nonneg S.hT.le n j) hj_le_sub
      (ae_of_all _ fun _ ↦ abs_nonneg _) hint_K
  have hN_nn : 0 ≤ supAbsFunctional (S.schemeCountD01 ω) := supAbsFunctional_nonneg _
  linarith [mul_le_mul_of_nonneg_left (add_le_add hk_bound hk0_eq.le) hN_nn]

end JumpBounds

end HawkesIviScheme

private lemma tendsto_div_nhdsGT_zero {T : ℝ} (hT : 0 < T) {ν : ℕ → ℕ}
    (hν : Tendsto ν atTop atTop) :
    Tendsto (fun k : ℕ ↦ T / (ν k : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hν))
    (by
      filter_upwards [hν.eventually_gt_atTop 0] with k hk
      exact div_pos hT (Nat.cast_pos.mpr hk))

/-- Expected maximum jump of `Λ^{ν_k}` vanishes as `ν_k → ∞`. -/
theorem tendsto_integral_maxJumpFunctional_schemeLambdaD01 {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {T : ℝ} {g₀ K : ℝ → ℝ} {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop)
    (S : ∀ k, HawkesIviScheme (P k) T g₀ K (ν k)) :
    Tendsto (fun k ↦ ∫ ω, maxJumpFunctional ((S k).schemeLambdaD01 ω) ∂(P k)) atTop (𝓝 0) := by
  have hT : 0 < T := (S 0).hT
  have hg₀_int : IntegrableOn g₀ (Icc 0 T) := (S 0).hg₀_int
  have hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s := (S 0).hK_nonneg
  have hK_int : IntegrableOn K (Icc 0 T) := (S 0).hK_int
  obtain ⟨C_N, hCN_nn, hCN⟩ := exists_uniform_bound_schemeCount hT hK_nonneg hK_int
  let G₀ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g₀ s
  have hG₀_cont : ContinuousOn G₀ (Icc 0 T) := by
    have h_int : IntegrableOn g₀ (uIcc 0 T) volume := by rwa [uIcc_of_le hT.le]
    have hc := intervalIntegral.continuousOn_primitive_interval h_int
    rwa [uIcc_of_le hT.le] at hc
  let B : ℕ → ℝ := fun k ↦
    contModulusOnIcc G₀ T (T / (ν k : ℝ)) +
      C_N * ((∫ s in (0 : ℝ)..(T - T / (ν k : ℝ)), |K (s + T / (ν k : ℝ)) - K s|) +
        kernelWeight K T (ν k) 0)
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ contModulusOnIcc G₀ T (T / (ν k : ℝ))) atTop (𝓝 0) :=
      (tendsto_contModulusOnIcc_nhdsGT_zero hT.le hG₀_cont).comp (tendsto_div_nhdsGT_zero hT hν)
    have h2 : Tendsto
        (fun k ↦ ∫ s in (0 : ℝ)..(T - T / (ν k : ℝ)), |K (s + T / (ν k : ℝ)) - K s|)
        atTop (𝓝 0) :=
      (tendsto_integral_abs_translate_sub_div_atTop hT.le hK_int).comp hν
    have h3 : Tendsto (fun k ↦ kernelWeight K T (ν k) 0) atTop (𝓝 0) :=
      (tendsto_kernelWeight_zero hT hK_int).comp hν
    simpa [B] using h1.add (tendsto_const_nhds.mul (h2.add h3))
  refine squeeze_zero' (Eventually.of_forall fun k ↦
    integral_nonneg fun ω ↦ maxJumpFunctional_nonneg _)
    (Eventually.of_forall fun k ↦ ?_) hB_tend
  have hJ_int : Integrable (fun ω ↦ maxJumpFunctional ((S k).schemeLambdaD01 ω)) (P k) :=
    (S k).memLp_maxJumpFunctional_schemeLambdaD01.integrable one_le_two
  have hN_int : Integrable (fun ω ↦ supAbsFunctional ((S k).schemeCountD01 ω)) (P k) :=
    (S k).memLp_supAbsFunctional_schemeCountD01.integrable one_le_two
  let a_k : ℝ := contModulusOnIcc G₀ T (T / (ν k : ℝ))
  let b_k : ℝ := (∫ s in (0 : ℝ)..(T - T / (ν k : ℝ)), |K (s + T / (ν k : ℝ)) - K s|) +
    kernelWeight K T (ν k) 0
  have hb_nn : 0 ≤ b_k := by
    have hle : T / (ν k : ℝ) ≤ T := div_le_self hT.le (Nat.one_le_cast.mpr (S k).hn)
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..(T - T / (ν k : ℝ)), |K (s + T / (ν k : ℝ)) - K s| :=
      intervalIntegral.integral_nonneg (sub_nonneg.mpr hle) fun _ _ ↦ abs_nonneg _
    have h2 : 0 ≤ kernelWeight K T (ν k) 0 :=
      kernelWeight_nonneg hT.le hK_nonneg (S k).hn (S k).hn
    exact add_nonneg h1 h2
  have hm := integral_mono hJ_int ((integrable_const a_k).add (hN_int.const_mul b_k)) fun ω ↦ by
    change maxJumpFunctional ((S k).schemeLambdaD01 ω) ≤
      a_k + b_k * supAbsFunctional ((S k).schemeCountD01 ω)
    rw [mul_comm b_k]
    exact (S k).maxJumpFunctional_schemeLambdaD01_le ω
  change (∫ ω, maxJumpFunctional ((S k).schemeLambdaD01 ω) ∂(P k)) ≤
    ∫ ω, a_k + b_k * supAbsFunctional ((S k).schemeCountD01 ω) ∂(P k) at hm
  have hm_rew : ∫ ω, a_k + b_k * supAbsFunctional ((S k).schemeCountD01 ω) ∂(P k) =
      a_k + (∫ ω, supAbsFunctional ((S k).schemeCountD01 ω) ∂(P k)) * b_k := by
    rw [integral_add (integrable_const a_k) (hN_int.const_mul b_k), integral_const,
      probReal_univ, one_smul, integral_const_mul, mul_comm]
  rw [hm_rew] at hm
  have hEN := (hCN (P k) (ν k) (S k)).1
  exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hEN hb_nn))

/-- **Asymptotic unit-jump lemma (Lemma 5.6, `main.tex` L1109–1158)**:
for any sequence of Hawkes iVi schemes with step counts `ν k → ∞`,
`ℙ(sup_{0 ≤ t ≤ T} ΔN^{ν_k}_t > 1) → 0`. -/
theorem tendsto_measureReal_maxJumpFunctional_schemeCountD01_gt_one {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {T : ℝ} {g₀ K : ℝ → ℝ} {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop)
    (S : ∀ k, HawkesIviScheme (P k) T g₀ K (ν k)) :
    Tendsto (fun k ↦ (P k).real {ω | 1 < maxJumpFunctional ((S k).schemeCountD01 ω)})
      atTop (𝓝 0) := by
  have hT : 0 < T := (S 0).hT
  have hg₀_int : IntegrableOn g₀ (Icc 0 T) := (S 0).hg₀_int
  have hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s := (S 0).hK_nonneg
  have hK_int : IntegrableOn K (Icc 0 T) := (S 0).hK_int
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_uniform_bound_schemeLambda hT hK_nonneg hK_int
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_uniform_bound_schemeLambda_sq hT hK_nonneg hK_int
  obtain ⟨C_N₂, hCN₂_nn, hCN₂⟩ := exists_uniform_bound_schemeCount_sq hT hK_nonneg hK_int
  let G₀ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g₀ s
  have hG₀_cont : ContinuousOn G₀ (Icc 0 T) := by
    have h_int : IntegrableOn g₀ (uIcc 0 T) volume := by rwa [uIcc_of_le hT.le]
    have hc := intervalIntegral.continuousOn_primitive_interval h_int
    rwa [uIcc_of_le hT.le] at hc
  let B : ℕ → ℝ := fun k ↦
    (kernelWeight K T (ν k) 0 ^ 2 / (1 - kernelWeight K T (ν k) 0) ^ 3) * C₁ +
      contModulusOnIcc G₀ T (T / (ν k : ℝ)) * C₁ +
      (C₂ + C_N₂) * ((∫ s in (0 : ℝ)..(T - T / (ν k : ℝ)), |K (s + T / (ν k : ℝ)) - K s|) +
        kernelWeight K T (ν k) 0)
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    have hk0_tend : Tendsto (fun k ↦ kernelWeight K T (ν k) 0) atTop (𝓝 0) :=
      (tendsto_kernelWeight_zero hT hK_int).comp hν
    have hcoeff_tend :
        Tendsto (fun k ↦ kernelWeight K T (ν k) 0 ^ 2 / (1 - kernelWeight K T (ν k) 0) ^ 3)
          atTop (𝓝 0) := by
      have hnum : Tendsto (fun k ↦ kernelWeight K T (ν k) 0 ^ 2) atTop (𝓝 0) := by
        simpa using hk0_tend.pow 2
      have hden : Tendsto (fun k ↦ (1 - kernelWeight K T (ν k) 0) ^ 3) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hk0_tend).pow 3
      have hdiv := hnum.div hden one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv
    have hmod_tend : Tendsto (fun k ↦ contModulusOnIcc G₀ T (T / (ν k : ℝ))) atTop (𝓝 0) :=
      (tendsto_contModulusOnIcc_nhdsGT_zero hT.le hG₀_cont).comp (tendsto_div_nhdsGT_zero hT hν)
    have htrans_tend : Tendsto
        (fun k ↦ ∫ s in (0 : ℝ)..(T - T / (ν k : ℝ)), |K (s + T / (ν k : ℝ)) - K s|)
        atTop (𝓝 0) :=
      (tendsto_integral_abs_translate_sub_div_atTop hT.le hK_int).comp hν
    have h1 := hcoeff_tend.mul (tendsto_const_nhds (x := C₁))
    have h2 := hmod_tend.mul (tendsto_const_nhds (x := C₁))
    have h3 := (tendsto_const_nhds (x := C₂ + C_N₂)).mul (htrans_tend.add hk0_tend)
    simpa [B] using (h1.add h2).add h3
  refine squeeze_zero' (Eventually.of_forall fun k ↦ measureReal_nonneg)
    (Eventually.of_forall fun k ↦ ?_) hB_tend
  have hprob := (S k).measureReal_maxJumpFunctional_schemeCountD01_gt_one_le
  have hEL_le : ∫ ω, (S k).schemeLambda T ω ∂(P k) ≤ C₁ := (hC₁ (P k) (ν k) (S k)).2.2
  have hk0_coeff_nn :
      0 ≤ kernelWeight K T (ν k) 0 ^ 2 / (1 - kernelWeight K T (ν k) 0) ^ 3 := by
    have h1 : 0 < 1 - kernelWeight K T (ν k) 0 := sub_pos.mpr (S k).hk0
    positivity
  have hterm1 :
      (kernelWeight K T (ν k) 0 ^ 2 / (1 - kernelWeight K T (ν k) 0) ^ 3) *
        (∫ ω, (S k).schemeLambda T ω ∂(P k)) ≤
        (kernelWeight K T (ν k) 0 ^ 2 / (1 - kernelWeight K T (ν k) 0) ^ 3) * C₁ :=
    mul_le_mul_of_nonneg_left hEL_le hk0_coeff_nn
  let a_k : ℝ := contModulusOnIcc G₀ T (T / (ν k : ℝ))
  let b_k : ℝ := (∫ s in (0 : ℝ)..(T - T / (ν k : ℝ)), |K (s + T / (ν k : ℝ)) - K s|) +
    kernelWeight K T (ν k) 0
  have ha_nn : 0 ≤ a_k := contModulusOnIcc_nonneg G₀ T (T / (ν k : ℝ))
  have hb_nn : 0 ≤ b_k := by
    have hle : T / (ν k : ℝ) ≤ T := div_le_self hT.le (Nat.one_le_cast.mpr (S k).hn)
    exact add_nonneg
      (intervalIntegral.integral_nonneg (sub_nonneg.mpr hle) fun _ _ ↦ abs_nonneg _)
      (kernelWeight_nonneg hT.le hK_nonneg (S k).hn (S k).hn)
  have hL_L2 : MemLp ((S k).schemeLambda T) 2 (P k) := (S k).memLp_schemeLambda le_rfl
  have hN_L2 : MemLp (fun ω ↦ supAbsFunctional ((S k).schemeCountD01 ω)) 2 (P k) :=
    (S k).memLp_supAbsFunctional_schemeCountD01
  have hJ_L2 : MemLp (fun ω ↦ maxJumpFunctional ((S k).schemeLambdaD01 ω)) 2 (P k) :=
    (S k).memLp_maxJumpFunctional_schemeLambdaD01
  have hprod_J_int : Integrable
      (fun ω ↦ (S k).schemeLambda T ω * maxJumpFunctional ((S k).schemeLambdaD01 ω)) (P k) :=
    hL_L2.integrable_mul hJ_L2
  have hprod_N_int : Integrable
      (fun ω ↦ (S k).schemeLambda T ω * supAbsFunctional ((S k).schemeCountD01 ω)) (P k) :=
    hL_L2.integrable_mul hN_L2
  have hpw_prod : ∀ ω, (S k).schemeLambda T ω * maxJumpFunctional ((S k).schemeLambdaD01 ω) ≤
      a_k * (S k).schemeLambda T ω +
        b_k * ((S k).schemeLambda T ω * supAbsFunctional ((S k).schemeCountD01 ω)) := fun ω ↦ by
    have hL_nn : 0 ≤ (S k).schemeLambda T ω := (S k).schemeLambda_nonneg le_rfl ω
    have hJ := (S k).maxJumpFunctional_schemeLambdaD01_le ω
    calc (S k).schemeLambda T ω * maxJumpFunctional ((S k).schemeLambdaD01 ω)
        ≤ (S k).schemeLambda T ω * (a_k + supAbsFunctional ((S k).schemeCountD01 ω) * b_k) :=
          mul_le_mul_of_nonneg_left hJ hL_nn
      _ = a_k * (S k).schemeLambda T ω +
            b_k * ((S k).schemeLambda T ω * supAbsFunctional ((S k).schemeCountD01 ω)) := by ring
  have hm_prod := integral_mono hprod_J_int
    (((hL_L2.integrable one_le_two).const_mul a_k).add (hprod_N_int.const_mul b_k)) hpw_prod
  change (∫ ω, (S k).schemeLambda T ω * maxJumpFunctional ((S k).schemeLambdaD01 ω) ∂(P k)) ≤
    ∫ ω, a_k * (S k).schemeLambda T ω +
      b_k * ((S k).schemeLambda T ω * supAbsFunctional ((S k).schemeCountD01 ω)) ∂(P k) at hm_prod
  rw [integral_add ((hL_L2.integrable one_le_two).const_mul a_k) (hprod_N_int.const_mul b_k),
    integral_const_mul, integral_const_mul] at hm_prod
  have hLN_le_sq : ∫ ω, (S k).schemeLambda T ω * supAbsFunctional ((S k).schemeCountD01 ω) ∂(P k) ≤
      C₂ + C_N₂ := by
    have hm2 := integral_mono hprod_N_int (hL_L2.integrable_sq.add hN_L2.integrable_sq)
      fun ω ↦ by
        dsimp only [Pi.add_apply]
        have hsq := sq_nonneg ((S k).schemeLambda T ω - supAbsFunctional ((S k).schemeCountD01 ω))
        nlinarith
    change (∫ ω, (S k).schemeLambda T ω * supAbsFunctional ((S k).schemeCountD01 ω) ∂(P k)) ≤
      ∫ ω, (S k).schemeLambda T ω ^ 2 + supAbsFunctional ((S k).schemeCountD01 ω) ^ 2 ∂(P k) at hm2
    rw [integral_add hL_L2.integrable_sq hN_L2.integrable_sq] at hm2
    exact hm2.trans (add_le_add (hC₂ (P k) (ν k) (S k)).2.2 (hCN₂ (P k) (ν k) (S k)).1)
  have hterm2 :
      ∫ ω, (S k).schemeLambda T ω * maxJumpFunctional ((S k).schemeLambdaD01 ω) ∂(P k) ≤
        a_k * C₁ + (C₂ + C_N₂) * b_k := by
    calc ∫ ω, (S k).schemeLambda T ω * maxJumpFunctional ((S k).schemeLambdaD01 ω) ∂(P k)
        ≤ a_k * (∫ ω, (S k).schemeLambda T ω ∂(P k)) +
            b_k * ∫ ω, (S k).schemeLambda T ω *
              supAbsFunctional ((S k).schemeCountD01 ω) ∂(P k) := hm_prod
      _ ≤ a_k * C₁ + b_k * (C₂ + C_N₂) :=
          add_le_add (mul_le_mul_of_nonneg_left hEL_le ha_nn)
            (mul_le_mul_of_nonneg_left hLN_le_sq hb_nn)
      _ = a_k * C₁ + (C₂ + C_N₂) * b_k := by ring
  linarith [hprob, hterm1, hterm2]

end SchemeJumpBounds

end Papers.arxiv_2511_13554
