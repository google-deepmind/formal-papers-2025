module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Tobias J.
   Oechtering, Mikael Skoglund, "Bounds on the privacy amplification of arbitrary channels via
   the contraction of $f_α$-divergence", arXiv:2501.11473 (v4),
   https://arxiv.org/abs/2501.11473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Divergence.Contraction.FAlpha
public import PaperLib.InformationTheory.Divergence.Contraction.FAlphaPinsker
public import PaperLib.InformationTheory.Divergence.Contraction.HockeyStick
public import PaperLib.InformationTheory.Divergence.Contraction.ReversePinsker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2501_11473.Defs

import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Reverse Pinsker and Joint-Range Pinsker Inequalities for $f_\alpha$-Divergence

Forward and reverse Pinsker inequalities for power-type $f_\alpha$-divergences ($\alpha > 1$),
Rényi and max-divergence consequences, binary joint-range calculus and convexity, tightness,
interior critical-point analysis, and generalized inverse bounds from `arXiv:2501.11473v4`.

## Main declarations

* **Reverse Pinsker & Rényi**: `reversePinskerConst_eq_paper_formula`, `pairRatioMin`,
  `pairRatioMax`, `hockeyStickDivReal_eq_zero_of_notMem_Ioo`, `reversePinskerEnvelopeBounds`,
  `reversePinskerEnvelope`, `hockeyStickDivReal_le_reversePinskerEnvelope`,
  `integral_reversePinskerEnvelopeBounds_eq`, `fAlphaDiv_le_paperTV_mul_reversePinsker_credal`,
  `renyiDiv_ofReal_le_paperTV_reversePinsker`, `tendsto_renyiReversePinskerBound_atTop`,
  `iSup_maxDiv_eq_log_probRatioMax`, and `fAlphaDiv_le_paperTV_mul_sasonVerdu`.
* **Joint-range Pinsker & inverse**: `fAlphaPinskerLower_paperTV_le_fAlphaDiv`,
  `fAlphaPinskerLowerReal_paperTV_le_fAlphaDiv_of_mutuallyAC`, `binaryFAlphaDiv`, `binaryJointPsi`,
  `binaryFAlphaDiv_image_eq_binaryJointPsi_range`, `hasDerivAt_binaryJointPsi`,
  `hasDerivAt_deriv_binaryJointPsi`, `convexOn_binaryJointPsi`,
  `deriv_binaryJointPsi_ge_of_one_div_le`, `binaryJointPsi_ge_at_zero_of_one_div_le`,
  `binaryJointPsi_ge_of_two_le`, `exp_paperTV_sq_sub_one_le_fAlphaDiv`,
  `exists_bool_fAlphaPinsker_paperTV_attained_of_one_div_le`,
  `iInf_fAlphaDiv_mutuallyAC_eq_fAlphaPinskerLower`, `binaryJointPsi_two_attained`,
  `exists_interior_critical_point_binaryJointPsi`, `injOn_fAlphaPinskerLowerReal`,
  `not_surjOn_fAlphaPinskerLowerReal_Ico_of_ne_two`, `surjOn_fAlphaPinskerLowerReal_two`,
  `bijOn_fAlphaPinskerLowerReal_two`, `paperTV_le_fAlphaPinskerInv`, and
  `paperTV_le_fAlphaPinskerInv_of_le`.

## Source correspondence

From `arXiv:2501.11473v4`:
* `sections/pinsker.tex` (Section IV: Theorem 6, Remark 7, Theorem 8, Remark 9, Remark 10).
* `sections/appendix.tex` (Appendix A: joint-range proof of Theorem 8).

## Formalization Notes

* `sections/pinsker.tex` (Remark 10, lines 118–129): $g_\alpha$ fails to be surjective onto
  $[0, \infty)$ only when $\alpha \neq 2$ (`not_surjOn_fAlphaPinskerLowerReal_Ico_of_ne_two`);
  at $\alpha = 2$, $g_2$ is continuous and bijective from $[0, 1)$ onto $[0, \infty)$
  (`surjOn_fAlphaPinskerLowerReal_two`, `bijOn_fAlphaPinskerLowerReal_two`). -/

public section
namespace Papers.arxiv_2501_11473
open Filter InformationTheory PaperLib.InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

section ReversePinsker

/-- Algebraic two-fraction formula for `reversePinskerConst α u v` when `1 < u` and `v < 1`. -/
theorem reversePinskerConst_eq_paper_formula (α : ℝ) {u v : ℝ} (hu : 1 < u) (hv : v < 1) :
    reversePinskerConst α u v = (u ^ α - 1) / (u - 1) - (1 - v ^ α) / (1 - v) := by
  rw [reversePinskerConst_def, reversePinskerSlope_of_ne_one α hu.ne',
    reversePinskerSlope_of_ne_one α hv.ne]
  congr 1; field_simp [sub_ne_zero.mpr hv.ne, sub_ne_zero.mpr hv.ne.symm]; ring

/-- Pairwise minimum likelihood ratio $\Gamma_{\min}(X, P, Q) = \min_{x \in X} P(x) / Q(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def pairRatioMin {X : Type*} [Fintype X] [Nonempty X] (P Q : PMF X) : ℝ :=
  (Finset.univ.image fun x : X ↦ (P x).toReal / (Q x).toReal).min' (Finset.univ_nonempty.image _)
/-- Definitional unfolding of `pairRatioMin`. -/
theorem pairRatioMin_def {X : Type*} [Fintype X] [Nonempty X] (P Q : PMF X) :
    pairRatioMin P Q = (Finset.univ.image fun x : X ↦ (P x).toReal / (Q x).toReal).min'
      (Finset.univ_nonempty.image _) := by rfl
/-- Lower-bound characterization of `pairRatioMin`. -/
@[simp, grind =] theorem le_pairRatioMin_iff {X : Type*} [Fintype X] [Nonempty X] (P Q : PMF X)
    (c : ℝ) : c ≤ pairRatioMin P Q ↔ ∀ x : X, c ≤ (P x).toReal / (Q x).toReal := by
  rw [pairRatioMin_def, Finset.le_min'_iff]; simp
/-- Pairwise maximum likelihood ratio $\Gamma_{\max}(X, P, Q) = \max_{x \in X} P(x) / Q(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def pairRatioMax {X : Type*} [Fintype X] [Nonempty X] (P Q : PMF X) : ℝ :=
  (Finset.univ.image fun x : X ↦ (P x).toReal / (Q x).toReal).max' (Finset.univ_nonempty.image _)
/-- Definitional unfolding of `pairRatioMax`. -/
theorem pairRatioMax_def {X : Type*} [Fintype X] [Nonempty X] (P Q : PMF X) :
    pairRatioMax P Q = (Finset.univ.image fun x : X ↦ (P x).toReal / (Q x).toReal).max'
      (Finset.univ_nonempty.image _) := by rfl
/-- Upper-bound characterization of `pairRatioMax`. -/
@[simp, grind =] theorem pairRatioMax_le_iff {X : Type*} [Fintype X] [Nonempty X] (P Q : PMF X)
    (c : ℝ) : pairRatioMax P Q ≤ c ↔ ∀ x : X, (P x).toReal / (Q x).toReal ≤ c := by
  rw [pairRatioMax_def, Finset.max'_le_iff]; simp

private lemma pairRatioMin_bounds {X : Type*} [Fintype X] [Nonempty X] (P Q : PMF X) :
    0 ≤ pairRatioMin P Q ∧ pairRatioMin P Q ≤ 1 ∧
      ∀ x : X, pairRatioMin P Q * (Q x).toReal ≤ (P x).toReal := by
  have hmul : ∀ x : X, pairRatioMin P Q * (Q x).toReal ≤ (P x).toReal := fun x ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q x)) with h0 | hpos
    · rw [← h0, mul_zero]; exact ENNReal.toReal_nonneg
    · exact (le_div_iff₀ hpos).1 ((le_pairRatioMin_iff P Q _).1 le_rfl x)
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hmul x
  rw [← Finset.mul_sum, Q.sum_toReal_eq_one, P.sum_toReal_eq_one, mul_one] at hsum
  exact ⟨(le_pairRatioMin_iff P Q 0).2 fun _ ↦ div_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg, hsum, hmul⟩
private lemma pairRatioMax_bounds {X : Type*} [Fintype X] [Nonempty X] (P : PMF X) {Q : PMF X}
    (hQ : ∀ x : X, 0 < (Q x).toReal) :
    1 ≤ pairRatioMax P Q ∧ ∀ x : X, (P x).toReal ≤ pairRatioMax P Q * (Q x).toReal := by
  have hmul : ∀ x : X, (P x).toReal ≤ pairRatioMax P Q * (Q x).toReal := fun x ↦
    (div_le_iff₀ (hQ x)).1 ((pairRatioMax_le_iff P Q _).1 le_rfl x)
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hmul x
  rw [P.sum_toReal_eq_one, ← Finset.mul_sum, Q.sum_toReal_eq_one, mul_one] at hsum
  exact ⟨hsum, hmul⟩

/-- Support-interval vanishing of `hockeyStickDivReal` outside `(pairRatioMin, pairRatioMax)`. -/
theorem hockeyStickDivReal_eq_zero_of_notMem_Ioo {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] (P : PMF X) {Q : PMF X} (hQ : ∀ x : X, 0 < (Q x).toReal) {γ : ℝ}
    (hγ : γ ∉ Set.Ioo (pairRatioMin P Q) (pairRatioMax P Q)) :
    hockeyStickDivReal γ P.toMeasure Q.toMeasure = 0 := by
  rcases lt_or_ge γ 0 with hneg | hγ0
  · exact hockeyStickDivReal_of_neg hneg P.toMeasure Q.toMeasure
  · rcases le_or_gt γ (pairRatioMin P Q) with hlo | hlo
    · exact hockeyStickDivReal_pmf_eq_zero_of_nonneg_le P Q (pairRatioMin_bounds P Q).2.1
        (pairRatioMin_bounds P Q).2.2 hγ0 hlo
    · exact hockeyStickDivReal_pmf_eq_zero_of_ge_le P Q (pairRatioMax_bounds P hQ).1
        (pairRatioMax_bounds P hQ).2 (not_lt.mp fun hlt ↦ hγ ⟨hlo, hlt⟩)

/-- Piecewise-linear upper-envelope function $g(\gamma)$ parameterized by `Δ` and `[v, u]`. -/
@[nolint defsWithUnderscore]
noncomputable def reversePinskerEnvelopeBounds (Δ v u γ : ℝ) : ℝ :=
  if v < γ ∧ γ ≤ 1 ∧ 0 < γ then Δ * ((γ - v) / (1 - v))
  else if 1 < γ ∧ γ < u then Δ * ((u - γ) / (u - 1)) else 0
/-- Definitional unfolding of `reversePinskerEnvelopeBounds`. -/
theorem reversePinskerEnvelopeBounds_def (Δ v u γ : ℝ) :
    reversePinskerEnvelopeBounds Δ v u γ = if v < γ ∧ γ ≤ 1 ∧ 0 < γ then Δ * ((γ - v) / (1 - v))
      else if 1 < γ ∧ γ < u then Δ * ((u - γ) / (u - 1)) else 0 := by rfl
/-- Vanishing of `reversePinskerEnvelopeBounds` at `Δ = 0`. -/
@[simp, grind =] theorem reversePinskerEnvelopeBounds_zero_left (v u γ : ℝ) :
    reversePinskerEnvelopeBounds 0 v u γ = 0 := by
  rw [reversePinskerEnvelopeBounds_def]; split_ifs <;> simp
/-- Pairwise piecewise-linear Hockey-stick upper envelope $g(\gamma)$ for `P, Q : PMF X`. -/
@[nolint defsWithUnderscore]
noncomputable def reversePinskerEnvelope {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    (P Q : PMF X) (γ : ℝ) : ℝ := reversePinskerEnvelopeBounds (paperTV P.toMeasure Q.toMeasure)
      (pairRatioMin P Q) (pairRatioMax P Q) γ
/-- Definitional unfolding of `reversePinskerEnvelope`. -/
theorem reversePinskerEnvelope_def {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    (P Q : PMF X) (γ : ℝ) :
    reversePinskerEnvelope P Q γ = reversePinskerEnvelopeBounds (paperTV P.toMeasure Q.toMeasure)
      (pairRatioMin P Q) (pairRatioMax P Q) γ := by rfl
/-- Self-envelope vanishing `reversePinskerEnvelope P P γ = 0`. -/
@[simp, grind =] theorem reversePinskerEnvelope_self {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] (P : PMF X) (γ : ℝ) : reversePinskerEnvelope P P γ = 0 := by
  rw [reversePinskerEnvelope_def, paperTV_self, reversePinskerEnvelopeBounds_zero_left]
/-- Peak evaluation at `γ = 1`: `reversePinskerEnvelope P Q 1 = paperTV P.toMeasure Q.toMeasure`. -/
theorem reversePinskerEnvelope_one {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    (P Q : PMF X) : reversePinskerEnvelope P Q 1 = paperTV P.toMeasure Q.toMeasure := by
  rcases eq_or_ne P Q with rfl | hPQ
  · rw [reversePinskerEnvelope_self, paperTV_self]
  · have hv_lt : pairRatioMin P Q < 1 := by
      refine lt_of_le_of_ne (pairRatioMin_bounds P Q).2.1 fun h1 ↦ hPQ (PMF.ext fun x ↦ ?_)
      have hsum : ∑ y : X, ((P y).toReal - (Q y).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, P.sum_toReal_eq_one, Q.sum_toReal_eq_one, sub_self]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sub_nonneg.mpr
        (by have := (pairRatioMin_bounds P Q).2.2 y; rwa [h1, one_mul] at this)).1
        hsum x (Finset.mem_univ x)
      rw [← ENNReal.ofReal_toReal (P.apply_ne_top x), ← ENNReal.ofReal_toReal (Q.apply_ne_top x),
        show (P x).toReal = (Q x).toReal by linarith]
    rw [reversePinskerEnvelope_def, reversePinskerEnvelopeBounds_def,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hv_lt, le_rfl, zero_lt_one⟩).elim,
      div_self (sub_pos.mpr hv_lt).ne', mul_one]

/-- Pointwise Hockey-stick upper bound `E_γ(P ‖ Q) ≤ reversePinskerEnvelope P Q γ`. -/
theorem hockeyStickDivReal_le_reversePinskerEnvelope {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] (P : PMF X) {Q : PMF X} (hQ : ∀ x : X, 0 < (Q x).toReal) (γ : ℝ) :
    hockeyStickDivReal γ P.toMeasure Q.toMeasure ≤ reversePinskerEnvelope P Q γ := by
  obtain ⟨hv0, hv1, hv⟩ := pairRatioMin_bounds P Q; obtain ⟨hu1, hu⟩ := pairRatioMax_bounds P hQ
  rw [reversePinskerEnvelope_def, reversePinskerEnvelopeBounds_def]
  rcases lt_or_ge γ 0 with hneg | hγ0
  · rw [hockeyStickDivReal_of_neg hneg,
      ite_eq_right_iff.mpr fun h ↦ absurd hneg (not_lt.mpr h.2.2.le),
      ite_eq_right_iff.mpr fun h ↦ absurd hneg (not_lt.mpr (zero_le_one.trans h.1.le))]
  · split_ifs with hleft hright
    · rw [paperTV_def, mul_comm]; exact hockeyStickDivReal_pmf_le_left P Q hv0
        (hleft.1.trans_le hleft.2.1) hv ⟨hleft.1.le, hleft.2.1⟩
    · rw [paperTV_def, mul_comm]; exact hockeyStickDivReal_pmf_le_right P Q
        (hright.1.trans hright.2) hu ⟨hright.1.le, hright.2.le⟩
    · rcases le_or_gt γ (pairRatioMin P Q) with hγv | hvγ
      · rw [hockeyStickDivReal_pmf_eq_zero_of_nonneg_le P Q hv1 hv hγ0 hγv]
      · rcases le_or_gt γ 1 with hγ1 | h1γ
        · exact (hleft ⟨hvγ, hγ1, hv0.trans_lt hvγ⟩).elim
        · rw [hockeyStickDivReal_pmf_eq_zero_of_ge_le P Q hu1 hu
            (not_lt.mp fun hγu ↦ hright ⟨h1γ, hγu⟩)]

private lemma integral_lin_rpow {α a b x y : ℝ} (hα : 1 < α) (hxy : x ≤ y) {f : ℝ → ℝ}
    (hc : ∀ γ, x < γ → γ ≤ y → f γ = a * γ ^ (α - 1) + b * γ ^ (α - 2)) :
    (∫ γ in x..y, f γ) = a * ((y ^ α - x ^ α) / α) + b * ((y ^ (α - 1) - x ^ (α - 1)) / (α - 1)) ∧
    IntervalIntegrable f volume x y := by
  have hi1 : IntervalIntegrable (fun γ ↦ γ ^ (α - 1)) volume x y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi2 : IntervalIntegrable (fun γ ↦ γ ^ (α - 2)) volume x y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have heq : Set.EqOn f (fun γ ↦ a * γ ^ (α - 1) + b * γ ^ (α - 2)) (Set.uIoc x y) :=
    fun γ hγ ↦ by rw [Set.uIoc_of_le hxy] at hγ; exact hc γ hγ.1 hγ.2
  refine ⟨?_, ((hi1.const_mul a).add (hi2.const_mul b)).congr heq.symm⟩
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun γ hγ ↦ heq hγ),
    intervalIntegral.integral_add (hi1.const_mul a) (hi2.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    show α - 1 + 1 = α by ring, show α - 2 + 1 = α - 1 by ring]
/-- Closed-form evaluation of the weighted envelope integral to `Δ * reversePinskerConst α u v`. -/
theorem integral_reversePinskerEnvelopeBounds_eq {α Δ v u : ℝ} (hα : 1 < α) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hu1 : 1 ≤ u) :
    α * (α - 1) * ∫ γ in v..u, reversePinskerEnvelopeBounds Δ v u γ * γ ^ (α - 2) =
      Δ * reversePinskerConst α u v := by
  have hα₀ : 0 < α := zero_lt_one.trans hα; have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hpow {γ : ℝ} (hγ : 0 < γ) : γ * γ ^ (α - 2) = γ ^ (α - 1) := by
    nth_rw 1 [← Real.rpow_one γ]; rw [← Real.rpow_add hγ]; congr 1; ring
  have hleft : α * (α - 1) *
      (∫ γ in v..(1 : ℝ), reversePinskerEnvelopeBounds Δ v u γ * γ ^ (α - 2)) =
      Δ * (α - reversePinskerSlope α v) ∧ IntervalIntegrable
      (fun γ ↦ reversePinskerEnvelopeBounds Δ v u γ * γ ^ (α - 2)) volume v 1 := by
    rcases eq_or_lt_of_le hv1 with rfl | hv_lt
    · simp [reversePinskerSlope_one]
    · obtain ⟨hval, hint⟩ := integral_lin_rpow (a := Δ / (1 - v)) (b := -(Δ * v / (1 - v))) hα hv1
        (f := fun γ ↦ reversePinskerEnvelopeBounds Δ v u γ * γ ^ (α - 2)) fun γ h1 h2 ↦ by
          rw [reversePinskerEnvelopeBounds_def, ite_eq_left_iff.mpr fun h ↦
            (h ⟨h1, h2, hv0.trans_lt h1⟩).elim, ← hpow (hv0.trans_lt h1)]; ring
      have hvv : v * v ^ (α - 1) = v ^ α :=
        (Real.rpow_one_add' hv0 (by linarith)).symm.trans (by congr 1; ring)
      refine ⟨?_, hint⟩; rw [hval, Real.one_rpow, Real.one_rpow,
        reversePinskerSlope_of_ne_one α hv_lt.ne, show -(Δ * v / (1 - v)) *
          ((1 - v ^ (α - 1)) / (α - 1)) = -(Δ / (1 - v)) * ((v - v ^ α) / (α - 1)) by
          rw [← hvv]; ring]
      field_simp [hα₀.ne', hα_sub.ne', sub_ne_zero.mpr hv_lt.ne, (sub_pos.mpr hv_lt).ne']; ring
  have hright : α * (α - 1) *
      (∫ γ in (1 : ℝ)..u, reversePinskerEnvelopeBounds Δ v u γ * γ ^ (α - 2)) =
      Δ * (reversePinskerSlope α u - α) ∧ IntervalIntegrable
      (fun γ ↦ reversePinskerEnvelopeBounds Δ v u γ * γ ^ (α - 2)) volume 1 u := by
    rcases eq_or_lt_of_le hu1 with rfl | hu_lt
    · simp [reversePinskerSlope_one]
    · obtain ⟨hval, hint⟩ := integral_lin_rpow (a := -(Δ / (u - 1))) (b := Δ * u / (u - 1)) hα hu1
        (f := fun γ ↦ reversePinskerEnvelopeBounds Δ v u γ * γ ^ (α - 2)) fun γ h1 h2 ↦ by
          rw [reversePinskerEnvelopeBounds_def,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 (not_le.mpr h1)]
          rcases eq_or_lt_of_le h2 with rfl | hγu
          · rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl γ h.2).elim, zero_mul,
              ← hpow (zero_lt_one.trans h1)]; ring
          · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨h1, hγu⟩).elim,
              ← hpow (zero_lt_one.trans h1)]; ring
      have huu : u * u ^ (α - 1) = u ^ α :=
        (Real.rpow_one_add' (zero_le_one.trans hu1) (by linarith)).symm.trans (by congr 1; ring)
      refine ⟨?_, hint⟩; rw [hval, Real.one_rpow, Real.one_rpow,
        reversePinskerSlope_of_ne_one α hu_lt.ne', show (Δ * u / (u - 1)) *
          ((u ^ (α - 1) - 1) / (α - 1)) = (Δ / (u - 1)) * ((u ^ α - u) / (α - 1)) by
          rw [← huu]; ring]
      field_simp [hα₀.ne', hα_sub.ne', (sub_pos.mpr hu_lt).ne']; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft.2 hright.2, mul_add,
    hleft.1, hright.1, reversePinskerConst_def]; ring

/-- Envelope integral upper bound on `fAlphaDiv` under `v * Q(x) ≤ P(x) ≤ u * Q(x)`. -/
theorem fAlphaDiv_toReal_le_integral_reversePinskerEnvelopeBounds {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) (P Q : PMF X)
    {v u : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hu1 : 1 ≤ u)
    (hv : ∀ x : X, v * (Q x).toReal ≤ (P x).toReal)
    (hu : ∀ x : X, (P x).toReal ≤ u * (Q x).toReal) :
    (fAlphaDiv α P.toMeasure Q.toMeasure).toReal ≤ α * (α - 1) *
      ∫ γ in v..u, reversePinskerEnvelopeBounds (paperTV P.toMeasure Q.toMeasure) v u γ *
        γ ^ (α - 2) := by
  rw [integral_reversePinskerEnvelopeBounds_eq hα hv0 hv1 hu1, paperTV_def]
  exact fAlphaDiv_toReal_le_tv_mul_reversePinsker hα P Q hv0 hv1 hu1 hv hu
/-- Credal-family reverse Pinsker inequality (`ℝ≥0∞`-valued) in terms of `paperTV`. -/
theorem fAlphaDiv_le_paperTV_mul_reversePinsker_credal {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) {Pset : Set (PMF X)}
    (hbdd : BddAbove (probRatioSet Pset)) (hpos : ∀ Q ∈ Pset, ∀ x : X, 0 < (Q x).toReal)
    {P Q : PMF X} (hP : P ∈ Pset) (hQ : Q ∈ Pset) :
    fAlphaDiv α P.toMeasure Q.toMeasure ≤ ENNReal.ofReal (paperTV P.toMeasure Q.toMeasure *
      reversePinskerConst α (probRatioMax Pset) (probRatioMin Pset)) := by
  rw [paperTV_def]; exact fAlphaDiv_le_tv_mul_reversePinsker_of_mem hα hbdd hpos hP hQ
/-- Real-valued credal-family reverse Pinsker inequality for $f_\alpha$-divergence. -/
theorem fAlphaDiv_toReal_le_paperTV_mul_reversePinsker_credal {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) {Pset : Set (PMF X)}
    (hbdd : BddAbove (probRatioSet Pset)) (hpos : ∀ Q ∈ Pset, ∀ x : X, 0 < (Q x).toReal)
    {P Q : PMF X} (hP : P ∈ Pset) (hQ : Q ∈ Pset) :
    (fAlphaDiv α P.toMeasure Q.toMeasure).toReal ≤ paperTV P.toMeasure Q.toMeasure *
      reversePinskerConst α (probRatioMax Pset) (probRatioMin Pset) := by
  rw [paperTV_def]; exact fAlphaDiv_toReal_le_tv_mul_reversePinsker hα P Q (probRatioMin_nonneg _)
    (probRatioMin_le_one ⟨P, hP⟩) (one_le_probRatioMax ⟨P, hP⟩ hbdd hpos)
    (fun x ↦ probRatioMin_mul_le_of_mem hP hQ x)
    (fun x ↦ le_probRatioMax_mul_of_mem hbdd hP hQ (hpos Q hQ x))

end ReversePinsker

section RenyiAndMaxDiv

/-- Rényi reverse Pinsker upper bound in terms of `paperTV`. -/
theorem renyiDiv_ofReal_le_paperTV_reversePinsker {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) (P Q : PMF X) {v u : ℝ} (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hu1 : 1 ≤ u) (hv : ∀ x : X, v * (Q x).toReal ≤ (P x).toReal)
    (hu : ∀ x : X, (P x).toReal ≤ u * (Q x).toReal) :
    renyiDiv (ENNReal.ofReal α) P.toMeasure Q.toMeasure ≤ ENNReal.ofReal
      ((α - 1)⁻¹ * Real.log (paperTV P.toMeasure Q.toMeasure * reversePinskerConst α u v + 1)) := by
  rw [paperTV_def]; exact renyiDiv_ofReal_le_reversePinsker hα P Q hv0 hv1 hu1 hv hu
/-- Asymptotic $\alpha \to \infty$ tightness of the Rényi reverse Pinsker bound to `Real.log u`. -/
theorem tendsto_renyiReversePinskerBound_atTop {u v Δ : ℝ} (hu : 1 < u) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hΔ : 0 < Δ) :
    Tendsto (fun α : ℝ ↦ (α - 1)⁻¹ * Real.log (Δ * reversePinskerConst α u v + 1))
      atTop (𝓝 (Real.log u)) := tendsto_reversePinsker_renyiBound_atTop hu hv0 hv1 hΔ
/-- Credal max-divergence upper bound `maxDiv P.toMeasure Q.toMeasure ≤ ofReal (log Γ_max)`. -/
theorem maxDiv_le_log_probRatioMax {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {Pset : Set (PMF X)} (hbdd : BddAbove (probRatioSet Pset))
    (hpos : ∀ Q ∈ Pset, ∀ x : X, 0 < (Q x).toReal) {P Q : PMF X} (hP : P ∈ Pset) (hQ : Q ∈ Pset) :
    maxDiv P.toMeasure Q.toMeasure ≤ ENNReal.ofReal (Real.log (probRatioMax Pset)) :=
  maxDiv_le_log_of_le_mul P Q fun x ↦ le_probRatioMax_mul_of_mem hbdd hP hQ (hpos Q hQ x)
/-- Worst-case max-divergence identity $\sup_{P, Q \in \mathcal{P}} D_\infty(P \Vert Q) =
\log \Gamma_{\max}$ on a finite nonempty strictly positive credal family. -/
theorem iSup_maxDiv_eq_log_probRatioMax {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {Pset : Set (PMF X)} (hfin : Pset.Finite) (hne : Pset.Nonempty)
    (hpos : ∀ Q ∈ Pset, ∀ x : X, 0 < (Q x).toReal) :
    (⨆ P ∈ Pset, ⨆ Q ∈ Pset, maxDiv P.toMeasure Q.toMeasure) =
      ENNReal.ofReal (Real.log (probRatioMax Pset)) := by
  have hbdd := bddAbove_probRatioSet_of_finite hfin hpos
  set M : ℝ≥0∞ := ⨆ P ∈ Pset, ⨆ Q ∈ Pset, maxDiv P.toMeasure Q.toMeasure
  have hM_le : M ≤ ENNReal.ofReal (Real.log (probRatioMax Pset)) :=
    iSup₂_le fun P hP ↦ iSup₂_le fun Q hQ ↦ maxDiv_le_log_probRatioMax hbdd hpos hP hQ
  refine le_antisymm hM_le ?_
  have hset_fin : (probRatioSet Pset).Finite :=
    ((hfin.prod (hfin.prod (Set.finite_univ (α := X)))).image
      (fun z : PMF X × PMF X × X ↦ (z.1 z.2.2).toReal / (z.2.1 z.2.2).toReal)).subset fun r hr ↦ by
      obtain ⟨P, hP, Q, hQ, x, rfl⟩ := (mem_probRatioSet_iff Pset r).1 hr
      exact ⟨(P, Q, x), ⟨hP, hQ, Set.mem_univ x⟩, rfl⟩
  obtain ⟨P₀, hP₀, Q₀, hQ₀, x₀, hx₀⟩ := (mem_probRatioSet_iff Pset _).1
    (probRatioMax_def Pset ▸ (probRatioSet_nonempty hne).csSup_mem hset_fin)
  have hM_top : M ≠ ⊤ := (hM_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hpair_le : maxDiv P₀.toMeasure Q₀.toMeasure ≤ ENNReal.ofReal M.toReal := by
    rw [ENNReal.ofReal_toReal hM_top]; exact le_iSup₂_of_le P₀ hP₀ (le_iSup₂_of_le Q₀ hQ₀ le_rfl)
  have hdom := (maxDiv_le_ofReal_iff ENNReal.toReal_nonneg).1 hpair_le {x₀}
  rw [PMF.toMeasure_apply_singleton P₀ x₀ (measurableSet_singleton x₀), _root_.smul_apply,
    smul_eq_mul, PMF.toMeasure_apply_singleton Q₀ x₀ (measurableSet_singleton x₀)] at hdom
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Q₀.apply_ne_top x₀)) hdom
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
  exact (ENNReal.ofReal_le_ofReal ((Real.log_le_log
    (zero_lt_one.trans_le (one_le_probRatioMax hne hbdd hpos))
    (hx₀ ▸ (div_le_iff₀ (hpos Q₀ hQ₀ x₀)).2 htr)).trans_eq
    (Real.log_exp M.toReal))).trans_eq (ENNReal.ofReal_toReal hM_top)
/-- Sason–Verdú one-sided reverse Pinsker inequality at $\Gamma_{\min} = 0$ in `paperTV`. -/
theorem fAlphaDiv_le_paperTV_mul_sasonVerdu {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) (P Q : PMF X) {u : ℝ} (hu1 : 1 < u)
    (hu : ∀ x : X, (P x).toReal ≤ u * (Q x).toReal) : fAlphaDiv α P.toMeasure Q.toMeasure ≤
      ENNReal.ofReal (paperTV P.toMeasure Q.toMeasure * ((u ^ α - u) / (u - 1))) := by
  rw [paperTV_def]; exact fAlphaDiv_le_tv_mul_sasonVerdu hα P Q hu1 hu

end RenyiAndMaxDiv

section PinskerAndJointRange

private lemma paperTV_lt_one_of_ac {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) : paperTV μ ν < 1 := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have htv : paperTV μ ν = ν.real s - μ.real s := by
    rw [paperTV_def, hs.tvDist_eq, measureReal_compl hs.measurableSet,
      measureReal_compl hs.measurableSet, probReal_univ, probReal_univ]; ring
  refine lt_of_le_of_ne (paperTV_le_one μ ν) fun h1 ↦ ?_
  have hνs_le : ν.real s ≤ 1 := (measureReal_mono (subset_univ s)).trans_eq probReal_univ
  have hνsc0 : ν.real sᶜ = 0 := by
    rw [measureReal_compl hs.measurableSet, probReal_univ]
    linarith [measureReal_nonneg (μ := μ) (s := s)]
  have hμsc0 : μ.real sᶜ = 0 := by
    simp [Measure.real, hμν (((ENNReal.toReal_eq_zero_iff (ν sᶜ)).mp hνsc0).resolve_right
      (measure_ne_top ν sᶜ))]
  have huniv := measureReal_add_measureReal_compl (μ := μ) hs.measurableSet
  rw [probReal_univ] at huniv; linarith

/-- Generalized three-regime Pinsker inequality for $f_\alpha$-divergence (`1 < α`). -/
theorem fAlphaPinskerLower_paperTV_le_fAlphaDiv {X : Type*} [MeasurableSpace X] {α : ℝ}
    (hα : 1 < α) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    fAlphaPinskerLower α (paperTV P Q) ≤ fAlphaDiv α P Q := by
  rw [paperTV_def]; exact fAlphaPinskerLower_le_fAlphaDiv hα P Q
/-- Real-valued three-regime $f_\alpha$-Pinsker inequality when `fAlphaDiv α P Q ≠ ⊤`. -/
theorem fAlphaPinskerLowerReal_paperTV_le_fAlphaDiv_toReal {X : Type*} [MeasurableSpace X] {α : ℝ}
    (hα : 1 < α) {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : fAlphaDiv α P Q ≠ ⊤) :
    fAlphaPinskerLowerReal α (paperTV P Q) ≤ (fAlphaDiv α P Q).toReal := by
  rw [paperTV_def]; exact fAlphaPinskerLowerReal_le_fAlphaDiv_toReal hα hfin
/-- Symmetric three-regime $f_\alpha$-Pinsker lower bound under `P ≪ Q` and `Q ≪ P`. -/
theorem fAlphaPinskerLowerReal_paperTV_le_fAlphaDiv_of_mutuallyAC {X : Type*} [MeasurableSpace X]
    {α : ℝ} (hα : 1 < α) {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    paperTV P Q < 1 ∧ ENNReal.ofReal (fAlphaPinskerLowerReal α (paperTV P Q)) ≤ fAlphaDiv α P Q ∧
      ENNReal.ofReal (fAlphaPinskerLowerReal α (paperTV P Q)) ≤ fAlphaDiv α Q P := by
  have h1 := fAlphaPinskerLower_paperTV_le_fAlphaDiv hα P Q
  have h2 := fAlphaPinskerLower_paperTV_le_fAlphaDiv hα Q P
  rw [fAlphaPinskerLower_of_lt_one α (paperTV_lt_one_of_ac hPQ)] at h1
  rw [fAlphaPinskerLower_of_lt_one α (paperTV_lt_one_of_ac hQP), paperTV_comm Q P] at h2
  exact ⟨paperTV_lt_one_of_ac hPQ, h1, h2⟩

/-- Binary $f_\alpha$-divergence $d_{f_\alpha}(p \Vert q)$. -/
@[nolint defsWithUnderscore]
noncomputable def binaryFAlphaDiv (α p q : ℝ) : ℝ :=
  p ^ α / q ^ (α - 1) + (1 - p) ^ α / (1 - q) ^ (α - 1) - 1
/-- Definitional unfolding of `binaryFAlphaDiv`. -/
theorem binaryFAlphaDiv_def (α p q : ℝ) :
    binaryFAlphaDiv α p q = p ^ α / q ^ (α - 1) + (1 - p) ^ α / (1 - q) ^ (α - 1) - 1 := by rfl
/-- Order-`1` vanishing `binaryFAlphaDiv 1 p q = 0`. -/
@[simp, grind =] theorem binaryFAlphaDiv_one_left (p q : ℝ) : binaryFAlphaDiv 1 p q = 0 := by
  rw [binaryFAlphaDiv_def, sub_self, Real.rpow_zero, Real.rpow_zero, Real.rpow_one, Real.rpow_one]
  ring
/-- Complement symmetry `binaryFAlphaDiv α (1 - p) (1 - q) = binaryFAlphaDiv α p q`. -/
theorem binaryFAlphaDiv_one_sub (α p q : ℝ) :
    binaryFAlphaDiv α (1 - p) (1 - q) = binaryFAlphaDiv α p q := by
  rw [binaryFAlphaDiv_def, binaryFAlphaDiv_def, sub_sub_cancel, sub_sub_cancel, add_comm]
/-- Binary joint-range slice function $\psi_\alpha(p, t)$. -/
@[nolint defsWithUnderscore]
noncomputable def binaryJointPsi (α p t : ℝ) : ℝ :=
  p ^ α / (p + t) ^ (α - 1) + (1 - p) ^ α / (1 - p - t) ^ (α - 1) - 1
/-- Definitional unfolding of `binaryJointPsi`. -/
theorem binaryJointPsi_def (α p t : ℝ) : binaryJointPsi α p t =
    p ^ α / (p + t) ^ (α - 1) + (1 - p) ^ α / (1 - p - t) ^ (α - 1) - 1 := by rfl
/-- Identification `binaryJointPsi α p t = binaryFAlphaDiv α p (p + t)`. -/
theorem binaryJointPsi_eq_binaryFAlphaDiv (α p t : ℝ) :
    binaryJointPsi α p t = binaryFAlphaDiv α p (p + t) := by
  rw [binaryJointPsi_def, binaryFAlphaDiv_def, sub_add_eq_sub_sub]
/-- Order-`1` vanishing `binaryJointPsi 1 p t = 0`. -/
@[simp, grind =] theorem binaryJointPsi_one_left (p t : ℝ) : binaryJointPsi 1 p t = 0 := by
  rw [binaryJointPsi_eq_binaryFAlphaDiv, binaryFAlphaDiv_one_left]
/-- Boundary evaluation `binaryJointPsi α 0 t = (1 - t) ^ (1 - α) - 1` (`0 < α`, `t < 1`). -/
theorem binaryJointPsi_zero_p {α t : ℝ} (hα : 0 < α) (ht : t < 1) :
    binaryJointPsi α 0 t = (1 - t) ^ (1 - α) - 1 := by
  rw [binaryJointPsi_def, Real.zero_rpow hα.ne', zero_div, zero_add, sub_zero, Real.one_rpow,
    one_div, ← Real.rpow_neg (sub_pos.mpr ht).le, neg_sub]
/-- Reduction of `{d_{f_α}(p ‖ q) | p, q ∈ (0, 1), |p - q| = t}` to the image of `(0, 1 - t)`. -/
theorem binaryFAlphaDiv_image_eq_binaryJointPsi_range (α : ℝ) {t : ℝ} (ht₀ : 0 ≤ t) :
    {d : ℝ | ∃ p ∈ Set.Ioo (0 : ℝ) 1, ∃ q ∈ Set.Ioo (0 : ℝ) 1,
      |p - q| = t ∧ d = binaryFAlphaDiv α p q} =
      (fun p ↦ binaryJointPsi α p t) '' Set.Ioo 0 (1 - t) := by
  ext d; constructor
  · rintro ⟨p, hp, q, hq, habs, rfl⟩; rcases le_or_gt p q with hpq | hqp
    · rw [abs_of_nonpos (sub_nonpos.mpr hpq)] at habs; refine ⟨p, ⟨hp.1, by linarith [hq.2]⟩, ?_⟩
      dsimp only; rw [show q = p + t by linarith, binaryJointPsi_eq_binaryFAlphaDiv]
    · rw [abs_of_pos (sub_pos.mpr hqp)] at habs
      refine ⟨1 - p, ⟨sub_pos.mpr hp.2, by linarith [hq.1]⟩, ?_⟩
      dsimp only; rw [binaryJointPsi_eq_binaryFAlphaDiv, show 1 - p + t = 1 - q by linarith,
        binaryFAlphaDiv_one_sub]
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, ⟨hp.1, by linarith [hp.2]⟩, p + t, ⟨by linarith [hp.1], by linarith [hp.2]⟩,
      by rw [show p - (p + t) = -t by ring, abs_neg, abs_of_nonneg ht₀],
      binaryJointPsi_eq_binaryFAlphaDiv α p t⟩

private lemma rpow_one_split {z : ℝ} (hz : 0 < z) (a b : ℝ) (h : a = 1 + b) :
    z ^ a = z * z ^ b := by rw [h, Real.rpow_add hz, Real.rpow_one]
private lemma hasDerivAt_rpow_div_shift {α c x : ℝ} (hx : 0 < x) (hxc : 0 < x + c) :
    HasDerivAt (fun v : ℝ ↦ v ^ α / (v + c) ^ (α - 1))
      ((α * c + x) * (x ^ (α - 1) / (x + c) ^ α)) x := by
  have hd_num : HasDerivAt (fun v : ℝ ↦ v ^ α) (α * x ^ (α - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  have hd_den : HasDerivAt (fun v : ℝ ↦ (v + c) ^ (α - 1)) ((α - 1) * (x + c) ^ (α - 2)) x :=
    (((hasDerivAt_id x).add_const c).rpow_const (p := α - 1) (Or.inl hxc.ne')).congr_deriv
      (by simp only [id_eq, show α - 1 - 1 = α - 2 by ring]; ring)
  refine (hd_num.fun_div hd_den (Real.rpow_pos_of_pos hxc _).ne').congr_deriv ?_
  have h1 := rpow_one_split hx α (α - 1) (by ring)
  have h2 := rpow_one_split hxc (α - 1) (α - 2) (by ring)
  have h3 : (x + c) ^ α = (x + c) ^ 2 * (x + c) ^ (α - 2) := by
    nth_rw 1 [show α = 2 + (α - 2) by ring, Real.rpow_add hxc, Real.rpow_two]
  rw [h1, h2, h3]; field_simp [(Real.rpow_pos_of_pos hxc _).ne', hxc.ne']; ring
private lemma hasDerivAt_deriv_rpow_div_shift {α c x : ℝ} (hx : 0 < x) (hxc : 0 < x + c) :
    HasDerivAt (fun v : ℝ ↦ (α * c + v) * (v ^ (α - 1) / (v + c) ^ α))
      ((α - 1) * α * c ^ 2 * (x ^ (α - 2) / (x + c) ^ (α + 1))) x := by
  have hd_lin : HasDerivAt (fun v : ℝ ↦ α * c + v) 1 x := by
    simpa using (hasDerivAt_const x (α * c)).fun_add (hasDerivAt_id x)
  have hd_pow : HasDerivAt (fun v : ℝ ↦ v ^ (α - 1)) ((α - 1) * x ^ (α - 2)) x :=
    ((hasDerivAt_id x).rpow_const (p := α - 1) (Or.inl hx.ne')).congr_deriv
      (by simp only [id_eq, show α - 1 - 1 = α - 2 by ring]; ring)
  have hd_den : HasDerivAt (fun v : ℝ ↦ (v + c) ^ α) (α * (x + c) ^ (α - 1)) x :=
    (((hasDerivAt_id x).add_const c).rpow_const (p := α) (Or.inl hxc.ne')).congr_deriv
      (by simp only [id_eq]; ring)
  rw [show (fun v : ℝ ↦ (α * c + v) * (v ^ (α - 1) / (v + c) ^ α)) =
    fun v : ℝ ↦ ((α * c + v) * v ^ (α - 1)) / (v + c) ^ α by ext v; ring]
  refine ((hd_lin.fun_mul hd_pow).fun_div hd_den (Real.rpow_pos_of_pos hxc _).ne').congr_deriv ?_
  have h1 := rpow_one_split hx (α - 1) (α - 2) (by ring)
  have h2 := rpow_one_split hxc α (α - 1) (by ring)
  have h3 : ((x + c) ^ α) ^ 2 = (x + c) ^ (α + 1) * (x + c) ^ (α - 1) := by
    rw [← Real.rpow_natCast ((x + c) ^ α) 2, ← Real.rpow_mul hxc.le, ← Real.rpow_add hxc]
    congr 1; push_cast; ring
  rw [h1, h3]; nth_rw 1 [h2]; field_simp [(Real.rpow_pos_of_pos hxc _).ne', hxc.ne']; ring

/-- Exact first partial derivative of `binaryJointPsi` with respect to `p` on `(0, 1 - t)`. -/
theorem hasDerivAt_binaryJointPsi (α : ℝ) {p t : ℝ} (ht₀ : 0 ≤ t) (hp : p ∈ Set.Ioo 0 (1 - t)) :
    HasDerivAt (fun u : ℝ ↦ binaryJointPsi α u t)
      ((α * t + p) * (p ^ (α - 1) / (p + t) ^ α + (1 - p) ^ (α - 1) / (1 - p - t) ^ α) -
        (1 - p) ^ (α - 1) / (1 - p - t) ^ α) p := by
  have hd1 := hasDerivAt_rpow_div_shift (α := α) (c := t) hp.1 (by linarith [hp.1])
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have hd2_raw := (hasDerivAt_rpow_div_shift (α := α) (c := -t) (x := 1 - p)
    (by linarith [hp.2]) (by linarith [hp.2])).comp p hsub
  have hd2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ α / (1 - u - t) ^ (α - 1))
      ((α * t + p - 1) * ((1 - p) ^ (α - 1) / (1 - p - t) ^ α)) p := by
    have hfn : ((fun v : ℝ ↦ v ^ α / (v + -t) ^ (α - 1)) ∘ HSub.hSub 1) =
        fun u : ℝ ↦ (1 - u) ^ α / (1 - u - t) ^ (α - 1) := by
      ext u; dsimp [Function.comp]; rw [sub_eq_add_neg (1 - u) t]
    rw [hfn] at hd2_raw; exact hd2_raw.congr_deriv (by rw [← sub_eq_add_neg (1 - p) t]; ring)
  rw [show (fun u : ℝ ↦ binaryJointPsi α u t) = fun u : ℝ ↦
    u ^ α / (u + t) ^ (α - 1) + (1 - u) ^ α / (1 - u - t) ^ (α - 1) - 1 by
    ext u; rw [binaryJointPsi_def]]
  exact ((hd1.fun_add hd2).sub_const 1).congr_deriv (by ring)
/-- Exact second partial derivative of `binaryJointPsi` with respect to `p` on `(0, 1 - t)`. -/
theorem hasDerivAt_deriv_binaryJointPsi (α : ℝ) {p t : ℝ} (ht₀ : 0 ≤ t)
    (hp : p ∈ Set.Ioo 0 (1 - t)) :
    HasDerivAt (deriv fun u : ℝ ↦ binaryJointPsi α u t) ((α - 1) * α * t ^ 2 *
      (p ^ (α - 2) / (p + t) ^ (α + 1) + (1 - p) ^ (α - 2) / (1 - p - t) ^ (α + 1))) p := by
  let f' : ℝ → ℝ := fun u ↦
    (α * t + u) * (u ^ (α - 1) / (u + t) ^ α + (1 - u) ^ (α - 1) / (1 - u - t) ^ α) -
      (1 - u) ^ (α - 1) / (1 - u - t) ^ α
  have hev : (deriv fun u : ℝ ↦ binaryJointPsi α u t) =ᶠ[𝓝 p] f' := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with u hu
    exact (hasDerivAt_binaryJointPsi α ht₀ hu).deriv
  have hd1 := hasDerivAt_deriv_rpow_div_shift (α := α) (c := t) hp.1 (by linarith [hp.1])
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have hd2_raw := ((hasDerivAt_deriv_rpow_div_shift (α := α) (c := -t) (x := 1 - p)
    (by linarith [hp.2]) (by linarith [hp.2])).comp p hsub).neg
  have hf'_eq : f' = fun u ↦ (α * t + u) * (u ^ (α - 1) / (u + t) ^ α) +
      (-((fun v : ℝ ↦ (α * -t + v) * (v ^ (α - 1) / (v + -t) ^ α)) ∘ fun u : ℝ ↦ 1 - u)) u := by
    ext u; dsimp [f', Function.comp]; rw [← sub_eq_add_neg (1 - u) t]; ring
  have hdf' : HasDerivAt f' ((α - 1) * α * t ^ 2 *
      (p ^ (α - 2) / (p + t) ^ (α + 1) + (1 - p) ^ (α - 2) / (1 - p - t) ^ (α + 1))) p := by
    rw [hf'_eq]; exact (hd1.fun_add hd2_raw).congr_deriv (by rw [← sub_eq_add_neg (1 - p) t]; ring)
  exact hdf'.congr_of_eventuallyEq hev

private lemma contWithin_rpow_div (f g : ℝ → ℝ) (s : Set ℝ) (p r q : ℝ)
    (hf : ContinuousWithinAt f s p) (hfr : f p ≠ 0 ∨ 0 ≤ r) (hg : ContinuousAt g p)
    (hgp : 0 < g p) : ContinuousWithinAt (fun u ↦ f u ^ r / g u ^ q) s p :=
  (hf.rpow_const hfr).div (hg.rpow_const (Or.inl hgp.ne')).continuousWithinAt
    (Real.rpow_pos_of_pos hgp q).ne'
private lemma continuousOn_binaryJointPsi {α t : ℝ} (hα : 1 < α) (ht_pos : 0 < t) :
    ContinuousOn (fun p : ℝ ↦ binaryJointPsi α p t) (Set.Ico 0 (1 - t)) := fun p hp ↦
  ((contWithin_rpow_div (fun u ↦ u) (fun u ↦ u + t) _ p α (α - 1) continuousWithinAt_id
      (Or.inr (zero_lt_one.trans hα).le) (continuousAt_id.add continuousAt_const)
      (by linarith [hp.1])).add
    (contWithin_rpow_div (fun u ↦ 1 - u) (fun u ↦ 1 - u - t) _ p α (α - 1)
      (continuousWithinAt_const.sub continuousWithinAt_id) (Or.inl (by linarith [hp.2]))
      ((continuousAt_const.sub continuousAt_id).sub continuousAt_const)
      (by linarith [hp.2]))).sub continuousWithinAt_const
/-- Convexity of `p ↦ binaryJointPsi α p t` on `Set.Ico 0 (1 - t)` (`1 < α`, `0 ≤ t`). -/
theorem convexOn_binaryJointPsi {α t : ℝ} (hα : 1 < α) (ht₀ : 0 ≤ t) :
    ConvexOn ℝ (Set.Ico 0 (1 - t)) (fun p ↦ binaryJointPsi α p t) := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
  · refine (convexOn_const (0 : ℝ) (convex_Ico 0 (1 - 0))).congr fun p hp ↦ ?_
    rw [sub_zero] at hp; rw [binaryJointPsi_def, add_zero, sub_zero]
    rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
    · rw [Real.zero_rpow (zero_lt_one.trans hα).ne', zero_div, sub_zero, Real.one_rpow,
        Real.one_rpow, div_one, zero_add, sub_self]
    · rw [← Real.rpow_sub hp_pos, ← Real.rpow_sub (sub_pos.mpr hp.2),
        show α - (α - 1) = 1 by ring, Real.rpow_one, Real.rpow_one]; ring
  · refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ico 0 (1 - t))
      (continuousOn_binaryJointPsi hα ht_pos) (f' := deriv fun u : ℝ ↦ binaryJointPsi α u t)
      (f'' := deriv (deriv fun u : ℝ ↦ binaryJointPsi α u t))
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · rw [interior_Ico] at hp
      exact (hasDerivAt_binaryJointPsi α ht_pos.le hp).differentiableAt.hasDerivAt.hasDerivWithinAt
    · rw [interior_Ico] at hp; exact (hasDerivAt_deriv_binaryJointPsi α ht_pos.le
        hp).differentiableAt.hasDerivAt.hasDerivWithinAt
    · rw [interior_Ico] at hp; rw [(hasDerivAt_deriv_binaryJointPsi α ht_pos.le hp).deriv]
      have hα₀ : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α - 1 := sub_pos.mpr hα
      have hpt : 0 < p + t := by linarith [hp.1]
      have h1p : 0 < 1 - p := by linarith [hp.2]
      have h1pt : 0 < 1 - p - t := by linarith [hp.2]
      have hp0 := hp.1; positivity

/-- First-regime derivative lower bound (`1 / α ≤ t`) and strict positivity away from `(1/α, 0)`. -/
theorem deriv_binaryJointPsi_ge_of_one_div_le {α t : ℝ} (hα : 1 < α) (ht_lo : 1 / α ≤ t) :
    (∀ p ∈ Set.Ioo 0 (1 - t), (α * t + p - 1) * ((1 - p) ^ (α - 1) / (1 - p - t) ^ α) ≤
      deriv (fun u ↦ binaryJointPsi α u t) p) ∧
    (∀ p ∈ Set.Ico 0 (1 - t), 0 ≤ (α * t + p - 1) * ((1 - p) ^ (α - 1) / (1 - p - t) ^ α) ∧
      ((t, p) ≠ (1 / α, 0) ↔ 0 < (α * t + p - 1) * ((1 - p) ^ (α - 1) / (1 - p - t) ^ α))) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα; have ht₀ : 0 ≤ t := (div_pos one_pos hα₀).le.trans ht_lo
  have hmul : 1 ≤ α * t := (div_le_iff₀' hα₀).mp ht_lo; refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [(hasDerivAt_binaryJointPsi α ht₀ hp).deriv]
    have hp0 := hp.1; have hpt : 0 < p + t := by linarith
    have hfirst : 0 ≤ (α * t + p) * (p ^ (α - 1) / (p + t) ^ α) := by positivity
    linarith
  · have h1p : 0 < 1 - p := by linarith [hp.2]
    have h1pt : 0 < 1 - p - t := by linarith [hp.2]
    have hfrac_pos : 0 < (1 - p) ^ (α - 1) / (1 - p - t) ^ α := by positivity
    have hlin_nn : 0 ≤ α * t + p - 1 := by linarith [hp.1]
    refine ⟨mul_nonneg hlin_nn hfrac_pos.le, ?_⟩; rw [mul_pos_iff_of_pos_right hfrac_pos]
    refine ⟨fun hne ↦ lt_of_le_of_ne hlin_nn fun h0 ↦ hne ?_, ?_⟩
    · have hp0 : p = 0 := by linarith [hp.1]
      have hαt : α * t = 1 := by linarith
      exact Prod.ext (by field_simp [hα₀.ne'] at hαt ⊢; linarith) hp0
    · rintro hpos hpair; injection hpair with ht_eq hp_eq; subst ht_eq hp_eq
      rw [mul_one_div_cancel hα₀.ne'] at hpos; linarith
/-- First-regime minimization (`1 / α ≤ t < 1`): `binaryJointPsi α · t` is strictly increasing on
`Set.Ico 0 (1 - t)` and minimized at `p = 0` with value `(1 - t) ^ (1 - α) - 1`. -/
theorem binaryJointPsi_ge_at_zero_of_one_div_le {α t : ℝ} (hα : 1 < α) (ht_lo : 1 / α ≤ t)
    (ht_hi : t < 1) : StrictMonoOn (fun p ↦ binaryJointPsi α p t) (Set.Ico 0 (1 - t)) ∧
      ∀ p ∈ Set.Ico 0 (1 - t), (1 - t) ^ (1 - α) - 1 ≤ binaryJointPsi α p t := by
  have hα₀ : 0 < α := zero_lt_one.trans hα; have ht_pos := (div_pos one_pos hα₀).trans_le ht_lo
  obtain ⟨hderiv_ge, hpos_iff⟩ := deriv_binaryJointPsi_ge_of_one_div_le hα ht_lo
  have hstrict : StrictMonoOn (fun p ↦ binaryJointPsi α p t) (Set.Ico 0 (1 - t)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (1 - t))
      (continuousOn_binaryJointPsi hα ht_pos) fun p hp ↦ ?_
    rw [interior_Ico] at hp
    have hne : (t, p) ≠ (1 / α, 0) := fun h ↦ by injection h with _ hp0; exact hp.1.ne' hp0
    exact ((hpos_iff p ⟨hp.1.le, hp.2⟩).2.mp hne).trans_le (hderiv_ge p hp)
  refine ⟨hstrict, fun p hp ↦ ?_⟩; rw [← binaryJointPsi_zero_p hα₀ ht_hi]
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · exact le_rfl
  · exact (hstrict ⟨le_rfl, sub_pos.mpr ht_hi⟩ hp hp_pos).le
/-- Second-regime Jensen and quadratic lower bounds (`2 ≤ α`, `0 < t`, `p ∈ [0, 1 - t)`). -/
theorem binaryJointPsi_ge_of_two_le {α p t : ℝ} (hα : 2 ≤ α) (ht_pos : 0 < t)
    (hp : p ∈ Set.Ico 0 (1 - t)) :
    (4 * t ^ 2 + 1) ^ (α - 1) - 1 ≤ (1 + t ^ 2 / ((p + t) * (1 - p - t))) ^ (α - 1) - 1 ∧
      (1 + t ^ 2 / ((p + t) * (1 - p - t))) ^ (α - 1) - 1 ≤ binaryJointPsi α p t := by
  have hα₀ : 0 < α := by linarith
  have hp₀ := hp.1; have hpt : 0 < p + t := by linarith
  have h1pt : 0 < 1 - p - t := by linarith [hp.2]
  have h1p : 0 < 1 - p := by linarith
  have hrew1 : p ^ α / (p + t) ^ (α - 1) = p * (p / (p + t)) ^ (α - 1) := by
    rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
    · simp [Real.zero_rpow hα₀.ne']
    · rw [Real.div_rpow hp_pos.le hpt.le, ← mul_div_assoc,
        ← Real.rpow_one_add' hp_pos.le (by linarith : 1 + (α - 1) ≠ 0), add_sub_cancel]
  have hrew2 : (1 - p) ^ α / (1 - p - t) ^ (α - 1) =
      (1 - p) * ((1 - p) / (1 - p - t)) ^ (α - 1) := by
    rw [Real.div_rpow h1p.le h1pt.le, ← mul_div_assoc,
      ← Real.rpow_one_add' h1p.le (by linarith : 1 + (α - 1) ≠ 0), add_sub_cancel]
  have hjensen := (convexOn_rpow (by linarith : 1 ≤ α - 1)).2
    (mem_Ici.mpr (div_nonneg hp₀ hpt.le)) (mem_Ici.mpr (div_nonneg h1p.le h1pt.le))
    hp₀ h1p.le (add_sub_cancel p 1)
  simp only [smul_eq_mul] at hjensen
  have hmean : p * (p / (p + t)) + (1 - p) * ((1 - p) / (1 - p - t)) =
      1 + t ^ 2 / ((p + t) * (1 - p - t)) := by field_simp [hpt.ne', h1pt.ne']; ring
  have hdiv : 4 * t ^ 2 ≤ t ^ 2 / ((p + t) * (1 - p - t)) := by
    rw [show 4 * t ^ 2 = t ^ 2 / (1 / 4) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (mul_pos hpt h1pt)
      (by nlinarith [sq_nonneg (p + t - 1 / 2)])
  have hrpow : (4 * t ^ 2 + 1) ^ (α - 1) ≤ (1 + t ^ 2 / ((p + t) * (1 - p - t))) ^ (α - 1) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  rw [binaryJointPsi_def, hrew1, hrew2]; rw [hmean] at hjensen; exact ⟨by linarith, by linarith⟩
/-- Third-regime Kullback–Leibler Pinsker and Rényi-monotonicity lower bound (`1 < α`). -/
theorem exp_paperTV_sq_sub_one_le_fAlphaDiv {X : Type*} [MeasurableSpace X] {α : ℝ} (hα : 1 < α)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (2 * paperTV μ ν ^ 2) ≤ renyiDiv (ENNReal.ofReal α) μ ν ∧
      ENNReal.ofReal (Real.exp (2 * (α - 1) * paperTV μ ν ^ 2) - 1) ≤ fAlphaDiv α μ ν := by
  have hmono : klDiv μ ν ≤ renyiDiv (ENNReal.ofReal α) μ ν := by
    rw [← renyiDiv_one μ ν]; exact renyiDiv_mono (ENNReal.one_le_ofReal.mpr hα.le)
  have hetv : etvDist μ ν ^ 2 = 2 * ENNReal.ofReal (2 * paperTV μ ν ^ 2) := by
    rw [← ofReal_tvDist, show tvDist μ ν = 2 * paperTV μ ν by rw [paperTV_def]; ring,
      ← ENNReal.ofReal_pow (mul_nonneg zero_le_two (paperTV_nonneg μ ν)),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
  have hrenyi_mul := TauCeti.etvDist_sq_le_two_mul_klDiv.trans
    (mul_le_mul_of_nonneg_left hmono zero_le)
  rw [hetv] at hrenyi_mul
  have hrenyi : ENNReal.ofReal (2 * paperTV μ ν ^ 2) ≤ renyiDiv (ENNReal.ofReal α) μ ν :=
    (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hrenyi_mul
  refine ⟨hrenyi, ?_⟩; by_cases hfin : fAlphaDiv α μ ν = ⊤
  · rw [hfin]; exact le_top
  · rw [renyiDiv_ofReal_eq_of_one_lt hα μ ν hfin] at hrenyi
    have hlog_nn : 0 ≤ (α - 1)⁻¹ * Real.log ((fAlphaDiv α μ ν).toReal + 1) :=
      mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hα).le)
        (Real.log_nonneg (by linarith [ENNReal.toReal_nonneg (a := fAlphaDiv α μ ν)]))
    have h := mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff hlog_nn).mp hrenyi)
      (sub_pos.mpr hα).le
    rw [mul_inv_cancel_left₀ (sub_pos.mpr hα).ne'] at h
    have hmul : 2 * (α - 1) * paperTV μ ν ^ 2 ≤ Real.log ((fAlphaDiv α μ ν).toReal + 1) := by
      linarith
    have hpos : 0 < (fAlphaDiv α μ ν).toReal + 1 := by
      linarith [ENNReal.toReal_nonneg (a := fAlphaDiv α μ ν)]
    exact (ENNReal.ofReal_le_ofReal
      (by linarith [Real.exp_le_exp.mpr hmul, Real.exp_log hpos])).trans_eq
      (ENNReal.ofReal_toReal hfin)

end PinskerAndJointRange

section TightnessAndInverse

private lemma fAlphaDiv_bernoulli_pair {α : ℝ} (hα : 1 < α) (p q : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    let P : Measure Bool := bernoulliMeasure false true ⟨p, hp₀, hp₁⟩
    let Q : Measure Bool := bernoulliMeasure false true ⟨q, hq₀.le, hq₁.le⟩
    P.real {false} = p ∧ P.real {true} = 1 - p ∧ Q.real {false} = q ∧ Q.real {true} = 1 - q ∧
      P ≪ Q ∧ paperTV P Q = |p - q| ∧ fAlphaDiv α P Q = ENNReal.ofReal (binaryFAlphaDiv α p q) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα; have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  let P : Measure Bool := bernoulliMeasure false true ⟨p, hp₀, hp₁⟩
  let Q : Measure Bool := bernoulliMeasure false true ⟨q, hq₀.le, hq₁.le⟩
  have hPf : P.real {false} = p :=
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton false) rfl (by simp)
  have hPt : P.real {true} = 1 - p :=
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton true) (by simp) rfl
  have hQf : Q.real {false} = q :=
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton false) rfl (by simp)
  have hQt : Q.real {true} = 1 - q :=
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton true) (by simp) rfl
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦ by
    cases b <;> rw [← ofReal_measureReal (measure_ne_top Q _)]
    · rw [hQf]; exact (ENNReal.ofReal_pos.mpr hq₀).ne'
    · rw [hQt]; exact (ENNReal.ofReal_pos.mpr h1q).ne'
  have htv : paperTV P Q = |p - q| := by
    rw [paperTV_def, tvDist_eq_tsum_abs_singleton, tsum_fintype, Fintype.sum_bool, hPt, hPf, hQt,
      hQf, show (1 - p) - (1 - q) = -(p - q) by ring, abs_neg]; ring
  have hterm (b : Bool) (hQb : 0 < Q.real {b}) :
      P {b} ^ α * Q {b} ^ (1 - α) = ENNReal.ofReal (P.real {b} ^ α / Q.real {b} ^ (α - 1)) := by
    rw [← ofReal_measureReal (measure_ne_top P {b}), ← ofReal_measureReal (measure_ne_top Q {b}),
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hα₀.le, ENNReal.ofReal_rpow_of_pos hQb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg α)]
    congr 1; rw [show (1 - α : ℝ) = -(α - 1) by ring, Real.rpow_neg hQb.le, ← div_eq_mul_inv]
  have hfilt : Finset.univ.filter (fun b : Bool ↦ 0 < Q {b}) = Finset.univ := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases b <;> rw [← ofReal_measureReal (measure_ne_top Q _)]
    · rw [hQf]; exact ENNReal.ofReal_pos.mpr hq₀
    · rw [hQt]; exact ENNReal.ofReal_pos.mpr h1q
  refine ⟨hPf, hPt, hQf, hQt, hPQ, htv, ?_⟩
  rw [fAlphaDiv_eq_hellingerIntegral_sub_one hα P Q, hellingerIntegral_fintype_of_ac hα₀ hPQ,
    hfilt, Fintype.sum_bool, hterm true (hQt ▸ h1q), hterm false (hQf ▸ hq₀), hPf, hPt, hQf, hQt,
    ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hp₁) _)
      (Real.rpow_nonneg h1q.le _)) (div_nonneg (Real.rpow_nonneg hp₀ _)
      (Real.rpow_nonneg hq₀.le _)),
    add_comm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one, binaryFAlphaDiv_def]

/-- Exact attainment of the large-variation Pinsker bound (`1 / α ≤ t < 1`) on `Bool`. -/
theorem exists_bool_fAlphaPinsker_paperTV_attained_of_one_div_le {α t : ℝ} (hα : 1 < α)
    (ht_lo : 1 / α ≤ t) (ht_hi : t < 1) :
    ∃ P Q : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ Q ∧ P.real {false} = 0 ∧ P.real {true} = 1 ∧ Q.real {false} = t ∧
      Q.real {true} = 1 - t ∧ paperTV P Q = t ∧ fAlphaDiv α P Q = fAlphaPinskerLower α t := by
  have hα₀ : 0 < α := zero_lt_one.trans hα; have ht_pos := (div_pos one_pos hα₀).trans_le ht_lo
  obtain ⟨hPf, hPt, hQf, hQt, hPQ, htv, hfDiv⟩ :=
    fAlphaDiv_bernoulli_pair hα 0 t le_rfl zero_le_one ht_pos ht_hi
  refine ⟨_, _, inferInstance, inferInstance, hPQ, hPf, by linarith [hPt], hQf, hQt,
    by rw [htv, zero_sub, abs_neg, abs_of_nonneg ht_pos.le], ?_⟩
  rw [hfDiv, show binaryFAlphaDiv α 0 t = binaryJointPsi α 0 t by
    rw [binaryJointPsi_eq_binaryFAlphaDiv, zero_add], binaryJointPsi_zero_p hα₀ ht_hi,
    fAlphaPinskerLower_of_lt_one α ht_hi, fAlphaPinskerLowerReal_of_le hα ht_lo]
/-- Infimum tightness over mutually absolutely continuous binary distributions (`1 / α ≤ t < 1`). -/
theorem iInf_fAlphaDiv_mutuallyAC_eq_fAlphaPinskerLower {α t : ℝ} (hα : 1 < α)
    (ht_lo : 1 / α ≤ t) (ht_hi : t < 1) :
    (⨅ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Q : Measure Bool)
      (_ : IsProbabilityMeasure Q) (_ : P ≪ Q ∧ Q ≪ P ∧ paperTV P Q = t), fAlphaDiv α P Q) =
      fAlphaPinskerLower α t := by
  have hα₀ : 0 < α := zero_lt_one.trans hα; have ht_pos := (div_pos one_pos hα₀).trans_le ht_lo
  apply le_antisymm
  · have hcont0 : ContinuousWithinAt (fun δ : ℝ ↦ ENNReal.ofReal (binaryJointPsi α δ t))
        (Set.Ioo 0 (1 - t)) 0 := ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((continuousOn_binaryJointPsi hα ht_pos 0 ⟨le_rfl, sub_pos.mpr ht_hi⟩).mono
        Set.Ioo_subset_Ico_self)
    have : (𝓝[Set.Ioo 0 (1 - t)] (0 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (sub_pos.mpr ht_hi).ne]
      exact ⟨le_rfl, (sub_pos.mpr ht_hi).le⟩
    have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (binaryJointPsi α δ t))
        (𝓝[Set.Ioo 0 (1 - t)] 0) (𝓝 (fAlphaPinskerLower α t)) := by
      simpa [binaryJointPsi_zero_p hα₀ ht_hi, fAlphaPinskerLower_of_lt_one α ht_hi,
        fAlphaPinskerLowerReal_of_le hα ht_lo] using hcont0.tendsto
    refine ge_of_tendsto hlim ?_; filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ1 : δ < 1 := by linarith [hδ.2]
    obtain ⟨_, _, _, _, hPQ, htv, hfDiv⟩ := fAlphaDiv_bernoulli_pair hα δ (δ + t) hδ.1.le hδ1.le
      (by linarith [hδ.1]) (by linarith [hδ.2])
    obtain ⟨_, _, _, _, hQP, _, _⟩ := fAlphaDiv_bernoulli_pair hα (δ + t) δ (by linarith [hδ.1])
      (by linarith [hδ.2]) hδ.1 hδ1
    rw [binaryJointPsi_eq_binaryFAlphaDiv, ← hfDiv]
    exact iInf_le_of_le _ (iInf_le_of_le inferInstance (iInf_le_of_le _
      (iInf_le_of_le inferInstance (iInf_le _ ⟨hPQ, hQP,
        by rw [htv, show δ - (δ + t) = -t by ring, abs_neg, abs_of_nonneg ht_pos.le]⟩))))
  · refine le_iInf fun P ↦ le_iInf fun _ ↦ le_iInf fun Q ↦ le_iInf fun _ ↦ le_iInf fun h ↦ ?_
    rw [← h.2.2]; exact fAlphaPinskerLower_paperTV_le_fAlphaDiv hα P Q
/-- Global tightness at order `α = 2` on `[0, 1 / 2]` and exact attainment for all `t ∈ [0, 1)`. -/
theorem binaryJointPsi_two_attained :
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), binaryJointPsi 2 ((1 - 2 * t) / 2) t = 4 * t ^ 2 ∧
      fAlphaPinskerLowerReal 2 t = 4 * t ^ 2) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, ∃ P Q : Measure Bool, IsProbabilityMeasure P ∧
      IsProbabilityMeasure Q ∧ P ≪ Q ∧ paperTV P Q = t ∧
      fAlphaDiv 2 P Q = fAlphaPinskerLower 2 t) := by
  refine ⟨fun t ht ↦ ⟨?_, ?_⟩, fun t ht ↦ ?_⟩
  · rw [binaryJointPsi_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one,
      Real.rpow_two, Real.rpow_two]; ring
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · rw [fAlphaPinskerLowerReal_of_le (by norm_num) (by norm_num)]; norm_num
    · rw [fAlphaPinskerLowerReal_of_lt_supercritical ht.1 (by linarith) le_rfl,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; ring
  · rcases lt_or_ge t (1 / 2) with ht_half | ht_half
    · obtain ⟨_, _, _, _, hPQ, htv, hfDiv⟩ := fAlphaDiv_bernoulli_pair (α := 2) (by norm_num)
        ((1 - 2 * t) / 2) (1 / 2) (by linarith [ht_half]) (by linarith [ht.1])
        (by norm_num) (by norm_num)
      refine ⟨_, _, inferInstance, inferInstance, hPQ,
        by rw [htv, show (1 - 2 * t) / 2 - 1 / 2 = -t by ring, abs_neg, abs_of_nonneg ht.1], ?_⟩
      rw [hfDiv, binaryFAlphaDiv_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        Real.rpow_one, Real.rpow_two, Real.rpow_two, fAlphaPinskerLower_of_lt_one 2 ht.2,
        fAlphaPinskerLowerReal_of_lt_supercritical ht.1 (by linarith) le_rfl,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; congr 1; ring
    · obtain ⟨P, Q, hP, hQ, hPQ, _, _, _, _, htv, hfDiv⟩ :=
        exists_bool_fAlphaPinsker_paperTV_attained_of_one_div_le (α := 2) (by norm_num)
          (by linarith) ht.2
      exact ⟨P, Q, hP, hQ, hPQ, htv, hfDiv⟩
/-- Existence of an interior critical point `pStar ∈ Set.Ioo 0 (1 - t)` solving
`deriv (fun p ↦ binaryJointPsi α p t) pStar = 0` and minimizing `binaryJointPsi α · t`. -/
theorem exists_interior_critical_point_binaryJointPsi {α t : ℝ} (hα : 1 < α) (ht_pos : 0 < t)
    (ht_lt : t < 1 / α) :
    ∃ pStar ∈ Set.Ioo 0 (1 - t), deriv (fun p ↦ binaryJointPsi α p t) pStar = 0 ∧
      ∀ p ∈ Set.Ico 0 (1 - t), binaryJointPsi α pStar t ≤ binaryJointPsi α p t := by
  have hα₀ : 0 < α := zero_lt_one.trans hα; have hαt_lt : α * t < 1 := (lt_div_iff₀' hα₀).mp ht_lt
  have ht1 : t < 1 := by nlinarith
  let b : ℝ := 1 - (1 + α) / 2 * t
  have hb_pos : 0 < b := by dsimp [b]; nlinarith
  have hb_hi : b < 1 - t := by dsimp [b]; nlinarith
  let g : ℝ → ℝ := fun p ↦
    (α * t + p) * (p ^ (α - 1) / (p + t) ^ α + (1 - p) ^ (α - 1) / (1 - p - t) ^ α) -
      (1 - p) ^ (α - 1) / (1 - p - t) ^ α
  have hg_cont : ContinuousOn g (Set.Icc 0 b) := fun p hp ↦ by
    have hf1 := contWithin_rpow_div (fun u ↦ u) (fun u ↦ u + t) (Set.Icc 0 b) p (α - 1) α
      continuousWithinAt_id (Or.inr (sub_pos.mpr hα).le) (continuousAt_id.add continuousAt_const)
      (by linarith [hp.1])
    have hf2 := contWithin_rpow_div (fun u ↦ 1 - u) (fun u ↦ 1 - u - t) (Set.Icc 0 b) p (α - 1) α
      (continuousWithinAt_const.sub continuousWithinAt_id) (Or.inl (by linarith [hp.2]))
      ((continuousAt_const.sub continuousAt_id).sub continuousAt_const) (by linarith [hp.2])
    exact ((continuousWithinAt_const.add continuousWithinAt_id).mul (hf1.add hf2)).sub hf2
  have hg0_neg : g 0 < 0 := by
    dsimp [g]; rw [Real.zero_rpow (sub_pos.mpr hα).ne', zero_div, zero_add, add_zero, sub_zero,
      Real.one_rpow, show (α * t) * (1 / (1 - t) ^ α) - 1 / (1 - t) ^ α =
        (α * t - 1) / (1 - t) ^ α by ring]
    exact div_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos (sub_pos.mpr ht1) _)
  have hgb_pos : 0 < g b := by
    have hbt : 0 < b + t := by linarith
    have h1b : 0 < 1 - b := by linarith
    have h1bt : 0 < 1 - b - t := by linarith
    have hlin_b : 0 < α * t + b - 1 := by dsimp [b]; nlinarith
    rw [show g b = (α * t + b) * (b ^ (α - 1) / (b + t) ^ α) +
      (α * t + b - 1) * ((1 - b) ^ (α - 1) / (1 - b - t) ^ α) by dsimp [g]; ring]; positivity
  obtain ⟨pStar, hp_mem, hp_zero⟩ := intermediate_value_Icc hb_pos.le hg_cont
    ⟨hg0_neg.le, hgb_pos.le⟩
  have hp_Ioo : pStar ∈ Set.Ioo 0 (1 - t) :=
    ⟨lt_of_le_of_ne hp_mem.1 fun h0 ↦ hg0_neg.ne (h0 ▸ hp_zero),
      (lt_of_le_of_ne hp_mem.2 fun hb ↦ hgb_pos.ne' (hb ▸ hp_zero)).trans hb_hi⟩
  have hderiv_zero : deriv (fun p ↦ binaryJointPsi α p t) pStar = 0 :=
    (hasDerivAt_binaryJointPsi α ht_pos.le hp_Ioo).deriv.trans hp_zero
  refine ⟨pStar, hp_Ioo, hderiv_zero, fun p hp ↦ ?_⟩
  have hcvx := convexOn_binaryJointPsi hα ht_pos.le
  have hdiff := (hasDerivAt_binaryJointPsi α ht_pos.le hp_Ioo).differentiableAt
  rcases lt_trichotomy p pStar with hlt | rfl | hgt
  · have hsl := hcvx.slope_le_deriv hp ⟨hp_Ioo.1.le, hp_Ioo.2⟩ hlt hdiff
    rw [slope_def_field, hderiv_zero, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hsl; linarith
  · exact le_rfl
  · have hsl := hcvx.deriv_le_slope ⟨hp_Ioo.1.le, hp_Ioo.2⟩ hp hgt hdiff
    rw [slope_def_field, hderiv_zero, le_div_iff₀ (sub_pos.mpr hgt), zero_mul] at hsl; linarith

/-- Injectivity of `fAlphaPinskerLowerReal α` on `Set.Ico 0 1` (`1 < α`). -/
theorem injOn_fAlphaPinskerLowerReal {α : ℝ} (hα : 1 < α) :
    Set.InjOn (fAlphaPinskerLowerReal α) (Set.Ico 0 1) :=
  (strictMonoOn_fAlphaPinskerLowerReal hα).injOn
/-- Non-surjectivity of `fAlphaPinskerLowerReal α` onto `[0, ∞)` for `1 < α` with `α ≠ 2`. -/
theorem not_surjOn_fAlphaPinskerLowerReal_Ico_of_ne_two {α : ℝ} (hα : 1 < α) (hα2 : α ≠ 2) :
    ¬ Set.SurjOn (fAlphaPinskerLowerReal α) (Set.Ico 0 1) (Set.Ici 0) := by
  obtain ⟨y, hy_pos, hy_miss⟩ := not_surjOn_fAlphaPinskerLowerReal_of_ne_two hα hα2
  intro hsurj; obtain ⟨t, ht, hty⟩ := hsurj (mem_Ici.mpr hy_pos.le); exact hy_miss t ht hty

/-- Boundary surjectivity at `α = 2`: `fAlphaPinskerLowerReal 2` maps `[0, 1)` onto `[0, ∞)`,
refuting the unqualified non-surjectivity claim of Remark 10 at `α = 2`. -/
theorem surjOn_fAlphaPinskerLowerReal_two :
    Set.SurjOn (fAlphaPinskerLowerReal 2) (Set.Ico 0 1) (Set.Ici 0) := by
  intro y hy
  have hy0 : 0 ≤ y := hy
  rcases lt_or_ge y 1 with hy1 | hy1
  · refine ⟨Real.sqrt y / 2, ⟨div_nonneg (Real.sqrt_nonneg y) zero_le_two, ?_⟩, ?_⟩
    · have hsq : Real.sqrt y < 1 := Real.sqrt_lt' one_pos |>.mpr (by linarith)
      linarith
    · rcases eq_or_lt_of_le hy0 with rfl | hypos
      · simp
      · have ht0 : 0 ≤ Real.sqrt y / 2 := div_nonneg (Real.sqrt_nonneg y) zero_le_two
        have hsq : Real.sqrt y < 1 := Real.sqrt_lt' one_pos |>.mpr (by linarith)
        have ht_lt : Real.sqrt y / 2 < 1 / 2 := by linarith
        rw [fAlphaPinskerLowerReal_of_lt_supercritical ht0 (by linarith) le_rfl]
        have h4 : 4 * (Real.sqrt y / 2) ^ 2 = y := by
          rw [div_pow, Real.sq_sqrt hy0]; ring
        norm_num [h4]
  · have hy1p : 1 ≤ y + 1 := by linarith
    have hypos : 0 < y + 1 := by linarith
    have hinv_le : (y + 1)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ zero_lt_two (by linarith)
    refine ⟨1 - (y + 1)⁻¹, ⟨by linarith, sub_lt_self 1 (inv_pos.mpr hypos)⟩, ?_⟩
    rw [fAlphaPinskerLowerReal_of_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
    rw [sub_sub_cancel, show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
    ring

/-- Boundary bijectivity at `α = 2`: `fAlphaPinskerLowerReal 2` is a bijection from `[0, 1)` onto
`[0, ∞)`. -/
theorem bijOn_fAlphaPinskerLowerReal_two :
    Set.BijOn (fAlphaPinskerLowerReal 2) (Set.Ico 0 1) (Set.Ici 0) :=
  ⟨fun _ ht ↦ fAlphaPinskerLowerReal_nonneg (by norm_num) ht.2,
    injOn_fAlphaPinskerLowerReal (by norm_num), surjOn_fAlphaPinskerLowerReal_two⟩

/-- Total-variation upper bound `paperTV μ ν ≤ fAlphaPinskerInv α (fAlphaDiv α μ ν)` (`1 < α`). -/
theorem paperTV_le_fAlphaPinskerInv {X : Type*} [MeasurableSpace X] {α : ℝ} (hα : 1 < α)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    paperTV μ ν ≤ fAlphaPinskerInv α (fAlphaDiv α μ ν) := by
  rw [paperTV_def]; exact tvDist_div_two_le_fAlphaPinskerInv hα μ ν
/-- Total-variation upper bound `paperTV μ ν ≤ fAlphaPinskerInv α s` from `fAlphaDiv α μ ν ≤ s`. -/
theorem paperTV_le_fAlphaPinskerInv_of_le {X : Type*} [MeasurableSpace X] {α : ℝ} (hα : 1 < α)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℝ≥0∞}
    (hs : fAlphaDiv α μ ν ≤ s) : paperTV μ ν ≤ fAlphaPinskerInv α s := by
  rw [paperTV_def]; exact tvDist_div_two_le_fAlphaPinskerInv_of_le hα hs

end TightnessAndInverse
end Papers.arxiv_2501_11473
