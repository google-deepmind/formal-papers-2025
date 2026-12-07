module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Le Jan, "Loop clusters on complete
   graphs", arXiv:2504.16976 (v2), https://arxiv.org/abs/2504.16976. Original copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2504_16976.CompleteGraph

import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Moments.WeakConvergence

/-!
# Isolated-Vertex Asymptotics and Spanning Oriented Polygons on Complete Graphs

Asymptotic isolated-vertex moment and weak-convergence theorems together with the combinatorics of
spanning oriented `d`-gons under standard Lean axioms for Poisson ensembles of Markov loops on
complete graphs `K_n` with unit conductances and constant killing rate `κ > 0`:

1. **Isolated-vertex moments and weak limit (`|I_1| / n → R_α`)**: raw moments
   `E[|I_1|^k] ~ n^k (κ / (k + κ))^α`, convergence of normalized moments `E[(|I_1| / n)^k]`, and
   convergence in distribution of `|I_1| / n` to `R_α = exp(-Z_α / κ)` via the compact-support
   method of moments (`tendsto_integral_pow_card_isolatedVertices_div`,
   `tendsto_integral_pow_isolatedProportion`, `tendsto_isolatedProportionProbMeasure`).
2. **Spanning oriented `d`-gons (`IsSpanningPolygon`)**: primitivity (`multiplicity = 1`), exact
   loop weight `(n + κ - 1)^(-d)`, and exact count `(d - 1)!` on `K_d` for `2 ≤ d`
   (`card_spanningPolygon_completeGraph`, `loopWeight_of_isSpanningPolygon_completeGraph`).

## Main declarations

* `Papers.«arxiv-2504.16976».tendsto_integral_pow_card_isolatedVertices_div`,
  `Papers.«arxiv-2504.16976».tendsto_integral_pow_isolatedProportion`,
  `Papers.«arxiv-2504.16976».isolatedProportionProbMeasure`,
  `Papers.«arxiv-2504.16976».isolatedLimitProbMeasure`,
  `Papers.«arxiv-2504.16976».tendsto_isolatedProportionProbMeasure`.
* `Papers.«arxiv-2504.16976».IsSpanningPolygon`,
  `Papers.«arxiv-2504.16976».card_spanningPolygon_completeGraph`,
  `Papers.«arxiv-2504.16976».finite_isSpanningPolygon_completeGraph`,
  `Papers.«arxiv-2504.16976».loopWeight_of_isSpanningPolygon_completeGraph`.

## Source correspondence

Corresponds to Section 3 of `completeloops3-1.tex`
(`arXiv:2504.16976v2`, lines 189–210):
* Lines 191–201 (Proposition 4): raw moment asymptotic of `|I_1|` and convergence in distribution
  of `|I_1| / n` to `R_α`.
* Lines 208–209: exact count `(d - 1)!` and weight `(n + κ - 1)^(-d)` of spanning oriented
  `d`-gons.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set BoundedContinuousFunction
open scoped ENNReal NNReal Nat Topology Matrix

namespace Papers.arxiv_2504_16976

/-! ### 1. Raw Moments of `|I_1|` and Proposition 4 (`|I_1| / n → R_α`) -/

section IsolatedVertexAsymptotics

private lemma tendsto_descFactorial_div_pow_self (j : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial j : ℝ) / (n : ℝ) ^ j) atTop (𝓝 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hfac : Tendsto (fun n : ℕ ↦ ((n : ℝ) - (j : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (j : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hmul : Tendsto
        (fun n : ℕ ↦ ((n.descFactorial j : ℝ) / (n : ℝ) ^ j) * (((n : ℝ) - (j : ℝ)) / (n : ℝ)))
        atTop (𝓝 (1 * 1)) := ih.mul hfac
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hn, pow_succ]
    ring

private lemma tendsto_descFactorial_div_pow_of_lt {j k : ℕ} (hjk : j < k) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial j : ℝ) / (n : ℝ) ^ k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n.descFactorial j : ℝ) / (n : ℝ) ^ j) *
      (1 / (n : ℝ) ^ (k - j))) atTop (𝓝 (1 * 0)) := by
    refine (tendsto_descFactorial_div_pow_self j).mul ?_
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k - j)) atTop atTop :=
      (tendsto_pow_atTop (by omega : k - j ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hpow
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hadd : j + (k - j) = k := Nat.add_sub_cancel' hjk.le
  conv_rhs => rw [← hadd, pow_add]
  ring

private lemma tendsto_one_sub_inv_add_rpow (κ c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + κ)) ^ c) atTop (𝓝 1) := by
  have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + κ)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + κ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rwa [sub_zero] at hsub
  have hcomp : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + κ)) ^ c) atTop (𝓝 ((1 : ℝ) ^ c)) :=
    (Real.continuousAt_rpow_const 1 c (Or.inl one_ne_zero)).tendsto.comp hbase
  rwa [Real.one_rpow] at hcomp

private lemma integrable_pow_card_isolatedVertices (n : ℕ) (κ α : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) ^ k)
      (completeLoopEnsemble n κ α) := by
  refine (integrable_const ((n : ℝ) ^ k)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
  · exact (by fun_prop : Measurable fun ω ↦
      ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) ^ k).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))) k

private lemma descFactorial_mono_left {a b : ℕ} (hab : a ≤ b) (j : ℕ) :
    a.descFactorial j ≤ b.descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right hab j) ih

private lemma integrable_descFactorial_card_isolatedVertices (n : ℕ) (κ α : ℝ) (j : ℕ) :
    Integrable
      (fun ω ↦ ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card.descFactorial j : ℝ))
      (completeLoopEnsemble n κ α) := by
  refine (integrable_const ((n.descFactorial j : ℝ))).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
  · exact (by fun_prop : Measurable fun ω ↦
      ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card.descFactorial j :
        ℝ)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (descFactorial_mono_left
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) j)

private lemma integral_finset_sum_of_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro ht
      simp only [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hint_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_pow_card_isolatedVertices_eq_sum (n : ℕ) (κ α : ℝ) (k : ℕ) :
    ∫ ω, ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) ^ k
        ∂(completeLoopEnsemble n κ α) =
      ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) *
        ∫ ω, ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card.descFactorial j : ℝ)
          ∂(completeLoopEnsemble n κ α) := by
  have hfun : (fun ω ↦ ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) ^ k) =
      fun ω ↦ ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) *
        ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card.descFactorial j : ℝ) := by
    ext ω
    have hnat := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial
      (isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card k
    exact_mod_cast hnat
  rw [hfun, integral_finset_sum_of_integrable]
  · refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  · intro j _
    exact (integrable_descFactorial_card_isolatedVertices n κ α j).const_mul _

/-- Normalized raw `k`-th moment limit for the isolated-vertex count `|I_1|`:
`E[(|I_1| / n)^k] → (κ / (k + κ))^α` as `n → ∞`. -/
theorem tendsto_integral_pow_isolatedProportion {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, (((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) / (n : ℝ)) ^ k
          ∂(completeLoopEnsemble n κ α))
      atTop (𝓝 ((κ / ((k : ℝ) + κ)) ^ α)) := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      Tendsto (fun n : ℕ ↦
        (Nat.stirlingSecond k j : ℝ) *
          ((∫ ω,
            ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card.descFactorial j : ℝ)
            ∂(completeLoopEnsemble n κ α)) / (n : ℝ) ^ k))
        atTop (𝓝 (if j = k then (κ / ((k : ℝ) + κ)) ^ α else 0)) := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hκj_pos : 0 < (j : ℝ) + κ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hκ
    have hpow_eq : κ ^ α / ((j : ℝ) + κ) ^ α = (κ / ((j : ℝ) + κ)) ^ α :=
      (Real.div_rpow hκ.le hκj_pos.le α).symm
    have hmain : Tendsto
        (fun n : ℕ ↦
          (Nat.stirlingSecond k j : ℝ) *
            (((n.descFactorial j : ℝ) / (n : ℝ) ^ k) *
              (κ ^ α / ((j : ℝ) + κ) ^ α) * (1 - 1 / ((n : ℝ) + κ)) ^ (-(j : ℝ) * α)))
        atTop (𝓝 (if j = k then (κ / ((k : ℝ) + κ)) ^ α else 0)) := by
      by_cases hjk : j = k
      · subst hjk
        simp only [Nat.stirlingSecond_self, Nat.cast_one, one_mul, hpow_eq]
        simpa using ((tendsto_descFactorial_div_pow_self j).mul_const ((κ / ((j : ℝ) + κ)) ^ α)).mul
          (tendsto_one_sub_inv_add_rpow κ (-(j : ℝ) * α))
      · rw [ite_eq_right hjk]
        have hlt : j < k := lt_of_le_of_ne hj_le hjk
        simpa using (((tendsto_descFactorial_div_pow_of_lt hlt).mul_const
          (κ ^ α / ((j : ℝ) + κ) ^ α)).mul
          (tendsto_one_sub_inv_add_rpow κ (-(j : ℝ) * α))).const_mul (Nat.stirlingSecond k j : ℝ)
    refine hmain.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [integral_descFactorial_card_isolatedVertices_fin hn hα hκ j]
    ring
  have hsum_gen : ∀ s : Finset ℕ,
      (∀ j ∈ s, Tendsto (fun n : ℕ ↦
        (Nat.stirlingSecond k j : ℝ) *
          ((∫ ω,
            ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card.descFactorial j : ℝ)
            ∂(completeLoopEnsemble n κ α)) / (n : ℝ) ^ k))
        atTop (𝓝 (if j = k then (κ / ((k : ℝ) + κ)) ^ α else 0))) →
      Tendsto (fun n : ℕ ↦ ∑ j ∈ s,
        (Nat.stirlingSecond k j : ℝ) *
          ((∫ ω,
            ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card.descFactorial j : ℝ)
            ∂(completeLoopEnsemble n κ α)) / (n : ℝ) ^ k))
        atTop (𝓝 (∑ j ∈ s, if j = k then (κ / ((k : ℝ) + κ)) ^ α else 0)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      simp only [Finset.sum_insert ha]
      exact (hs a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
  have hsum := hsum_gen (Finset.range (k + 1)) hterm
  have hlim : (∑ j ∈ Finset.range (k + 1),
      if j = k then (κ / ((k : ℝ) + κ)) ^ α else 0) = (κ / ((k : ℝ) + κ)) ^ α := by
    simp
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp_rw [div_pow, integral_div]
  rw [integral_pow_card_isolatedVertices_eq_sum n κ α k, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Raw `k`-th moment asymptotic for `|I_1|`:
`E[|I_1|^k] / (n^k (κ / (k + κ))^α) → 1` as `n → ∞`. -/
theorem tendsto_integral_pow_card_isolatedVertices_div {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (∫ ω, ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) ^ k
            ∂(completeLoopEnsemble n κ α)) /
          ((n : ℝ) ^ k * (κ / ((k : ℝ) + κ)) ^ α))
      atTop (𝓝 1) := by
  have hkκ : 0 < (k : ℝ) + κ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hκ
  have hc_pos : 0 < (κ / ((k : ℝ) + κ)) ^ α := Real.rpow_pos_of_pos (div_pos hκ hkκ) α
  have hdiv : Tendsto
      (fun n : ℕ ↦
        (∫ ω, (((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) / (n : ℝ)) ^ k
          ∂(completeLoopEnsemble n κ α)) / (κ / ((k : ℝ) + κ)) ^ α)
      atTop (𝓝 1) := by
    simpa [div_self hc_pos.ne'] using
      (tendsto_integral_pow_isolatedProportion hα hκ k).div_const ((κ / ((k : ℝ) + κ)) ^ α)
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  simp_rw [div_pow, integral_div]
  rw [div_div]

/-- Distribution of the isolated-vertex proportion `|I_1| / n` as a `ProbabilityMeasure ℝ`. -/
@[expose] noncomputable def isolatedProportionProbMeasure (n : ℕ) (κ α : ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨(completeLoopEnsemble n κ α).map
      (fun ω ↦ ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) / (n : ℝ)),
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable fun ω ↦
        ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) /
          (n : ℝ)).aemeasurable).mpr
      inferInstance⟩

/-- Unfolding equation for the underlying measure of `isolatedProportionProbMeasure`. -/
theorem toMeasure_isolatedProportionProbMeasure (n : ℕ) (κ α : ℝ) :
    (isolatedProportionProbMeasure n κ α : Measure ℝ) =
      (completeLoopEnsemble n κ α).map
        (fun ω ↦ ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) / (n : ℝ)) :=
  rfl

/-- Limiting probability measure `isolatedLimitLaw α κ` wrapped as a `ProbabilityMeasure ℝ`. -/
@[expose] noncomputable def isolatedLimitProbMeasure (α κ : ℝ) (hα : 0 < α) :
    ProbabilityMeasure ℝ :=
  ⟨isolatedLimitLaw α κ, isProbabilityMeasure_isolatedLimitLaw hα κ⟩

/-- Unfolding equation for the underlying measure of `isolatedLimitProbMeasure`. -/
theorem toMeasure_isolatedLimitProbMeasure (α κ : ℝ) (hα : 0 < α) :
    (isolatedLimitProbMeasure α κ hα : Measure ℝ) = isolatedLimitLaw α κ :=
  rfl

/-- Convergence in distribution of the proportion `|I_1| / n` of isolated vertices on `K_n` to the
law of `R_α = exp(-Z_α / κ)` (`Z_α ~ Gamma(α, 1)`). -/
theorem tendsto_isolatedProportionProbMeasure {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ isolatedProportionProbMeasure n κ α) atTop
      (𝓝 (isolatedLimitProbMeasure α κ hα)) := by
  refine MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_pow
    isCompact_Icc (isolatedLimitLaw_compl_Icc_eq_zero hα hκ) (fun k ↦ ?_) (fun k ↦ ?_)
  · refine Eventually.of_forall fun n ↦ ?_
    rw [toMeasure_isolatedProportionProbMeasure,
      integrable_map_measure (by fun_prop : Measurable fun x : ℝ ↦ x ^ k).aestronglyMeasurable
        (by fun_prop : Measurable fun ω ↦
          ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) /
            (n : ℝ)).aemeasurable]
    have hcomp : (fun x : ℝ ↦ x ^ k) ∘
        (fun ω ↦ ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) / (n : ℝ)) =
        fun ω ↦ (((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) ^ k) /
          (n : ℝ) ^ k := by
      ext ω
      simp [div_pow]
    rw [hcomp]
    exact (integrable_pow_card_isolatedVertices n κ α k).div_const _
  · rw [toMeasure_isolatedLimitProbMeasure, integral_pow_isolatedLimitLaw hα hκ k]
    refine (tendsto_integral_pow_isolatedProportion hα hκ k).congr fun n ↦ ?_
    rw [toMeasure_isolatedProportionProbMeasure,
      integral_map
        (by fun_prop : Measurable fun ω ↦
          ((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card : ℝ) /
            (n : ℝ)).aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ k).aestronglyMeasurable]

end IsolatedVertexAsymptotics

/-! ### 2. Oriented `d`-Gons, Exponential-Tilt Tail Bound, and Lemma 2 (`\label{rnafu}`) -/

section SpanningPolygonsAndCumulant

/-- A discrete oriented loop `ξ` on `G` is a spanning oriented polygon on a vertex subset
`D : Finset X` if it visits precisely the vertices of `D` with length `D.card` (hence visits each
vertex of `D` exactly once). -/
@[expose] def IsSpanningPolygon {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (D : Finset X) (ξ : DiscreteLoop G) : Prop :=
  ξ.vertices = D ∧ ξ.length = D.card

/-- Unfolding equation for `IsSpanningPolygon`. -/
theorem isSpanningPolygon_def {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (D : Finset X) (ξ : DiscreteLoop G) :
    IsSpanningPolygon D ξ = (ξ.vertices = D ∧ ξ.length = D.card) :=
  rfl

/-- Characterization of `IsSpanningPolygon`. -/
@[simp, grind =]
theorem isSpanningPolygon_iff {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (D : Finset X) (ξ : DiscreteLoop G) :
    IsSpanningPolygon D ξ ↔ ξ.vertices = D ∧ ξ.length = D.card :=
  Iff.rfl

/-- Every spanning oriented polygon has a duplicate-free underlying cycle. -/
theorem IsSpanningPolygon.nodup {X : Type*} [DecidableEq X] {G : SimpleGraph X} {D : Finset X}
    {ξ : DiscreteLoop G} (hξ : IsSpanningPolygon D ξ) : ξ.toCycle.Nodup := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  have hcard : l.toFinset.card = l.length := by
    have hv : l.toFinset = D := by
      simpa [DiscreteLoop.vertices_def, ← hl, Cycle.coe_toFinset] using hξ.1
    have hlen : l.length = D.card := by
      simpa [DiscreteLoop.length_def, ← hl, Cycle.length_coe] using hξ.2
    rw [hv, hlen]
  have hlnodup : l.Nodup := by
    have hsub : l.dedup.Sublist l := List.dedup_sublist l
    have heq_len : l.dedup.length = l.length := by
      rw [← List.card_toFinset, hcard]
    have hdedup : l.dedup = l := hsub.eq_of_length heq_len
    rw [← hdedup]
    exact List.nodup_dedup l
  simpa [← hl] using hlnodup

/-- Every spanning oriented polygon is primitive (`multiplicity = 1`). -/
theorem IsSpanningPolygon.isPrimitive {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {D : Finset X} {ξ : DiscreteLoop G} (hξ : IsSpanningPolygon D ξ) : ξ.IsPrimitive :=
  DiscreteLoop.IsPrimitive.of_nodup hξ.nodup

/-- Every spanning oriented polygon has multiplicity `1`. -/
theorem IsSpanningPolygon.multiplicity_eq_one {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {D : Finset X} {ξ : DiscreteLoop G} (hξ : IsSpanningPolygon D ξ) : ξ.multiplicity = 1 :=
  hξ.isPrimitive

/-- Exact loop weight of any spanning oriented polygon on `SimpleGraph.completeGraph X`:
`ν({ξ}) = (1 / (|X| - 1 + κ)) ^ |X|`. -/
theorem loopWeight_of_isSpanningPolygon_completeGraph {X : Type*} [Fintype X] [DecidableEq X]
    (κ : ℝ) {ξ : DiscreteLoop (SimpleGraph.completeGraph X)}
    (hξ : IsSpanningPolygon Finset.univ ξ) :
    loopWeight (unitConductance X) (constKilling X κ) ξ =
      (1 / ((Fintype.card X : ℝ) - 1 + κ)) ^ Fintype.card X := by
  rw [loopWeight_def, hξ.multiplicity_eq_one, Nat.cast_one, div_one]
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  rw [loopStepProduct_eq_prod_of_coe_eq _ _ hl]
  have hterm : ∀ i : Fin l.length,
      transMatrix (unitConductance X) (constKilling X κ)
          l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) =
        1 / ((Fintype.card X : ℝ) - 1 + κ) := by
    intro i
    have hstep : ξ.HasDirectedStep l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) :=
      (DiscreteLoop.hasDirectedStep_iff_of_coe_eq hl).mpr ⟨i, rfl, rfl⟩
    rw [transMatrix_completeGraph_apply, ite_eq_right hstep.ne]
  have hlen : l.length = Fintype.card X := by
    simpa [DiscreteLoop.length_def, ← hl, Cycle.length_coe, Finset.card_univ] using hξ.2
  rw [Finset.prod_congr rfl (fun i _ ↦ hterm i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hlen]

/-- Bijection between spanning oriented polygons on `SimpleGraph.completeGraph X` (with `2 ≤ |X|`
and a fixed base vertex `x₀ : X`) and bijections `Fin (|X| - 1) ≃ {x : X // x ≠ x₀}`. -/
private noncomputable def spanningPolygonEquiv {X : Type*} [Fintype X] [DecidableEq X]
    (hx : 2 ≤ Fintype.card X) (x₀ : X) :
    {ξ : DiscreteLoop (SimpleGraph.completeGraph X) // IsSpanningPolygon Finset.univ ξ} ≃
      (Fin (Fintype.card X - 1) ≃ {x : X // x ≠ x₀}) := by
  let d := Fintype.card X
  have hd2 : 2 ≤ d := hx
  let toList : (Fin (d - 1) ≃ {x : X // x ≠ x₀}) → List X :=
    fun e ↦ x₀ :: (List.finRange (d - 1)).map (fun i ↦ (e i).1)
  have htoList_len : ∀ e, (toList e).length = d := fun e ↦ by
    simp [toList, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have htoList_nodup : ∀ e, (toList e).Nodup := fun e ↦ by
    rw [List.nodup_cons]
    refine ⟨?_, (List.nodup_finRange (d - 1)).map fun i j h ↦ e.injective (Subtype.ext h)⟩
    simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
    intro i hi
    exact (e i).2 hi
  have htoList_mem : ∀ e (x : X), x ∈ toList e := fun e x ↦ by
    by_cases h : x = x₀
    · subst h; simp [toList]
    · simp only [toList, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
      right
      exact ⟨e.symm ⟨x, h⟩, by simp⟩
  have htoList_chain : ∀ e, Cycle.Chain (SimpleGraph.completeGraph X).Adj (toList e : Cycle X) := by
    intro e
    have hnod := htoList_nodup e
    rw [Cycle.chain_coe_cons, ← List.cons_append, List.isChain_iff_getElem]
    intro i hi
    have hlen_e : (toList e).length = d := htoList_len e
    have hlt_app : i < (toList e ++ [x₀]).length := Nat.lt_of_succ_lt hi
    have hi_lt : i < (toList e).length := by
      simp [toList] at hi ⊢; omega
    have hleft : (toList e ++ [x₀])[i]'hlt_app = (toList e)[i]'hi_lt :=
      List.getElem_append_left hi_lt
    change (toList e ++ [x₀])[i] ≠ (toList e ++ [x₀])[i + 1]
    rw [hleft]
    by_cases hlast : i + 1 < (toList e).length
    · rw [List.getElem_append_left hlast]
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hnod) (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨i + 1, hlast⟩)
        heq
      simp at this
    · have hi_eq : i + 1 = (toList e).length := by
        simp [toList] at hi hlast ⊢; omega
      have hright : (toList e ++ [x₀])[i + 1] = x₀ := by
        rw [List.getElem_append_right (by omega)]
        simp [hi_eq]
      rw [hright]
      have h0 : (toList e)[0]'(by omega) = x₀ := rfl
      rw [← h0]
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hnod)
        (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨0, by omega⟩) heq
      simp only [Fin.mk.injEq] at this
      omega
  let invFun : (Fin (d - 1) ≃ {x : X // x ≠ x₀}) →
      {ξ : DiscreteLoop (SimpleGraph.completeGraph X) // IsSpanningPolygon Finset.univ ξ} :=
    fun e ↦
      ⟨DiscreteLoop.mk (toList e : Cycle X)
          ⟨by simp [toList], htoList_chain e⟩,
        ⟨by
          ext x
          change x ∈ (toList e : Cycle X).toFinset ↔ x ∈ Finset.univ
          rw [Cycle.coe_toFinset, List.mem_toFinset]
          exact iff_of_true (htoList_mem e x) (Finset.mem_univ x),
         by
          change (toList e : Cycle X).length = Finset.univ.card
          rw [Cycle.length_coe, Finset.card_univ, htoList_len e]⟩⟩
  have hinv_inj : Function.Injective invFun := by
    intro e₁ e₂ h
    have hcyc : (toList e₁ : Cycle X) = (toList e₂ : Cycle X) :=
      congrArg (fun p ↦ p.1.toCycle) h
    obtain ⟨k, hk⟩ := Cycle.coe_eq_coe.mp hcyc
    have hk_mod : k % d = 0 := by
      have hget0 := congrArg (fun l : List X ↦ l[0]?) hk
      have hlen1 : (toList e₁).length = d := htoList_len e₁
      have hlen2 : (toList e₂).length = d := htoList_len e₂
      have h0lt1 : 0 < ((toList e₁).rotate k).length := by simp [hlen1]; omega
      have h0lt2 : 0 < (toList e₂).length := by omega
      rw [List.getElem?_eq_getElem h0lt1, List.getElem?_eq_getElem h0lt2, Option.some_inj,
        List.getElem_rotate] at hget0
      have h0_eq : (toList e₁)[0]'(by omega) = x₀ := rfl
      have h0_eq2 : (toList e₂)[0]'h0lt2 = x₀ := rfl
      rw [h0_eq2, ← h0_eq] at hget0
      have hinj := List.nodup_iff_injective_getElem.mp (htoList_nodup e₁)
      have hfin := hinj (a₁ := ⟨(0 + k) % (toList e₁).length, Nat.mod_lt _ (by omega)⟩)
        (a₂ := ⟨0, by omega⟩) hget0
      simpa [hlen1] using congrArg Fin.val hfin
    have hrot_id : (toList e₁).rotate k = toList e₁ := by
      rw [← List.rotate_mod, htoList_len e₁, hk_mod, List.rotate_zero]
    rw [hrot_id] at hk
    ext i
    have htl := (List.cons.inj hk).2
    have hget := congrArg (fun l : List X ↦ (l[i.1]?).getD x₀) htl
    simp only [List.getElem?_eq_getElem, List.length_map, List.length_finRange, i.2,
      List.getElem_map, List.getElem_finRange, Option.getD_some] at hget
    exact hget
  have hinv_surj : Function.Surjective invFun := by
    rintro ⟨ξ, hξ⟩
    rcases Quot.exists_rep ξ.toCycle with ⟨l₀, hl₀⟩
    rw [Cycle.mk_eq_coe] at hl₀
    have hmem0 : x₀ ∈ l₀ := by
      have hx0 : x₀ ∈ ξ.vertices := by rw [hξ.1]; exact Finset.mem_univ x₀
      rwa [DiscreteLoop.mem_vertices_iff, ← hl₀, Cycle.mem_coe_iff] at hx0
    obtain ⟨j, hj, hlj⟩ := List.getElem_of_mem hmem0
    let l := l₀.rotate j
    have hl : (l : Cycle X) = ξ.toCycle := by
      rw [← hl₀, Cycle.coe_eq_coe]
      exact List.IsRotated.forall l₀ j
    have hl_len : l.length = d := by
      simpa [DiscreteLoop.length_def, ← hl, Cycle.length_coe, Finset.card_univ] using hξ.2
    have hl_nodup : l.Nodup := by
      simpa [← hl] using hξ.nodup
    have hl_head : l[0]'(by omega) = x₀ := by
      simp only [l, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hj, hlj]
    have hl_cons : l = x₀ :: l.tail := by
      cases hlc : l with
      | nil => simp [hlc] at hl_len; omega
      | cons a tl =>
        have ha : a = x₀ := by simpa [hlc] using hl_head
        simp [ha]
    have htl_len : l.tail.length = d - 1 := by simp [hl_len]
    have htl_nodup : l.tail.Nodup := (List.nodup_cons.mp (hl_cons ▸ hl_nodup)).2
    have htl_ne : ∀ i : Fin (d - 1), l.tail[i.1]'(by omega) ≠ x₀ := by
      intro i heq
      have hnot : x₀ ∉ l.tail := (List.nodup_cons.mp (hl_cons ▸ hl_nodup)).1
      exact hnot (heq ▸ List.getElem_mem _)
    let f : Fin (d - 1) → {x : X // x ≠ x₀} := fun i ↦ ⟨l.tail[i.1]'(by omega), htl_ne i⟩
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ h
      have hval : l.tail[i₁.1]'(by omega) = l.tail[i₂.1]'(by omega) := congrArg Subtype.val h
      have hfin := (List.nodup_iff_injective_getElem.mp htl_nodup)
        (a₁ := ⟨i₁.1, by omega⟩) (a₂ := ⟨i₂.1, by omega⟩) hval
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    have hcard_eq : Fintype.card (Fin (d - 1)) = Fintype.card {x : X // x ≠ x₀} := by
      have hsum := Fintype.card_congr (Equiv.sumCompl (fun x : X ↦ x = x₀))
      simp only [Fintype.card_sum] at hsum
      change Fintype.card {x : X // x = x₀} + Fintype.card {x : X // x ≠ x₀} = Fintype.card X
        at hsum
      rw [Fintype.card_unique] at hsum
      rw [Fintype.card_fin]
      omega
    let e : Fin (d - 1) ≃ {x : X // x ≠ x₀} :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩)
    refine ⟨e, Subtype.ext (DiscreteLoop.ext ?_)⟩
    change (toList e : Cycle X) = ξ.toCycle
    rw [← hl, hl_cons]
    congr 1
    refine List.ext_getElem
      (by rw [htoList_len e, List.length_cons, htl_len]; omega)
      fun i h₁ h₂ ↦ ?_
    cases i with
    | zero => rfl
    | succ i => simp [toList, e, f]
  exact (Equiv.ofBijective invFun ⟨hinv_inj, hinv_surj⟩).symm

/-- Exact count of spanning oriented `d`-gons on `SimpleGraph.completeGraph X` when `2 ≤ |X|`:
there are `(d - 1)!` oriented `d`-gons covering all `d` vertices. -/
theorem card_spanningPolygon_completeGraph {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 2 ≤ Fintype.card X) :
    Nat.card {ξ : DiscreteLoop (SimpleGraph.completeGraph X) //
        IsSpanningPolygon Finset.univ ξ} = (Fintype.card X - 1).factorial := by
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  let x₀ : X := Classical.arbitrary X
  have e := spanningPolygonEquiv hX x₀
  have _ : Fintype {ξ : DiscreteLoop (SimpleGraph.completeGraph X) //
      IsSpanningPolygon Finset.univ ξ} := Fintype.ofEquiv _ e.symm
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e]
  have e2 : {x : X // x ≠ x₀} ≃ Fin (Fintype.card X - 1) :=
    Fintype.equivFinOfCardEq (by
      have hsum := Fintype.card_congr (Equiv.sumCompl (fun x : X ↦ x = x₀))
      simp only [Fintype.card_sum] at hsum
      change Fintype.card {x : X // x = x₀} + Fintype.card {x : X // x ≠ x₀} = Fintype.card X
        at hsum
      rw [Fintype.card_unique] at hsum
      omega)
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e2), Fintype.card_perm, Fintype.card_fin]

/-- Finite-set version of the spanning-polygon count on `SimpleGraph.completeGraph X`. -/
theorem finite_isSpanningPolygon_completeGraph {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 2 ≤ Fintype.card X) :
    {ξ : DiscreteLoop (SimpleGraph.completeGraph X) | IsSpanningPolygon Finset.univ ξ}.Finite := by
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  let x₀ : X := Classical.arbitrary X
  have _ : Fintype {ξ : DiscreteLoop (SimpleGraph.completeGraph X) //
      IsSpanningPolygon Finset.univ ξ} :=
    Fintype.ofEquiv _ (spanningPolygonEquiv hX x₀).symm
  exact Set.toFinite _


end SpanningPolygonsAndCumulant

end Papers.arxiv_2504_16976
