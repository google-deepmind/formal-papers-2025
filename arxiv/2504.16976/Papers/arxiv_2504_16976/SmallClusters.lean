module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Le Jan, "Loop clusters on complete
   graphs", arXiv:2504.16976 (v2), https://arxiv.org/abs/2504.16976. Original copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2504_16976.CumulantAsymptotics

import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.WeakConvergence

/-!
# Small-Cluster Mixed-Poisson Asymptotics for Markov Loop Clusters

Asymptotic small-cluster distribution theorems under standard Lean axioms for Poisson ensembles
of Markov loops on complete graphs `K_n` with unit conductances and constant killing rate `κ > 0`:

1. **Moments of `|I_d|` (`2 ≤ d`)**: convergence of descending factorial and raw moments of `|I_d|`
   to those of `smallClusterLimitLaw α κ d`, the mixed-Poisson distribution with rate `(α / d) H_α`
   (`tendsto_integral_descFactorial_card_clustersOfSize`,
   `tendsto_integral_pow_card_clustersOfSize`).
2. **Asymptotic equivalence with isolated `d`-gons**: `L¹` and probability convergence
   `P(|I_d| = |isolatedDGons|) → 1` (`tendsto_integral_sub_card_isolatedDGons`,
   `tendsto_prob_card_clustersOfSize_eq_card_isolatedDGons`).
3. **Carleman moment determinacy, weak convergence, and `α = 1` density**: weak convergence on `ℝ`
   and `ℕ` (`tendsto_clustersOfSizeRealProbMeasure`, `tendsto_clustersOfSizeProbMeasure`,
   `tendsto_isolatedDGonsProbMeasure`), pointwise probability mass limits
   `P(|I_d| = k) → E[((α / d) H_α)^k / k! exp(-(α / d) H_α)]` including the `α = 1` density
   integral (`tendsto_prob_card_clustersOfSize_eq`, `tendsto_prob_card_clustersOfSize_eq_one`), and
   the explicit counterexample at `(α, κ, d, k) = (1, 2, 2, 0)` disproving the unscaled rate `H_α`
   (`not_tendsto_prob_card_clustersOfSize_two_unscaled`).

## Main declarations

* `Papers.«arxiv-2504.16976».tendsto_integral_descFactorial_card_clustersOfSize`,
  `Papers.«arxiv-2504.16976».tendsto_integral_pow_card_clustersOfSize`,
  `Papers.«arxiv-2504.16976».IsIsolatedDGonSet`,
  `Papers.«arxiv-2504.16976».isolatedDGons`,
  `Papers.«arxiv-2504.16976».isolatedDGons_subset_clustersOfSize`,
  `Papers.«arxiv-2504.16976».tendsto_integral_sub_card_isolatedDGons`,
  `Papers.«arxiv-2504.16976».tendsto_prob_card_clustersOfSize_eq_card_isolatedDGons`,
  `Papers.«arxiv-2504.16976».isMomentDeterminate_map_natCast_smallClusterLimitLaw`,
  `Papers.«arxiv-2504.16976».clustersOfSizeRealProbMeasure`,
  `Papers.«arxiv-2504.16976».smallClusterLimitRealProbMeasure`,
  `Papers.«arxiv-2504.16976».tendsto_clustersOfSizeRealProbMeasure`,
  `Papers.«arxiv-2504.16976».tendsto_prob_card_clustersOfSize_eq`,
  `Papers.«arxiv-2504.16976».tendsto_prob_card_clustersOfSize_eq_one`,
  `Papers.«arxiv-2504.16976».clustersOfSizeProbMeasure`,
  `Papers.«arxiv-2504.16976».isolatedDGonsProbMeasure`,
  `Papers.«arxiv-2504.16976».smallClusterLimitProbMeasure`,
  `Papers.«arxiv-2504.16976».tendsto_clustersOfSizeProbMeasure`,
  `Papers.«arxiv-2504.16976».tendsto_isolatedDGonsProbMeasure`,
  `Papers.«arxiv-2504.16976».not_tendsto_prob_card_clustersOfSize_two_unscaled`.

## Source correspondence

Corresponds to Section 3 of `completeloops3-1.tex`
(`arXiv:2504.16976v2`, lines 222–240, Proposition 5).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set BoundedContinuousFunction
open scoped ENNReal NNReal Nat Topology Matrix

namespace Papers.arxiv_2504_16976

/-! ### 3. Isolated `d`-Gons and Proposition 5 (Moments, Weak Convergence, and Counterexample) -/

section SmallClusterDistribution

private lemma tendsto_descFactorial_div_pow_self_local (j : ℕ) :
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

private lemma tendsto_choose_div_pow_div_factorial (d j : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - j * d).choose d : ℝ) / ((n : ℝ) ^ d / (d.factorial : ℝ)))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (((n - j * d).descFactorial d : ℝ) / ((n - j * d : ℕ) : ℝ) ^ d))
      atTop (𝓝 1) :=
    (tendsto_descFactorial_div_pow_self_local d).comp (tendsto_sub_atTop_nat (j * d))
  have h2 : Tendsto (fun n : ℕ ↦ (((n - j * d : ℕ) : ℝ) / (n : ℝ)) ^ d) atTop (𝓝 1) := by
    have hb : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((j * d : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hb
    have hb' : Tendsto (fun n : ℕ ↦ ((n - j * d : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      refine hb.congr' ?_
      filter_upwards [eventually_ge_atTop (max (j * d) 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (le_trans (le_max_left _ _) hn)]
      field_simp [hn0]
    simpa [one_pow] using hb'.pow d
  have hmul : Tendsto
      (fun n : ℕ ↦
        (((n - j * d).descFactorial d : ℝ) / ((n - j * d : ℕ) : ℝ) ^ d) *
          (((n - j * d : ℕ) : ℝ) / (n : ℝ)) ^ d)
      atTop (𝓝 (1 * 1)) := h1.mul h2
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (j * d + 1)] with n hn
  have hsub_pos : (0 : ℝ) < ((n - j * d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hdesc : ((n - j * d).descFactorial d : ℝ) =
      (d.factorial : ℝ) * ((n - j * d).choose d : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n - j * d) d
  rw [hdesc, div_pow]
  field_simp [hsub_pos.ne', hfac_ne]

/-- Convergence of the `k`-th descending factorial moment of `|I_d|` (`2 ≤ d`):
`E[(|I_d|)_k] → α^k d^(-k) (κ / (k d + κ))^α`. -/
theorem tendsto_integral_descFactorial_card_clustersOfSize {d : ℕ} (hd : 2 ≤ d)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, (((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card.descFactorial k : ℝ))
          ∂(completeLoopEnsemble n κ α))
      atTop (𝓝 (α ^ k * ((d : ℝ) ^ k)⁻¹ * (κ / (((k * d : ℕ) : ℝ) + κ)) ^ α)) := by
  have hprod_choose : Tendsto
      (fun n : ℕ ↦
        ∏ j ∈ Finset.range k, ((n - j * d).choose d : ℝ) / ((n : ℝ) ^ d / (d.factorial : ℝ)))
      atTop (𝓝 1) := by
    simpa [Finset.prod_const_one] using
      tendsto_finsetProd (Finset.range k) fun j _ ↦ tendsto_choose_div_pow_div_factorial d j
  have hcum_pow : Tendsto
      (fun n : ℕ ↦
        (expGammaCumulant α n κ d / (α * ((d - 1).factorial : ℝ) * ((n : ℝ) ^ d)⁻¹)) ^ k)
      atTop (𝓝 1) := by
    simpa [one_pow] using (tendsto_expGammaCumulant_div hd hα κ).pow k
  have hmain : Tendsto
      (fun n : ℕ ↦
        (∏ j ∈ Finset.range k, ((n - j * d).choose d : ℝ) / ((n : ℝ) ^ d / (d.factorial : ℝ))) *
          (expGammaCumulant α n κ d / (α * ((d - 1).factorial : ℝ) * ((n : ℝ) ^ d)⁻¹)) ^ k *
          (α ^ k * ((d : ℝ) ^ k)⁻¹ * (κ / (((k * d : ℕ) : ℝ) + κ)) ^ α))
      atTop (𝓝 (1 * 1 * (α ^ k * ((d : ℝ) ^ k)⁻¹ * (κ / (((k * d : ℕ) : ℝ) + κ)) ^ α))) :=
    (hprod_choose.mul hcum_pow).mul_const _
  rw [one_mul, one_mul] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [integral_descFactorial_card_clustersOfSize_fin hn hα hκ (by omega) k,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, div_pow, div_pow, mul_pow,
    mul_pow]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_rel : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    have : d.factorial = d * (d - 1).factorial := by
      cases d with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    exact_mod_cast this
  have hfac1_ne : ((d - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac_rel, mul_pow]
  field_simp [hn_ne, hd_ne, hα.ne', hfac1_ne]
  have hprod_eq : ∏ j ∈ Finset.range k, ((n - j * d).choose d : ℝ) =
      ∏ j ∈ Finset.range k, ((n - d * j).choose d : ℝ) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [mul_comm]
  rw [hprod_eq, one_div, inv_pow, ← pow_mul, mul_comm d k]
  set P := ∏ j ∈ Finset.range k, ((n - d * j).choose d : ℝ)
  set C := expGammaCumulant α n κ d ^ k
  have hn_pow_ne : ((n : ℝ) ^ (d * k)) ≠ 0 := pow_ne_zero _ hn_ne
  have hc1 : P * C = P * (n : ℝ) ^ (d * k) * C * ((n : ℝ) ^ (d * k))⁻¹ := by
    calc P * C = P * ((n : ℝ) ^ (d * k) * ((n : ℝ) ^ (d * k))⁻¹) * C := by
          rw [mul_inv_cancel₀ hn_pow_ne, mul_one]
      _ = P * (n : ℝ) ^ (d * k) * C * ((n : ℝ) ^ (d * k))⁻¹ := by ring
  simpa [mul_comm k d] using hc1

private lemma integrable_pow_card_clustersOfSize (n d : ℕ) (κ α : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ) ^ k)
      (completeLoopEnsemble n κ α) := by
  refine (integrable_const (((Finset.univ : Finset (Finset (Fin n))).card : ℝ) ^ k)).mono'
    ((by fun_prop : Measurable fun ω ↦
      ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ) ^ k).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Finset.card_le_univ _)) k

private lemma integrable_descFactorial_card_clustersOfSize (n d : ℕ) (κ α : ℝ) (j : ℕ) :
    Integrable
      (fun ω ↦ ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card.descFactorial j : ℝ))
      (completeLoopEnsemble n κ α) := by
  refine (integrable_const
      (((Finset.univ : Finset (Finset (Fin n))).card.descFactorial j : ℝ))).mono'
    ((by fun_prop : Measurable fun ω ↦
      ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card.descFactorial j :
        ℝ)).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (Nat.descFactorial_le j (Finset.card_le_univ _))

private lemma tendsto_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convergence of every raw `k`-th moment of `|I_d|` (`2 ≤ d`) to the `k`-th moment of
`smallClusterLimitLaw α κ d`. -/
theorem tendsto_integral_pow_card_clustersOfSize {d : ℕ} (hd : 2 ≤ d)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ) ^ k
          ∂(completeLoopEnsemble n κ α))
      atTop (𝓝 (∫ m : ℕ, (m : ℝ) ^ k ∂(smallClusterLimitLaw α κ d))) := by
  have hlim_eq : ∫ m : ℕ, (m : ℝ) ^ k ∂(smallClusterLimitLaw α κ d) =
      ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) *
        (α ^ j * ((d : ℝ) ^ j)⁻¹ * (κ / (((j * d : ℕ) : ℝ) + κ)) ^ α) := by
    have hfun : (fun m : ℕ ↦ (m : ℝ) ^ k) =
        fun m : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
          (Nat.stirlingSecond k j : ℝ) * (m.descFactorial j : ℝ) := by
      ext m
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m k
    rw [hfun, integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_descFactorial_smallClusterLimitLaw hα hκ (by omega) j]
    · intro j _
      exact (integrable_descFactorial_smallClusterLimitLaw hα hκ (by omega) j).const_mul _
  rw [hlim_eq]
  have hsum := tendsto_finset_sum_local (Finset.range (k + 1)) fun j _ ↦
    (tendsto_integral_descFactorial_card_clustersOfSize hd hα hκ j).const_mul
      (Nat.stirlingSecond k j : ℝ)
  refine hsum.congr fun n ↦ ?_
  have hfun : (fun ω ↦ ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ) ^ k) =
      fun ω ↦ ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) *
        ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card.descFactorial j : ℝ) := by
    ext ω
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial
      (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card k
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  · intro j _
    exact (integrable_descFactorial_card_clustersOfSize n d κ α j).const_mul _

/-- A vertex subset `D : Finset X` supports an isolated `d`-gon in configuration `ω` if
`D.card = d`, `D` is isolated in `ω`, and the restriction of `ω` to `D` consists of a single
spanning oriented `d`-gon with multiplicity `1` and no other loops inside `D`. -/
@[expose] def IsIsolatedDGonSet {X : Type*} [DecidableEq X] (G : SimpleGraph X)
    (d : ℕ) (ω : LoopConfig G) (D : Finset X) : Prop :=
  D.card = d ∧ IsIsolatedSet G ω D ∧
    ∃ ξ : DiscreteLoop (G.induce (D : Set X)),
      IsSpanningPolygon Finset.univ ξ ∧
        restrictLoopConfig D ω ξ = 1 ∧ ∀ ζ ≠ ξ, restrictLoopConfig D ω ζ = 0

/-- Unfolding equation for `IsIsolatedDGonSet`. -/
theorem isIsolatedDGonSet_def {X : Type*} [DecidableEq X] (G : SimpleGraph X)
    (d : ℕ) (ω : LoopConfig G) (D : Finset X) :
    IsIsolatedDGonSet G d ω D =
      (D.card = d ∧ IsIsolatedSet G ω D ∧
        ∃ ξ : DiscreteLoop (G.induce (D : Set X)),
          IsSpanningPolygon Finset.univ ξ ∧
            restrictLoopConfig D ω ξ = 1 ∧ ∀ ζ ≠ ξ, restrictLoopConfig D ω ζ = 0) :=
  rfl

/-- Characterization of `IsIsolatedDGonSet`. -/
@[simp, grind =]
theorem isIsolatedDGonSet_iff {X : Type*} [DecidableEq X] (G : SimpleGraph X)
    (d : ℕ) (ω : LoopConfig G) (D : Finset X) :
    IsIsolatedDGonSet G d ω D ↔
      D.card = d ∧ IsIsolatedSet G ω D ∧
        ∃ ξ : DiscreteLoop (G.induce (D : Set X)),
          IsSpanningPolygon Finset.univ ξ ∧
            restrictLoopConfig D ω ξ = 1 ∧ ∀ ζ ≠ ξ, restrictLoopConfig D ω ζ = 0 :=
  Iff.rfl

/-- The finite set of vertex supports of isolated `d`-gons in `ω`. Because each isolated `d`-gon
set contains a unique active loop (a spanning `d`-gon with multiplicity `1`), this set is in
canonical bijection with the isolated `d`-gons of `ω`. -/
@[expose] noncomputable def isolatedDGons {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (d : ℕ) (ω : LoopConfig G) : Finset (Finset X) :=
  let _ := Classical.decPred (IsIsolatedDGonSet G d ω)
  (Finset.univ.powersetCard d).filter (IsIsolatedDGonSet G d ω)

/-- Unfolding equation for `isolatedDGons`. -/
theorem isolatedDGons_def {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (d : ℕ) (ω : LoopConfig G) :
    isolatedDGons G d ω =
      let _ := Classical.decPred (IsIsolatedDGonSet G d ω)
      (Finset.univ.powersetCard d).filter (IsIsolatedDGonSet G d ω) :=
  rfl

/-- Membership characterization for `isolatedDGons G d ω`. -/
@[simp, grind =]
theorem mem_isolatedDGons_iff {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (d : ℕ) (ω : LoopConfig G) (D : Finset X) :
    D ∈ isolatedDGons G d ω ↔ IsIsolatedDGonSet G d ω D := by
  classical
  simp only [isolatedDGons_def, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, and_iff_right_iff_imp]
  exact fun h ↦ h.1

/-- Every isolated `d`-gon (`1 ≤ d`) forms a size-`d` cluster of `clusterPartition G ω`. -/
theorem isolatedDGons_subset_clustersOfSize {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {d : ℕ} (hd : 1 ≤ d) (ω : LoopConfig G) :
    isolatedDGons G d ω ⊆ clustersOfSize G d ω := by
  intro D hD
  obtain ⟨hcard, hiso, ξ, hξ, hξ1, -⟩ := (mem_isolatedDGons_iff G d ω D).mp hD
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
  rw [mem_clustersOfSize_iff,
    mem_parts_clusterPartition_iff_isIsolatedSet_and_restrict_eq_top G ω hD_ne]
  refine ⟨⟨hiso, (clusterPartition_eq_top_iff _ _).mpr fun u v ↦ ?_⟩, hcard⟩
  refine reachable_occupiedEdgeGraph_of_mem_vertices (ξ := ξ) (by omega) ?_ ?_
  · rw [hξ.1]; exact Finset.mem_univ u
  · rw [hξ.1]; exact Finset.mem_univ v

/-- The count of isolated `d`-gons is always at most `|I_d|` for `1 ≤ d`. -/
theorem card_isolatedDGons_le_card_clustersOfSize {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {d : ℕ} (hd : 1 ≤ d) (ω : LoopConfig G) :
    (isolatedDGons G d ω).card ≤ (clustersOfSize G d ω).card :=
  Finset.card_le_card (isolatedDGons_subset_clustersOfSize G hd ω)

/-- Measurability of `{ω | IsIsolatedDGonSet G d ω D}`. -/
theorem measurableSet_isIsolatedDGonSet {X : Type*} [Countable X] [DecidableEq X]
    (G : SimpleGraph X) (d : ℕ) (D : Finset X) :
    MeasurableSet {ω : LoopConfig G | IsIsolatedDGonSet G d ω D} := by
  by_cases hcard : D.card = d
  · have heq : {ω : LoopConfig G | IsIsolatedDGonSet G d ω D} =
        {ω : LoopConfig G | IsIsolatedSet G ω D} ∩
          (restrictLoopConfig D ⁻¹'
            ⋃ ξ ∈ {ξ : DiscreteLoop (G.induce (D : Set X)) | IsSpanningPolygon Finset.univ ξ},
              ({η : LoopConfig (G.induce (D : Set X)) | η ξ = 1} ∩
                ⋂ ζ ∈ ({ξ}ᶜ : Set (DiscreteLoop (G.induce (D : Set X)))),
                  {η | η ζ = 0})) := by
      ext ω
      simp only [Set.mem_ofPred_eq, isIsolatedDGonSet_iff, hcard, true_and, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_singleton_iff, exists_prop]
    rw [heq]
    refine (measurableSet_isIsolatedSet G D).inter ((measurable_restrictLoopConfig D) ?_)
    exact MeasurableSet.biUnion (Set.to_countable _) fun ξ _ ↦
      ((measurable_pi_apply ξ) (MeasurableSet.singleton 1)).inter
        (MeasurableSet.biInter (Set.to_countable _) fun ζ _ ↦
          (measurable_pi_apply ζ) (MeasurableSet.singleton 0))
  · have heq : {ω : LoopConfig G | IsIsolatedDGonSet G d ω D} = ∅ := by
      ext ω
      simp [isIsolatedDGonSet_iff, hcard]
    rw [heq]
    exact MeasurableSet.empty

/-- Measurability of the isolated `d`-gon count `ω ↦ (isolatedDGons G d ω).card`. -/
@[fun_prop]
theorem measurable_card_isolatedDGons {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (d : ℕ) :
    Measurable fun ω : LoopConfig G ↦ (isolatedDGons G d ω).card := by
  classical
  have heq : (fun ω : LoopConfig G ↦ (isolatedDGons G d ω).card) =
      fun ω ↦ ∑ D ∈ Finset.univ.powersetCard d,
        if IsIsolatedDGonSet G d ω D then (1 : ℕ) else 0 := by
    ext ω
    rw [isolatedDGons_def, Finset.sum_boole, Nat.cast_id]
  rw [heq]
  exact Finset.measurable_sum _ fun D _ ↦
    Measurable.ite (measurableSet_isIsolatedDGonSet G d D) measurable_const measurable_const

/-- Exact probability that a `d`-element subset `D ⊆ Fin n` supports an isolated `d`-gon under
`completeLoopEnsemble n κ α` (`2 ≤ d`). -/
private lemma prob_isIsolatedDGonSet_completeLoopEnsemble {n d : ℕ} (hd : 2 ≤ d)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) {D : Finset (Fin n)} (hD_card : D.card = d) :
    (completeLoopEnsemble n κ α).real
        {ω | IsIsolatedDGonSet (SimpleGraph.completeGraph (Fin n)) d ω D} =
      (expGammaMoment α n κ d * (κ / ((d : ℝ) + κ)) ^ α) *
        (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
          (SingleSpanningPolygonEvent (Fin d)) := by
  classical
  have hn : 1 ≤ n := by
    have : d ≤ n := hD_card ▸ (by simpa using Finset.card_le_univ D)
    omega
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let G := SimpleGraph.completeGraph (Fin n)
  let μ := completeLoopEnsemble n κ α
  let Z : DiscreteLoop G → LoopConfig G → ℕ := fun ξ ω ↦ ω ξ
  let U₁ : Set (DiscreteLoop G) := {ξ | ¬ (ξ.vertices ⊆ D ∨ Disjoint ξ.vertices D)}
  let U₂ : Set (DiscreteLoop G) := {ξ | ξ.vertices ⊆ D}
  let E₁ : Set (LoopConfig G) := {ω | IsIsolatedSet G ω D}
  let S_D : Set (LoopConfig (G.induce (D : Set (Fin n)))) :=
    {η | ∃ ξ : DiscreteLoop (G.induce (D : Set (Fin n))),
      IsSpanningPolygon Finset.univ ξ ∧ η ξ = 1 ∧ ∀ ζ ≠ ξ, η ζ = 0}
  let E₂ : Set (LoopConfig G) := restrictLoopConfig D ⁻¹' S_D
  have hE_eq : {ω : LoopConfig G | IsIsolatedDGonSet G d ω D} = E₁ ∩ E₂ := by
    ext ω
    simp [E₁, E₂, S_D, isIsolatedDGonSet_iff, hD_card]
  have hmZ : ∀ ξ : DiscreteLoop G, Measurable (Z ξ) := fun ξ ↦ measurable_pi_apply ξ
  have hmE₁_blk : MeasurableSet[TauCeti.Probability.blockSigma Z U₁] E₁ := by
    have heq : E₁ = ⋂ ξ ∈ U₁, {ω | Z ξ ω = 0} := by
      ext ω
      simp only [E₁, U₁, Z, Set.mem_ofPred_eq, isIsolatedSet_iff, Set.mem_iInter]
      exact ⟨fun h ξ hnot ↦ Nat.eq_zero_of_not_pos fun hp ↦ hnot (h ξ hp),
        fun h ξ hp ↦ by by_contra hnot; exact hp.ne' (h ξ hnot)⟩
    rw [heq]
    exact MeasurableSet.biInter (Set.to_countable _) fun ξ hξ ↦
      (TauCeti.Probability.measurable_blockSigma_of_mem hξ) (MeasurableSet.singleton 0)
  have hmS_D : MeasurableSet S_D := by
    have heq : S_D = ⋃ ξ ∈ {ξ : DiscreteLoop (G.induce (D : Set (Fin n))) |
        IsSpanningPolygon Finset.univ ξ},
        ({η : LoopConfig (G.induce (D : Set (Fin n))) | η ξ = 1} ∩
          ⋂ ζ ∈ ({ξ}ᶜ : Set (DiscreteLoop (G.induce (D : Set (Fin n))))), {η | η ζ = 0}) := by
      ext η
      simp only [S_D, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_singleton_iff, exists_prop]
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable _) fun ξ _ ↦
      ((measurable_pi_apply ξ) (MeasurableSet.singleton 1)).inter
        (MeasurableSet.biInter (Set.to_countable _) fun ζ _ ↦
          (measurable_pi_apply ζ) (MeasurableSet.singleton 0))
  have hm_rest_blk : Measurable[TauCeti.Probability.blockSigma Z U₂]
      (fun ω : LoopConfig G ↦ restrictLoopConfig D ω) :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z U₂) _ _ fun ζ ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := U₂)
        (i := DiscreteLoop.ofInduce ζ) (DiscreteLoop.vertices_ofInduce_subset ζ)
  have hmE₂_blk : MeasurableSet[TauCeti.Probability.blockSigma Z U₂] E₂ := hm_rest_blk hmS_D
  have hdisj_U : Disjoint U₁ U₂ := by
    rw [Set.disjoint_iff]
    rintro ξ ⟨h1, h2⟩
    exact h1 (Or.inl h2)
  have hind_blk : Indep (TauCeti.Probability.blockSigma Z U₁)
      (TauCeti.Probability.blockSigma Z U₂) μ :=
    TauCeti.Probability.indep_blockSigma_of_disjoint
      (iIndepFun_poissonLoopEnsemble G _ _ α) hmZ hdisj_U
  change μ.real {ω | IsIsolatedDGonSet G d ω D} = _
  rw [hE_eq, measureReal_def, (Indep_iff _ _ _).mp hind_blk _ _ hmE₁_blk hmE₂_blk,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  -- Compute `μ.real E₁`
  have hE₁_val : μ.real E₁ = expGammaMoment α n κ d * (κ / ((d : ℝ) + κ)) ^ α := by
    let fD : Fin 1 → Finset (Fin n) := fun _ ↦ D
    have hdisj_f : Pairwise fun i j : Fin 1 ↦ Disjoint (fD i) (fD j) := fun i j hij ↦
      (hij (Subsingleton.elim i j)).elim
    have hE₁_eq : E₁ = {ω | ∀ i : Fin 1, IsIsolatedSet G ω (fD i)} := by
      ext ω; simp [E₁, fD]
    dsimp only [μ]
    rw [hE₁_eq, completeLoopEnsemble_def]
    have hprob := prob_forall_isIsolatedSet_completeGraph (X := Fin n) hα hκ hdisj_f
    simp only [Fintype.card_fin, Fin.prod_univ_one, Fin.sum_univ_one, fD, hD_card] at hprob
    have hd_le : d ≤ n := hD_card ▸ (by simpa using Finset.card_le_univ D)
    rw [hprob, mul_div_assoc, expGammaMoment_sub_div_self hα hκ hd_le]
  -- Compute `μ.real E₂` via `hasLaw_restrictLoopConfig` and `prob_singleSpanningPolygonEvent`
  have hE₂_val : μ.real E₂ =
      (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
        (SingleSpanningPolygonEvent (Fin d)) := by
    have hlaw := hasLaw_restrictLoopConfig G (unitConductance (Fin n)) (constKilling (Fin n) κ) α D
    have hmap := hlaw.measureReal_eq (p := fun η ↦ η ∈ S_D) hmS_D
    dsimp only [μ]
    rw [completeLoopEnsemble_def, show E₂ = {ω | restrictLoopConfig D ω ∈ S_D} from rfl, hmap]
    change (fun G₁ : SimpleGraph D ↦
        (poissonLoopEnsemble G₁ (restrictedConductance (unitConductance (Fin n)) D)
          (restrictedKilling (unitConductance (Fin n)) (constKilling (Fin n) κ) D) α).real
        {η : LoopConfig G₁ | ∃ ξ : DiscreteLoop G₁,
          IsSpanningPolygon Finset.univ ξ ∧ η ξ = 1 ∧ ∀ ζ ≠ ξ, η ζ = 0})
      (G.induce (D : Set (Fin n))) = _
    rw [induce_completeGraph (Fin n) D, restrictedConductance_unitConductance,
      restrictedKilling_constKilling, Fintype.card_fin, hD_card]
    dsimp only
    let eD : D ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hD_card])
    have hκ'_pos : 0 < (n : ℝ) - (d : ℝ) + κ := by
      have : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hD_card ▸ (by simpa using Finset.card_le_univ D))
      linarith
    have hsp_D :
        (poissonLoopEnsemble (SimpleGraph.completeGraph D)
            (unitConductance D) (constKilling D ((n : ℝ) - (d : ℝ) + κ)) α).real
          (SingleSpanningPolygonEvent D) =
        α * ((d - 1).factorial : ℝ) * (1 / ((d : ℝ) - 1 + ((n : ℝ) - (d : ℝ) + κ))) ^ d *
          Real.exp (-α * (loopMeasure (SimpleGraph.completeGraph D)
            (unitConductance D) (constKilling D ((n : ℝ) - (d : ℝ) + κ)) Set.univ).toReal) := by
      -- Map along graph isomorphism `eD : D ≃ Fin d`
      let mapLoop : DiscreteLoop (SimpleGraph.completeGraph D) ≃
          DiscreteLoop (SimpleGraph.completeGraph (Fin d)) :=
        { toFun := fun ξ ↦ DiscreteLoop.mk (ξ.toCycle.map eD)
            ⟨by simpa using ξ.toCycle_ne_nil,
             (Cycle.chain_map eD).mpr (ξ.chain_adj.imp fun a b h ↦ eD.injective.ne h)⟩
          invFun := fun ξ ↦ DiscreteLoop.mk (ξ.toCycle.map eD.symm)
            ⟨by simpa using ξ.toCycle_ne_nil,
             (Cycle.chain_map eD.symm).mpr (ξ.chain_adj.imp fun a b h ↦ eD.symm.injective.ne h)⟩
          left_inv := fun ξ ↦ by
            apply DiscreteLoop.ext
            rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
            rw [Cycle.mk_eq_coe] at hl
            simp [← hl]
          right_inv := fun ξ ↦ by
            apply DiscreteLoop.ext
            rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
            rw [Cycle.mk_eq_coe] at hl
            simp [← hl] }
      have hlw_eq : ∀ ξ : DiscreteLoop (SimpleGraph.completeGraph D),
          loopWeight (unitConductance (Fin d)) (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ))
              (mapLoop ξ) =
            loopWeight (unitConductance D) (constKilling D ((n : ℝ) - (d : ℝ) + κ)) ξ := by
        intro ξ
        have hper : (mapLoop ξ).period = ξ.period := by
          rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
          rw [Cycle.mk_eq_coe] at hl
          have hl' : ((l.map eD : List (Fin d)) : Cycle (Fin d)) = (mapLoop ξ).toCycle := by
            simp [mapLoop, ← hl]
          have hdiv1 : (mapLoop ξ).period ∣ ξ.period := by
            rw [← DiscreteLoop.rotate_eq_self_iff_period_dvd hl', ← List.map_rotate,
              DiscreteLoop.rotate_period_eq_self hl]
          have hdiv2 : ξ.period ∣ (mapLoop ξ).period := by
            rw [← DiscreteLoop.rotate_eq_self_iff_period_dvd hl]
            have hrot := DiscreteLoop.rotate_period_eq_self hl'
            rw [← List.map_rotate] at hrot
            exact List.map_injective_iff.mpr eD.injective hrot
          exact Nat.dvd_antisymm hdiv1 hdiv2
        have hlen : (mapLoop ξ).length = ξ.length := by
          rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
          rw [Cycle.mk_eq_coe] at hl
          simp [DiscreteLoop.length_def, mapLoop, ← hl]
        have hmul : (mapLoop ξ).multiplicity = ξ.multiplicity := by
          rw [DiscreteLoop.multiplicity_def, DiscreteLoop.multiplicity_def, hlen, hper]
        rw [loopWeight_def, loopWeight_def, hmul]
        congr 1
        rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
        rw [Cycle.mk_eq_coe] at hl
        have hl' : ((l.map eD : List (Fin d)) : Cycle (Fin d)) = (mapLoop ξ).toCycle := by
          simp [mapLoop, ← hl]
        rw [loopStepProduct_eq_prod_of_coe_eq _ _ hl', loopStepProduct_eq_prod_of_coe_eq _ _ hl]
        let eFin : Fin l.length ≃ Fin (l.map eD).length :=
          (Fin.castOrderIso (List.length_map eD).symm).toEquiv
        refine (Fintype.prod_equiv eFin _ _ fun i ↦ ?_).symm
        have h1 : (l.map eD)[(eFin i).1] = eD l[i.1] := by simp [eFin]
        have h2 : (l.map eD)[((eFin i).1 + 1) % (l.map eD).length]'(Nat.mod_lt _ (eFin i).pos) =
            eD (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) := by simp [eFin]
        rw [h1, h2, transMatrix_completeGraph_apply, transMatrix_completeGraph_apply,
          Fintype.card_fin, Fintype.card_coe, hD_card]
        simp only [eD.injective.eq_iff]
      have hsp_iff : ∀ ξ, IsSpanningPolygon Finset.univ (mapLoop ξ) ↔
          IsSpanningPolygon Finset.univ ξ := fun ξ ↦ by
        rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
        rw [Cycle.mk_eq_coe] at hl
        have hlen : (mapLoop ξ).length = ξ.length := by
          simp [DiscreteLoop.length_def, mapLoop, ← hl]
        have hv : (mapLoop ξ).vertices = Finset.univ ↔ ξ.vertices = Finset.univ := by
          constructor
          · intro h
            ext x
            have hx : eD x ∈ (mapLoop ξ).vertices := h ▸ Finset.mem_univ (eD x)
            simp only [DiscreteLoop.mem_vertices_iff, mapLoop] at hx
            obtain ⟨y, hy, hyx⟩ := Cycle.mem_map.mp hx
            simpa [eD.injective hyx] using (DiscreteLoop.mem_vertices_iff ξ y).mpr hy
          · intro h
            ext y
            have hy : eD.symm y ∈ ξ.vertices := h ▸ Finset.mem_univ (eD.symm y)
            simp only [DiscreteLoop.mem_vertices_iff, mapLoop, Finset.mem_univ, iff_true]
            exact Cycle.mem_map.mpr ⟨eD.symm y, (DiscreteLoop.mem_vertices_iff ξ _).mp hy, by simp⟩
        simp only [isSpanningPolygon_iff, hlen, hv, Finset.card_univ, Fintype.card_fin,
          Fintype.card_coe, hD_card]
      let pushCfg : LoopConfig (SimpleGraph.completeGraph D) →
          LoopConfig (SimpleGraph.completeGraph (Fin d)) := fun η ξ ↦ η (mapLoop.symm ξ)
      have hlaw_push : HasLaw pushCfg (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α)
          (poissonLoopEnsemble (SimpleGraph.completeGraph D)
            (unitConductance D) (constKilling D ((n : ℝ) - (d : ℝ) + κ)) α) := by
        refine ⟨measurable_pi_iff.mpr (fun ξ ↦ measurable_pi_apply _) |>.aemeasurable, ?_⟩
        rw [poissonLoopEnsemble_def, completeLoopEnsemble_def, poissonLoopEnsemble_def]
        rw [Measure.map_infinitePi_infinitePi_of_inj mapLoop.symm.injective]
        congr 1
        ext ξ
        have hlw' := hlw_eq (mapLoop.symm ξ)
        simp only [Equiv.apply_symm_apply] at hlw'
        simp [poissonLoopRate_def, hlw']
      have hpre : pushCfg ⁻¹' SingleSpanningPolygonEvent (Fin d) =
          SingleSpanningPolygonEvent D := by
        ext η
        simp only [Set.mem_preimage, mem_singleSpanningPolygonEvent_iff, pushCfg]
        constructor
        · rintro ⟨ξ, hξ, h1, h0⟩
          refine ⟨mapLoop.symm ξ, ?_, h1, fun ζ hne ↦ ?_⟩
          · rw [← hsp_iff, Equiv.apply_symm_apply]; exact hξ
          · simpa using h0 (mapLoop ζ) (fun heq ↦ hne (by simpa using congrArg mapLoop.symm heq))
        · rintro ⟨ξ, hξ, h1, h0⟩
          refine ⟨mapLoop ξ, (hsp_iff ξ).mpr hξ, by simpa using h1, fun ζ hne ↦ ?_⟩
          exact h0 (mapLoop.symm ζ) (fun heq ↦ hne (by simpa using congrArg mapLoop heq))
      have hmeas_sp := measurableSet_singleSpanningPolygonEvent (Fin d)
      have hprob_eq := hlaw_push.measureReal_eq
        (p := fun η ↦ η ∈ SingleSpanningPolygonEvent (Fin d)) hmeas_sp
      have hpre_eq : {η | pushCfg η ∈ SingleSpanningPolygonEvent (Fin d)} =
          SingleSpanningPolygonEvent D := hpre
      rw [hpre_eq] at hprob_eq
      change _ = (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
        (SingleSpanningPolygonEvent (Fin d)) at hprob_eq
      rw [hprob_eq, prob_singleSpanningPolygonEvent_completeLoopEnsemble hd hα hκ'_pos]
      congr 2
      have hmass_eq : completeLoopMeasure d ((n : ℝ) - (d : ℝ) + κ) Set.univ =
          loopMeasure (SimpleGraph.completeGraph D)
            (unitConductance D) (constKilling D ((n : ℝ) - (d : ℝ) + κ)) Set.univ := by
        rw [completeLoopMeasure_def, loopMeasure_apply, loopMeasure_apply]
        have heq1 : ∑' ξ : (Set.univ : Set (DiscreteLoop (SimpleGraph.completeGraph (Fin d)))),
              ENNReal.ofReal (loopWeight (unitConductance (Fin d))
                (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ)) ξ.1) =
            ∑' ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin d)),
              ENNReal.ofReal (loopWeight (unitConductance (Fin d))
                (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ)) ξ) :=
          tsum_univ fun ξ ↦ ENNReal.ofReal (loopWeight (unitConductance (Fin d))
            (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ)) ξ)
        have heq2 : ∑' ξ : (Set.univ : Set (DiscreteLoop (SimpleGraph.completeGraph D))),
              ENNReal.ofReal (loopWeight (unitConductance D)
                (constKilling D ((n : ℝ) - (d : ℝ) + κ)) ξ.1) =
            ∑' ξ : DiscreteLoop (SimpleGraph.completeGraph D),
              ENNReal.ofReal (loopWeight (unitConductance D)
                (constKilling D ((n : ℝ) - (d : ℝ) + κ)) ξ) :=
          tsum_univ fun ξ ↦ ENNReal.ofReal (loopWeight (unitConductance D)
            (constKilling D ((n : ℝ) - (d : ℝ) + κ)) ξ)
        rw [heq1, heq2, ← Equiv.tsum_eq mapLoop]
        exact tsum_congr fun ξ ↦ by rw [hlw_eq ξ]
      rw [hmass_eq]
    have hmass_eq :
        (loopMeasure (SimpleGraph.completeGraph D)
          (unitConductance D) (constKilling D ((n : ℝ) - (d : ℝ) + κ)) Set.univ).toReal =
        (completeLoopMeasure d ((n : ℝ) - (d : ℝ) + κ) Set.univ).toReal := by
      have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
      have _ : Nonempty D := Equiv.nonempty eD
      have hdetD := loopMeasure_univ_eq_neg_log_det (SimpleGraph.completeGraph D)
        (connected_completeGraph D) (unitConductance_symm D) (unitConductance_nonneg D)
        (unitConductance_pos_iff_adj D) (constKilling_nonneg D hκ'_pos.le)
        (exists_constKilling_pos D hκ'_pos)
      have hdetF := loopMeasure_univ_eq_neg_log_det (SimpleGraph.completeGraph (Fin d))
        (connected_completeGraph (Fin d)) (unitConductance_symm (Fin d))
        (unitConductance_nonneg (Fin d)) (unitConductance_pos_iff_adj (Fin d))
        (constKilling_nonneg (Fin d) hκ'_pos.le) (exists_constKilling_pos (Fin d) hκ'_pos)
      rw [completeLoopMeasure_def, hdetD, hdetF]
      congr 3
      let eD' : D ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hD_card])
      have hsub : (1 - transMatrix (unitConductance D)
            (constKilling D ((n : ℝ) - (d : ℝ) + κ))) =
          (1 - transMatrix (unitConductance (Fin d))
            (constKilling (Fin d) ((n : ℝ) - (d : ℝ) + κ))).submatrix eD' eD' := by
        ext x y
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.submatrix_apply,
          transMatrix_completeGraph_apply, Fintype.card_coe, Fintype.card_fin, hD_card,
          eD'.injective.eq_iff]
      rw [hsub, Matrix.det_submatrix_equiv_self]
    rw [show {η : LoopConfig (SimpleGraph.completeGraph D) |
        ∃ ξ : DiscreteLoop (SimpleGraph.completeGraph D),
          IsSpanningPolygon Finset.univ ξ ∧ η ξ = 1 ∧ ∀ ζ ≠ ξ, η ζ = 0} =
        SingleSpanningPolygonEvent D from rfl, hsp_D, hmass_eq,
      prob_singleSpanningPolygonEvent_completeLoopEnsemble hd hα hκ'_pos]
  rw [hE₁_val, hE₂_val]

/-- Convergence of the expected excess `E[|I_d| - |isolatedDGons|] → 0` for `2 ≤ d`. -/
theorem tendsto_integral_sub_card_isolatedDGons {d : ℕ} (hd : 2 ≤ d)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, (((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ) -
            ((isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ))
          ∂(completeLoopEnsemble n κ α))
      atTop (𝓝 0) := by
  have h1 : Tendsto
      (fun n : ℕ ↦
        ∫ ω, ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ)
          ∂(completeLoopEnsemble n κ α))
      atTop (𝓝 (α * (d : ℝ)⁻¹ * (κ / ((d : ℝ) + κ)) ^ α)) := by
    have ht := tendsto_integral_descFactorial_card_clustersOfSize hd hα hκ 1
    simpa [Nat.descFactorial_one, pow_one, one_mul] using ht
  have h2 : Tendsto
      (fun n : ℕ ↦
        ∫ ω, ((isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ)
          ∂(completeLoopEnsemble n κ α))
      atTop (𝓝 (α * (d : ℝ)⁻¹ * (κ / ((d : ℝ) + κ)) ^ α)) := by
    have hch := tendsto_choose_div_pow_div_factorial d 0
    have hm := tendsto_expGammaMoment_atTop hα κ d
    have hsp := tendsto_prob_singleSpanningPolygonEvent_div hd hα κ
    have hprod : Tendsto
        (fun n : ℕ ↦
          (((n - 0 * d).choose d : ℝ) / ((n : ℝ) ^ d / (d.factorial : ℝ))) *
            expGammaMoment α n κ d *
            ((completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
                (SingleSpanningPolygonEvent (Fin d)) /
              (α * ((d - 1).factorial : ℝ) * ((n : ℝ) ^ d)⁻¹)) *
            (α * (d : ℝ)⁻¹ * (κ / ((d : ℝ) + κ)) ^ α))
        atTop (𝓝 (1 * 1 * 1 * (α * (d : ℝ)⁻¹ * (κ / ((d : ℝ) + κ)) ^ α))) :=
      ((hch.mul hm).mul hsp).mul_const _
    simp only [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop d] with n hn
    have hfun : (fun ω ↦ ((isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ)) =
        fun ω ↦ ∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          ({ω' | IsIsolatedDGonSet (SimpleGraph.completeGraph (Fin n)) d ω' D}).indicator
            (1 : LoopConfig (SimpleGraph.completeGraph (Fin n)) → ℝ) ω := by
      ext ω
      classical
      rw [isolatedDGons_def, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      simp [Set.indicator_apply]
    rw [hfun, integral_finsetSum]
    · have hterm : ∀ D ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          ∫ ω, ({ω' | IsIsolatedDGonSet (SimpleGraph.completeGraph (Fin n)) d ω' D}).indicator
              (1 : LoopConfig (SimpleGraph.completeGraph (Fin n)) → ℝ) ω
            ∂(completeLoopEnsemble n κ α) =
          (expGammaMoment α n κ d * (κ / ((d : ℝ) + κ)) ^ α) *
            (completeLoopEnsemble d ((n : ℝ) - (d : ℝ) + κ) α).real
              (SingleSpanningPolygonEvent (Fin d)) := fun D hD ↦ by
        rw [integral_indicator_one (measurableSet_isIsolatedDGonSet _ d D)]
        exact prob_isIsolatedDGonSet_completeLoopEnsemble hd hα hκ
          (Finset.mem_powersetCard.mp hD).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_rel : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
        have : d.factorial = d * (d - 1).factorial := by
          cases d with
          | zero => omega
          | succ m => simp [Nat.factorial_succ]
        exact_mod_cast this
      have hfac1_ne : ((d - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [zero_mul, Nat.sub_zero]
      rw [hfac_rel]
      field_simp [hn_ne, hd_ne, hα.ne', hfac1_ne]
    · intro D _
      exact (integrable_const (1 : ℝ)).indicator (measurableSet_isIsolatedDGonSet _ d D)
  have hsub := h1.sub h2
  rw [sub_self] at hsub
  refine hsub.congr fun n ↦ ?_
  have hint1 : Integrable
      (fun ω ↦ ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ))
      (completeLoopEnsemble n κ α) := by
    simpa only [pow_one] using integrable_pow_card_clustersOfSize n d κ α 1
  have hint2 : Integrable
      (fun ω ↦ ((isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ))
      (completeLoopEnsemble n κ α) := by
    refine (integrable_const (((Finset.univ : Finset (Finset (Fin n))).card : ℝ))).mono'
      ((by fun_prop : Measurable fun ω ↦
        ((isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card :
          ℝ)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  exact (integral_sub hint1 hint2).symm

/-- Asymptotic equality in probability between the count `|I_d|` of size-`d` clusters and the
count of isolated `d`-gons for `2 ≤ d`: `P(|I_d| = |isolatedDGons|) → 1`. -/
theorem tendsto_prob_card_clustersOfSize_eq_card_isolatedDGons {d : ℕ} (hd : 2 ≤ d)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    Tendsto
      (fun n : ℕ ↦
        (completeLoopEnsemble n κ α).real
          {ω | (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card =
            (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card})
      atTop (𝓝 1) := by
  have hne_zero : Tendsto
      (fun n : ℕ ↦
        (completeLoopEnsemble n κ α).real
          {ω | (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card ≠
            (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card})
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ measureReal_nonneg) (fun n ↦ ?_)
      (tendsto_integral_sub_card_isolatedDGons hd hα hκ)
    let G := SimpleGraph.completeGraph (Fin n)
    let μ := completeLoopEnsemble n κ α
    let A : Set (LoopConfig G) :=
      {ω | (clustersOfSize G d ω).card ≠ (isolatedDGons G d ω).card}
    have hmA : MeasurableSet A :=
      (measurableSet_eq_fun (measurable_card_clustersOfSize G d)
        (measurable_card_isolatedDGons G d)).compl
    have hint1 : Integrable (fun ω ↦ ((clustersOfSize G d ω).card : ℝ)) μ := by
      simpa only [pow_one] using integrable_pow_card_clustersOfSize n d κ α 1
    have hint2 : Integrable (fun ω ↦ ((isolatedDGons G d ω).card : ℝ)) μ := by
      refine (integrable_const (((Finset.univ : Finset (Finset (Fin n))).card : ℝ))).mono'
        ((by fun_prop : Measurable fun ω ↦
          ((isolatedDGons G d ω).card : ℝ)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
    calc μ.real A
        = ∫ ω, A.indicator (1 : LoopConfig G → ℝ) ω ∂μ := (integral_indicator_one hmA).symm
      _ ≤ ∫ ω, (((clustersOfSize G d ω).card : ℝ) - ((isolatedDGons G d ω).card : ℝ)) ∂μ := by
          refine integral_mono ((integrable_const (1 : ℝ)).indicator hmA) (hint1.sub hint2)
            fun ω ↦ ?_
          have hle := card_isolatedDGons_le_card_clustersOfSize G (by omega : 1 ≤ d) ω
          by_cases hmem : ω ∈ A
          · rw [Set.indicator_of_mem hmem]
            have hlt : (isolatedDGons G d ω).card < (clustersOfSize G d ω).card :=
              lt_of_le_of_ne hle (Ne.symm hmem)
            have hlt' : ((isolatedDGons G d ω).card : ℝ) + 1 ≤
                ((clustersOfSize G d ω).card : ℝ) := by exact_mod_cast hlt
            change (1 : ℝ) ≤ _
            linarith
          · rw [Set.indicator_of_notMem hmem]
            have hle' : ((isolatedDGons G d ω).card : ℝ) ≤ ((clustersOfSize G d ω).card : ℝ) :=
              Nat.cast_le.mpr hle
            linarith
  have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hne_zero
  rw [sub_zero] at h1
  refine h1.congr fun n ↦ ?_
  have hm : MeasurableSet
      {ω : LoopConfig (SimpleGraph.completeGraph (Fin n)) |
        (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card =
          (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card} :=
    measurableSet_eq_fun (measurable_card_clustersOfSize _ d) (measurable_card_isolatedDGons _ d)
  have hcompl :
      {ω : LoopConfig (SimpleGraph.completeGraph (Fin n)) |
          (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card ≠
            (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card} =
      {ω | (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card =
            (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card}ᶜ := by
    ext ω; simp
  rw [hcompl, measureReal_compl hm, probReal_univ]
  ring

/-- The pushforward of `smallClusterLimitLaw α κ d` along `Nat.cast : ℕ → ℝ` wrapped as a
`ProbabilityMeasure ℝ`. -/
@[expose] noncomputable def smallClusterLimitRealProbMeasure (α κ : ℝ) (d : ℕ) (hα : 0 < α) :
    ProbabilityMeasure ℝ :=
  ⟨(smallClusterLimitLaw α κ d).map (Nat.cast : ℕ → ℝ), by
    have _ : IsProbabilityMeasure (smallClusterLimitLaw α κ d) :=
      isProbabilityMeasure_smallClusterLimitLaw hα κ d
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

/-- Unfolding equation for the underlying measure of `smallClusterLimitRealProbMeasure`. -/
theorem toMeasure_smallClusterLimitRealProbMeasure (α κ : ℝ) (d : ℕ) (hα : 0 < α) :
    (smallClusterLimitRealProbMeasure α κ d hα : Measure ℝ) =
      (smallClusterLimitLaw α κ d).map (Nat.cast : ℕ → ℝ) :=
  rfl

/-- Distribution of `|I_d|` cast to `ℝ` as a `ProbabilityMeasure ℝ`. -/
@[expose] noncomputable def clustersOfSizeRealProbMeasure (n d : ℕ) (κ α : ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨(completeLoopEnsemble n κ α).map
      (fun ω ↦ ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ)),
    (Measure.isProbabilityMeasure_map_iff
      ((by fun_prop : Measurable fun ω ↦
        ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card :
          ℝ)).aemeasurable)).mpr inferInstance⟩

/-- Unfolding equation for the underlying measure of `clustersOfSizeRealProbMeasure`. -/
theorem toMeasure_clustersOfSizeRealProbMeasure (n d : ℕ) (κ α : ℝ) :
    (clustersOfSizeRealProbMeasure n d κ α : Measure ℝ) =
      (completeLoopEnsemble n κ α).map
        (fun ω ↦ ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ)) :=
  rfl

/-- Moment determinacy of the real-cast small-cluster mixed-Poisson limit law
`(smallClusterLimitLaw α κ d).map Nat.cast` for `0 < α`, `0 < κ`, and `1 ≤ d`. -/
theorem isMomentDeterminate_map_natCast_smallClusterLimitLaw {α κ : ℝ} {d : ℕ}
    (hα : 0 < α) (hκ : 0 < κ) (hd : 1 ≤ d) :
    ProbabilityTheory.IsMomentDeterminate (smallClusterLimitRealProbMeasure α κ d hα) := by
  have hint_pow : ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ x ^ k) (smallClusterLimitRealProbMeasure α κ d hα : Measure ℝ) := by
    intro k
    rw [toMeasure_smallClusterLimitRealProbMeasure,
      integrable_map_measure (by fun_prop : Measurable fun x : ℝ ↦ x ^ k).aestronglyMeasurable
        (by fun_prop)]
    exact integrable_pow_natCast_smallClusterLimitLaw hα hκ hd k
  refine ProbabilityTheory.isMomentDeterminate_of_carleman hint_pow ?_
  let C : ℝ := ∫ m : ℕ, Real.exp (1 * (m : ℝ)) ∂(smallClusterLimitLaw α κ d)
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hC_int : Integrable (fun m : ℕ ↦ Real.exp (1 * (m : ℝ))) (smallClusterLimitLaw α κ d) :=
    integrable_exp_mul_natCast_smallClusterLimitLaw hα hκ hd 1
  refine ProbabilityTheory.satisfiesCarlemanSeries_of_le_two_mul_pow
    (m := fun k ↦ ∫ x : ℝ, x ^ k ∂(smallClusterLimitRealProbMeasure α κ d hα : Measure ℝ))
    (A := C + 1) (by positivity) fun r hr ↦ ?_
  have heven_eq : ∫ x : ℝ, x ^ (2 * r)
      ∂(smallClusterLimitRealProbMeasure α κ d hα : Measure ℝ) =
      ∫ m : ℕ, (m : ℝ) ^ (2 * r) ∂(smallClusterLimitLaw α κ d) := by
    rw [toMeasure_smallClusterLimitRealProbMeasure,
      integral_map (by fun_prop)
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ (2 * r)).aestronglyMeasurable]
  rw [heven_eq]
  refine ⟨integral_nonneg fun m ↦ by positivity, ?_⟩
  have hpow_fac : ∫ m : ℕ, (m : ℝ) ^ (2 * r) ∂(smallClusterLimitLaw α κ d) ≤
      ((2 * r).factorial : ℝ) * C := by
    have hfac_pos : (0 : ℝ) < ((2 * r).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [← div_le_iff₀' hfac_pos, ← integral_div]
    refine integral_mono
      ((integrable_pow_natCast_smallClusterLimitLaw hα hκ hd (2 * r)).div_const _)
      hC_int fun m ↦ ?_
    simpa only [one_mul] using Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) (2 * r)
  have hfac_le : ((2 * r).factorial : ℝ) ≤ (2 * (r : ℝ)) ^ (2 * r) := by
    exact_mod_cast Nat.factorial_le_pow (2 * r)
  have hC_le : C ≤ (C + 1) ^ (2 * r) := by
    have h1 : (1 : ℝ) ≤ C + 1 := by linarith
    have h2 : C + 1 ≤ (C + 1) ^ (2 * r) :=
      le_self_pow₀ h1 (by omega : 2 * r ≠ 0)
    linarith
  calc ∫ m : ℕ, (m : ℝ) ^ (2 * r) ∂(smallClusterLimitLaw α κ d)
      ≤ ((2 * r).factorial : ℝ) * C := hpow_fac
    _ ≤ (2 * (r : ℝ)) ^ (2 * r) * (C + 1) ^ (2 * r) :=
        mul_le_mul hfac_le hC_le hC_nn (by positivity)
    _ = ((C + 1) * (2 * (r : ℝ))) ^ (2 * r) := by rw [← mul_pow, mul_comm]

/-- Weak convergence of `|I_d|` (cast to `ℝ`) in `ProbabilityMeasure ℝ` to
`(smallClusterLimitLaw α κ d).map Nat.cast` for `2 ≤ d`, `0 < α`, `0 < κ`. -/
theorem tendsto_clustersOfSizeRealProbMeasure {d : ℕ} (hd : 2 ≤ d)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ clustersOfSizeRealProbMeasure n d κ α) atTop
      (𝓝 (smallClusterLimitRealProbMeasure α κ d hα)) := by
  refine ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminate
    (isMomentDeterminate_map_natCast_smallClusterLimitLaw hα hκ (by omega : 1 ≤ d))
    (fun k ↦ Eventually.of_forall fun n ↦ ?_) (fun k ↦ ?_)
  · have hm_real : Measurable (fun ω : LoopConfig (SimpleGraph.completeGraph (Fin n)) ↦
        ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ)) :=
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_card_clustersOfSize _ d)
    rw [toMeasure_clustersOfSizeRealProbMeasure,
      integrable_map_measure (by fun_prop : Measurable fun x : ℝ ↦ x ^ k).aestronglyMeasurable
        hm_real.aemeasurable]
    exact integrable_pow_card_clustersOfSize n d κ α k
  · rw [toMeasure_smallClusterLimitRealProbMeasure,
      integral_map (by fun_prop) (by fun_prop : Continuous fun x : ℝ ↦ x ^ k).aestronglyMeasurable]
    refine (tendsto_integral_pow_card_clustersOfSize hd hα hκ k).congr fun n ↦ ?_
    have hm_real : Measurable (fun ω : LoopConfig (SimpleGraph.completeGraph (Fin n)) ↦
        ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ)) :=
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_card_clustersOfSize _ d)
    rw [toMeasure_clustersOfSizeRealProbMeasure,
      integral_map hm_real.aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ k).aestronglyMeasurable]

/-- Continuous hat function on `ℝ` supported in `[k - 1/2, k + 1/2]` equal to `1` at `k` and `0`
at all other natural numbers. -/
private noncomputable def natHatBCF (k : ℕ) : ℝ →ᵇ ℝ :=
  ⟨⟨fun x : ℝ ↦ max 0 (1 - 2 * |x - (k : ℝ)|),
    continuous_const.max (continuous_const.sub
      (continuous_const.mul (continuous_id.sub continuous_const).abs))⟩,
    ⟨1, fun x y ↦ by
      have h01 : ∀ z : ℝ, 0 ≤ max (0 : ℝ) (1 - 2 * |z - (k : ℝ)|) ∧
          max (0 : ℝ) (1 - 2 * |z - (k : ℝ)|) ≤ 1 := fun z ↦
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (z - (k : ℝ))])⟩
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(h01 x).1, (h01 y).2], by linarith [(h01 x).2, (h01 y).1]⟩⟩⟩

private lemma natHatBCF_natCast (k m : ℕ) :
    natHatBCF k (m : ℝ) = if m = k then (1 : ℝ) else 0 := by
  change max (0 : ℝ) (1 - 2 * |(m : ℝ) - (k : ℝ)|) = _
  by_cases h : m = k
  · subst h
    simp
  · rw [ite_eq_right h, max_eq_left_iff]
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    linarith

/-- Pointwise PMF limit for `|I_d|` (`2 ≤ d`) in terms of the scaled mixing rate `(α / d) H_α`:
`P(|I_d| = k) → E[(((α / d) H_α)^k / k!) * exp(-((α / d) H_α))]`. -/
theorem tendsto_prob_card_clustersOfSize_eq {d : ℕ} (hd : 2 ≤ d)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (completeLoopEnsemble n κ α).real
          {ω | (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card = k})
      atTop
      (𝓝 (∫ z, (((α / (d : ℝ)) * smallClusterRateVar κ d z) ^ k / (k.factorial : ℝ) *
        Real.exp (-((α / (d : ℝ)) * smallClusterRateVar κ d z)))
        ∂(ProbabilityTheory.gammaMeasure α 1))) := by
  rw [← smallClusterLimitLaw_real_singleton hα κ (by omega) k]
  have hweak := (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_clustersOfSizeRealProbMeasure hd hα hκ)) (natHatBCF k)
  have hrhs : ∫ x, natHatBCF k x ∂(smallClusterLimitRealProbMeasure α κ d hα : Measure ℝ) =
      (smallClusterLimitLaw α κ d).real {k} := by
    rw [toMeasure_smallClusterLimitRealProbMeasure,
      integral_map (by fun_prop) (natHatBCF k).continuous.aestronglyMeasurable]
    simp_rw [natHatBCF_natCast]
    have hind : (fun m : ℕ ↦ if m = k then (1 : ℝ) else 0) =
        ({k} : Set ℕ).indicator (1 : ℕ → ℝ) := by
      ext m; simp [Set.indicator_apply]
    rw [hind, integral_indicator_one (MeasurableSet.singleton k)]
  rw [hrhs] at hweak
  refine hweak.congr fun n ↦ ?_
  have hm_real : Measurable (fun ω : LoopConfig (SimpleGraph.completeGraph (Fin n)) ↦
      ((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card : ℝ)) :=
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_card_clustersOfSize _ d)
  rw [toMeasure_clustersOfSizeRealProbMeasure,
    integral_map hm_real.aemeasurable (natHatBCF k).continuous.aestronglyMeasurable]
  simp_rw [natHatBCF_natCast]
  have hind : (fun ω ↦ if (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card = k
      then (1 : ℝ) else 0) =
      ({ω | (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card = k}).indicator
        (1 : LoopConfig (SimpleGraph.completeGraph (Fin n)) → ℝ) := by
    ext ω; simp [Set.indicator_apply]
  rw [hind, integral_indicator_one
    (measurableSet_eq_fun (measurable_card_clustersOfSize _ d) measurable_const)]

/-- Pointwise PMF limit for `|I_d|` at `α = 1` (`2 ≤ d`, `0 < κ`), expressed as a `[0, 1]`
density integral with scaled Poisson rate `x / d`. -/
theorem tendsto_prob_card_clustersOfSize_eq_one {d : ℕ} (hd : 2 ≤ d)
    {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (completeLoopEnsemble n κ 1).real
          {ω | (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card = k})
      atTop
      (𝓝 (∫ x in (0 : ℝ)..1,
        ((x / (d : ℝ)) ^ k / (k.factorial : ℝ) * Real.exp (-(x / (d : ℝ))) *
          (κ / (d : ℝ)) * x ^ (κ / (d : ℝ) - 1)))) := by
  rw [← smallClusterLimitLaw_one_real_singleton hκ (by omega) k,
    smallClusterLimitLaw_real_singleton one_pos κ (by omega) k]
  exact tendsto_prob_card_clustersOfSize_eq hd one_pos hκ k

/-- Distribution of `|I_d|` as a `ProbabilityMeasure ℕ`. -/
@[expose] noncomputable def clustersOfSizeProbMeasure (n d : ℕ) (κ α : ℝ) : ProbabilityMeasure ℕ :=
  ⟨(completeLoopEnsemble n κ α).map
      (fun ω ↦ (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_card_clustersOfSize _ d).aemeasurable).mpr inferInstance⟩

/-- Unfolding equation for the underlying measure of `clustersOfSizeProbMeasure`. -/
theorem toMeasure_clustersOfSizeProbMeasure (n d : ℕ) (κ α : ℝ) :
    (clustersOfSizeProbMeasure n d κ α : Measure ℕ) =
      (completeLoopEnsemble n κ α).map
        (fun ω ↦ (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card) :=
  rfl

/-- Distribution of the isolated `d`-gon count `|isolatedDGons|` as a `ProbabilityMeasure ℕ`. -/
@[expose] noncomputable def isolatedDGonsProbMeasure (n d : ℕ) (κ α : ℝ) : ProbabilityMeasure ℕ :=
  ⟨(completeLoopEnsemble n κ α).map
      (fun ω ↦ (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_card_isolatedDGons _ d).aemeasurable).mpr inferInstance⟩

/-- Unfolding equation for the underlying measure of `isolatedDGonsProbMeasure`. -/
theorem toMeasure_isolatedDGonsProbMeasure (n d : ℕ) (κ α : ℝ) :
    (isolatedDGonsProbMeasure n d κ α : Measure ℕ) =
      (completeLoopEnsemble n κ α).map
        (fun ω ↦ (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card) :=
  rfl

/-- Mixed-Poisson small-cluster limit law wrapped as a `ProbabilityMeasure ℕ`. -/
@[expose] noncomputable def smallClusterLimitProbMeasure (α κ : ℝ) (d : ℕ) (hα : 0 < α) :
    ProbabilityMeasure ℕ :=
  ⟨smallClusterLimitLaw α κ d, isProbabilityMeasure_smallClusterLimitLaw hα κ d⟩

/-- Unfolding equation for the underlying measure of `smallClusterLimitProbMeasure`. -/
theorem toMeasure_smallClusterLimitProbMeasure (α κ : ℝ) (d : ℕ) (hα : 0 < α) :
    (smallClusterLimitProbMeasure α κ d hα : Measure ℕ) = smallClusterLimitLaw α κ d :=
  rfl

/-- Weak convergence on `ℕ` from pointwise convergence of singleton masses (Scheffé's lemma for
discrete probability measures on `ℕ`). -/
private lemma tendsto_probabilityMeasure_nat_of_singleton {μs : ℕ → ProbabilityMeasure ℕ}
    {μ : ProbabilityMeasure ℕ}
    (hsing : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (μs n : Measure ℕ).real {k}) atTop
      (𝓝 ((μ : Measure ℕ).real {k}))) :
    Tendsto μs atTop (𝓝 μ) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by positivity
  have hsum_one : HasSum (fun k : ℕ ↦ (μ : Measure ℕ).real {k}) 1 := by
    have htsum_enn : ∑' k : ℕ, (μ : Measure ℕ) {k} = 1 := by
      have huniv : (Set.univ : Set ℕ) = ⋃ k : ℕ, ({k} : Set ℕ) := by ext k; simp
      rw [← measure_univ (μ := (μ : Measure ℕ)), huniv,
        measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
          (fun _ ↦ MeasurableSet.singleton _)]
    have hsumm : Summable (fun k : ℕ ↦ (μ : Measure ℕ).real {k}) := by
      refine ENNReal.summable_toReal ?_
      rw [htsum_enn]; exact ENNReal.one_ne_top
    have htsum_real : ∑' k : ℕ, (μ : Measure ℕ).real {k} = 1 := by
      have := congrArg ENNReal.toReal htsum_enn
      rw [ENNReal.toReal_one, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)] at this
      exact this
    exact htsum_real ▸ hsumm.hasSum
  obtain ⟨K, hK⟩ := (hsum_one.tendsto_sum_nat.eventually
    (lt_mem_nhds
      (show 1 - ε / (4 * M) < 1 by linarith [div_pos hε (by positivity : 0 < 4 * M)]))).exists
  have hfin_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range K, (μs n : Measure ℕ).real {k})
      atTop (𝓝 (∑ k ∈ Finset.range K, (μ : Measure ℕ).real {k})) :=
    tendsto_finset_sum_local _ fun k _ ↦ hsing k
  have hf_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range K, (μs n : Measure ℕ).real {k} * f k)
      atTop (𝓝 (∑ k ∈ Finset.range K, (μ : Measure ℕ).real {k} * f k)) :=
    tendsto_finset_sum_local _ fun k _ ↦ (hsing k).mul_const (f k)
  have hev1 := hfin_lim.eventually (lt_mem_nhds hK)
  have hev2 := (Metric.tendsto_nhds.mp hf_lim) (ε / 2) (by positivity)
  filter_upwards [hev1, hev2] with n hn_tail hn_fin
  have htail_bound : ∀ (ν : ProbabilityMeasure ℕ),
      |∫ k, f k ∂(ν : Measure ℕ) - ∑ k ∈ Finset.range K, (ν : Measure ℕ).real {k} * f k| ≤
        ‖f‖ * (1 - ∑ k ∈ Finset.range K, (ν : Measure ℕ).real {k}) := by
    intro ν
    have hS_meas : MeasurableSet (Finset.range K : Set ℕ) := MeasurableSet.of_discrete
    have hsplit : ∫ k, f k ∂(ν : Measure ℕ) =
        (∫ k in (Finset.range K : Set ℕ), f k ∂(ν : Measure ℕ)) +
          ∫ k in (Finset.range K : Set ℕ)ᶜ, f k ∂(ν : Measure ℕ) :=
      (integral_add_compl hS_meas (f.integrable _)).symm
    have hfin_eq : ∫ k in (Finset.range K : Set ℕ), f k ∂(ν : Measure ℕ) =
        ∑ k ∈ Finset.range K, (ν : Measure ℕ).real {k} * f k := by
      rw [setIntegral_finset (Finset.range K) (f.integrable _).integrableOn]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_mul]
    rw [hsplit, hfin_eq, add_sub_cancel_left]
    calc |∫ k in (Finset.range K : Set ℕ)ᶜ, f k ∂(ν : Measure ℕ)|
        = ‖∫ k in (Finset.range K : Set ℕ)ᶜ, f k ∂(ν : Measure ℕ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * (ν : Measure ℕ).real (Finset.range K : Set ℕ)ᶜ := by
          simpa [mul_comm] using norm_integral_le_of_norm_le_const
            (μ := (ν : Measure ℕ).restrict (Finset.range K : Set ℕ)ᶜ)
            (C := ‖f‖) (ae_of_all _ fun k ↦ f.norm_coe_le_norm k)
      _ = ‖f‖ * (1 - ∑ k ∈ Finset.range K, (ν : Measure ℕ).real {k}) := by
          congr 1
          rw [measureReal_compl hS_meas, probReal_univ,
            show (Finset.range K : Set ℕ) = ⋃ k ∈ Finset.range K, ({k} : Set ℕ) by
              ext k; simp,
            measureReal_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
              (fun _ _ ↦ MeasurableSet.singleton _)]
  have hb1 := htail_bound (μs n)
  have hb2 := htail_bound μ
  have h1_lt : 1 - ∑ k ∈ Finset.range K, (μs n : Measure ℕ).real {k} < ε / (4 * M) := by linarith
  have h2_lt : 1 - ∑ k ∈ Finset.range K, (μ : Measure ℕ).real {k} < ε / (4 * M) := by linarith
  have hnorm_le : ‖f‖ ≤ M := by dsimp [M]; linarith
  have hb1' : |∫ k, f k ∂(μs n : Measure ℕ) -
      ∑ k ∈ Finset.range K, (μs n : Measure ℕ).real {k} * f k| ≤ ε / 4 := by
    calc _ ≤ ‖f‖ * (1 - ∑ k ∈ Finset.range K, (μs n : Measure ℕ).real {k}) := hb1
      _ ≤ M * (ε / (4 * M)) :=
          mul_le_mul hnorm_le h1_lt.le (by
            have : ∑ k ∈ Finset.range K, (μs n : Measure ℕ).real {k} ≤ 1 := by
              rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
                (fun _ _ ↦ MeasurableSet.singleton _)]
              exact measureReal_le_one
            linarith) hM.le
      _ = ε / 4 := by field_simp [hM.ne']
  have hb2' : |∫ k, f k ∂(μ : Measure ℕ) -
      ∑ k ∈ Finset.range K, (μ : Measure ℕ).real {k} * f k| ≤ ε / 4 := by
    calc _ ≤ ‖f‖ * (1 - ∑ k ∈ Finset.range K, (μ : Measure ℕ).real {k}) := hb2
      _ ≤ M * (ε / (4 * M)) :=
          mul_le_mul hnorm_le h2_lt.le (by
            have : ∑ k ∈ Finset.range K, (μ : Measure ℕ).real {k} ≤ 1 := by
              rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
                (fun _ _ ↦ MeasurableSet.singleton _)]
              exact measureReal_le_one
            linarith) hM.le
      _ = ε / 4 := by field_simp [hM.ne']
  rw [Real.dist_eq] at hn_fin ⊢
  calc |∫ k, f k ∂(μs n : Measure ℕ) - ∫ k, f k ∂(μ : Measure ℕ)|
      ≤ |∫ k, f k ∂(μs n : Measure ℕ) - ∑ k ∈ Finset.range K, (μs n : Measure ℕ).real {k} * f k| +
        |∑ k ∈ Finset.range K, (μs n : Measure ℕ).real {k} * f k -
          ∑ k ∈ Finset.range K, (μ : Measure ℕ).real {k} * f k| +
        |∑ k ∈ Finset.range K, (μ : Measure ℕ).real {k} * f k - ∫ k, f k ∂(μ : Measure ℕ)| := by
        have htri1 := abs_sub_le (∫ k, f k ∂(μs n : Measure ℕ))
          (∑ k ∈ Finset.range K, (μs n : Measure ℕ).real {k} * f k)
          (∫ k, f k ∂(μ : Measure ℕ))
        have htri2 := abs_sub_le (∑ k ∈ Finset.range K, (μs n : Measure ℕ).real {k} * f k)
          (∑ k ∈ Finset.range K, (μ : Measure ℕ).real {k} * f k)
          (∫ k, f k ∂(μ : Measure ℕ))
        linarith
    _ < ε := by
        rw [abs_sub_comm (∑ k ∈ Finset.range K, (μ : Measure ℕ).real {k} * f k)]
        linarith

/-- Convergence in distribution on `ℕ` of the size-`d` cluster count `|I_d|` (`2 ≤ d`) to the
mixed-Poisson law `smallClusterLimitLaw α κ d` with mixing rate `(α / d) H_α`. -/
theorem tendsto_clustersOfSizeProbMeasure {d : ℕ} (hd : 2 ≤ d)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ clustersOfSizeProbMeasure n d κ α) atTop
      (𝓝 (smallClusterLimitProbMeasure α κ d hα)) := by
  refine tendsto_probabilityMeasure_nat_of_singleton fun k ↦ ?_
  rw [toMeasure_smallClusterLimitProbMeasure, smallClusterLimitLaw_real_singleton hα κ (by omega) k]
  refine (tendsto_prob_card_clustersOfSize_eq hd hα hκ k).congr fun n ↦ ?_
  rw [toMeasure_clustersOfSizeProbMeasure, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_card_clustersOfSize _ d) (MeasurableSet.singleton k)]
  rfl

/-- Convergence in distribution on `ℕ` of the isolated `d`-gon count `|isolatedDGons|` (`2 ≤ d`) to
`smallClusterLimitLaw α κ d`. -/
theorem tendsto_isolatedDGonsProbMeasure {d : ℕ} (hd : 2 ≤ d)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ isolatedDGonsProbMeasure n d κ α) atTop
      (𝓝 (smallClusterLimitProbMeasure α κ d hα)) := by
  refine tendsto_probabilityMeasure_nat_of_singleton fun k ↦ ?_
  rw [toMeasure_smallClusterLimitProbMeasure, smallClusterLimitLaw_real_singleton hα κ (by omega) k]
  have hcl := tendsto_prob_card_clustersOfSize_eq hd hα hκ k
  have hdiff_zero : Tendsto
      (fun n : ℕ ↦
        (completeLoopEnsemble n κ α).real
            {ω | (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card = k} -
          (completeLoopEnsemble n κ α).real
            {ω | (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card = k})
      atTop (𝓝 0) := by
    have hne : Tendsto
        (fun n : ℕ ↦
          (completeLoopEnsemble n κ α).real
            {ω | (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card ≠
              (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card})
        atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_prob_card_clustersOfSize_eq_card_isolatedDGons hd hα hκ)
      rw [sub_self] at h1
      refine h1.congr fun n ↦ ?_
      have hm := measurableSet_eq_fun (measurable_card_clustersOfSize
        (SimpleGraph.completeGraph (Fin n)) d) (measurable_card_isolatedDGons _ d)
      have hc : {ω : LoopConfig (SimpleGraph.completeGraph (Fin n)) |
          (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card ≠
            (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card} =
          {ω | (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card =
            (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card}ᶜ := by
        ext ω; simp
      rw [hc, measureReal_compl hm, probReal_univ]
    refine squeeze_zero_norm (fun n ↦ ?_) hne
    rw [Real.norm_eq_abs, abs_le]
    let μ := completeLoopEnsemble n κ α
    let A : Set _ := {ω | (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card = k}
    let B : Set _ := {ω | (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card = k}
    let D : Set _ := {ω | (clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card ≠
      (isolatedDGons (SimpleGraph.completeGraph (Fin n)) d ω).card}
    have hA_le : μ.real A ≤ μ.real B + μ.real D := by
      have hsub : A ⊆ B ∪ D := fun ω hA ↦ by
        by_cases h : (clustersOfSize _ d ω).card = (isolatedDGons _ d ω).card
        · exact Or.inl (h.trans hA)
        · exact Or.inr h
      calc μ.real A ≤ μ.real (B ∪ D) := measureReal_mono hsub
        _ ≤ μ.real B + μ.real D := measureReal_union_le B D
    have hB_le : μ.real B ≤ μ.real A + μ.real D := by
      have hsub : B ⊆ A ∪ D := fun ω hB ↦ by
        by_cases h : (clustersOfSize _ d ω).card = (isolatedDGons _ d ω).card
        · exact Or.inl (h.symm.trans hB)
        · exact Or.inr h
      calc μ.real B ≤ μ.real (A ∪ D) := measureReal_mono hsub
        _ ≤ μ.real A + μ.real D := measureReal_union_le A D
    exact ⟨by linarith, by linarith⟩
  have hsum := hdiff_zero.add hcl
  rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [sub_add_cancel, toMeasure_isolatedDGonsProbMeasure, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_card_isolatedDGons _ d) (MeasurableSet.singleton k)]
  rfl

/-- Direct counterexample on `K_n` to the unscaled mixed-Poisson rate `H_α`: at
`(α, κ, d, k) = (1, 2, 2, 0)`, the probability `P(|I_2| = 0)` converges to `2 (1 - e^(-1/2))`,
strictly differing from the unscaled expectation `E[exp(-H_1)] = 1 - e^(-1)`. -/
theorem not_tendsto_prob_card_clustersOfSize_two_unscaled :
    ¬ Tendsto
      (fun n : ℕ ↦
        (completeLoopEnsemble n 2 1).real
          {ω | (clustersOfSize (SimpleGraph.completeGraph (Fin n)) 2 ω).card = 0})
      atTop
      (𝓝 (∫ z, Real.exp (-(smallClusterRateVar 2 2 z)) ∂(ProbabilityTheory.gammaMeasure 1 1))) := by
  intro hunscaled
  have hscaled := tendsto_prob_card_clustersOfSize_eq (d := 2) (by decide) one_pos
    (by norm_num : (0 : ℝ) < 2) 0
  rw [← smallClusterLimitLaw_real_singleton one_pos 2 (by decide : 1 ≤ 2) 0] at hscaled
  exact smallClusterLimitLaw_one_two_two_zero_ne_unscaled (tendsto_nhds_unique hscaled hunscaled)

end SmallClusterDistribution

end Papers.arxiv_2504_16976
