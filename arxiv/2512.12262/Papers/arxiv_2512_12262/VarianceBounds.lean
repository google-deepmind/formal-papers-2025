module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Camellini, Wissam Ghantous,
   Andrea M. Lanocita, Layna E. Mangiapanello, Steven J. Miller, Garrett Tresch, Elif Z.
   Yildirim, "On a Roll Again: Analysis of a Dice Removal Game", arXiv:2512.12262,
   https://arxiv.org/abs/2512.12262v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.PositiveAssociation
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2512_12262.ExpectedValueBounds
public import Papers.arxiv_2512_12262.MarkovianApproach
public import Papers.arxiv_2512_12262.SeriesAndGeneratingFunctions
public import Papers.arxiv_2512_12262.SubsequentThrows

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance Bounds, Positive Association, and Cross-Approach Equivalence

This module formalizes the variance bounds, association inequalities, graphical bound comparison,
and cross-approach moment equivalence of Camellini, Ghantous, Lanocita, Mangiapanello, Miller,
Tresch, and Yildirim, *On a Roll Again: Analysis of a Dice Removal Game* (`arXiv:2512.12262v3`).
All proofs are carried out in Lean with standard axioms.

Specifically, we establish:
1. Elementary second-moment and variance bounds for $Y_n^s = \max_{1 \le i \le n} Z_i^s$ under
   $0 < n \le s$ (Appendix C, Proposition C.2), together with the $O(s^2)$ asymptotic bound in
   the number of faces $s$ for fixed $n$.
2. Non-negativity of the covariance of coordinatewise non-decreasing functions of independent
   random variables (Section 5.2, Lemma 5.2; Esary–Proschan–Walkup positive association).
3. Subadditivity of the variance of the maximum of independent square-integrable random variables
   $\mathrm{Var}(\max_{i \le n} Z_i) \le \sum_{i=1}^n \mathrm{Var}(Z_i)$ (Section 5.2, Lemma 5.3)
   and the sharp linear-in-$n$ upper bound $\mathrm{Var}(Y_n^s) \le n s (s - 1)$ (Section 5.2,
   Proposition 5.4).
4. The algebraic comparison $n s (s - 1) \le s^2 (2n - 1) - n s$ (strict for $n \ge 2$) illustrated
   in Figure 2, the exact identification of the Markovian absorption moments (Section 4) with the
   order-statistic moments of `maxThrow` (Section 3), and the Section 1 summary bounds on the
   expected number of turns and variance.

## Main declarations

* `Papers.arxiv_2512_12262.secondMoment_maxThrow_elementary_bounds`,
  `Papers.arxiv_2512_12262.variance_maxThrow_elementary_bounds`,
  `Papers.arxiv_2512_12262.variance_maxThrow_isBigO_faces`: elementary second-moment and variance
  bounds and $O(s^2)$ asymptotic bound in the number of faces.
* `Papers.arxiv_2512_12262.covariance_nonneg_of_iIndepFun_monotone`: Esary–Proschan–Walkup
  non-negativity of covariance for monotone functions of independent random variables.
* `Papers.arxiv_2512_12262.variance_maxThrow_le_sum`: subadditivity of variance for the maximum
  of independent square-integrable random variables.
* `Papers.arxiv_2512_12262.variance_maxThrow_le_mul_of_pos`,
  `Papers.arxiv_2512_12262.variance_maxThrow_le_mul`,
  `Papers.arxiv_2512_12262.variance_maxThrow_isBigO_dice`: sharp linear-in-$n$ upper bound
  $\mathrm{Var}(Y_n^s) \le n s (s - 1)$ and $O(n)$ asymptotic bound in the number of dice.
* `Papers.arxiv_2512_12262.linear_var_bound_le_elementary`,
  `Papers.arxiv_2512_12262.linear_var_bound_lt_elementary`: analytical comparison between the
  linear-in-$n$ bound $n s (s - 1)$ and the elementary bound $s^2 (2n - 1) - n s$.
* `Papers.arxiv_2512_12262.expectedAbsorptionTime_eq_expectedValue_maxThrow`,
  `Papers.arxiv_2512_12262.secondMomentAbsorptionTime_eq_secondMoment_maxThrow`,
  `Papers.arxiv_2512_12262.varianceAbsorptionTime_eq_variance_maxThrow`: equality of Section 4
  Markovian absorption moments and Section 3 order-statistic moments.
* `Papers.arxiv_2512_12262.game_expected_turns_bounds`,
  `Papers.arxiv_2512_12262.game_variance_turns_bounds`: Section 1 summary bounds on the expected
  number of turns and variance of the dice removal game.

## Source correspondence

* Appendix C, Proposition C.2 and asymptotic
  consequence: `secondMoment_maxThrow_elementary_bounds`, `variance_maxThrow_elementary_bounds`,
  `variance_maxThrow_isBigO_faces`.
* Section 5.2, Lemma 5.2:
  `covariance_nonneg_of_iIndepFun_monotone`.
* Section 5.2, Lemma 5.3: `variance_maxThrow_le_sum`.
* Section 5.2, Proposition 5.4 and Section 1
  asymptotic consequence: `variance_maxThrow_le_mul_of_pos`, `variance_maxThrow_le_mul`,
  `variance_maxThrow_isBigO_dice`.
* Figure 2: `linear_var_bound_le_elementary`,
  `linear_var_bound_lt_elementary`.
* Section 1 summary bounds and cross-approach equivalence:
  `expectedAbsorptionTime_eq_expectedValue_maxThrow`,
  `secondMomentAbsorptionTime_eq_secondMoment_maxThrow`,
  `varianceAbsorptionTime_eq_variance_maxThrow`, `game_expected_turns_bounds`,
  `game_variance_turns_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_12262

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Appendix C: Elementary Second-Moment and Variance Bounds -/

private theorem integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω] = ∑ i ∈ s, P[f i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Elementary two-sided second-moment bounds
$s^2 (2 - 1/s) \le \mathbb{E}[(Y_n^s)^2] \le n s^2 (2 - 1/s)$ under $0 < n \le s$
(Appendix C, Proposition C.2). -/
theorem secondMoment_maxThrow_elementary_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    (s : ℝ) ^ 2 * (2 - 1 / (s : ℝ)) ≤ P[fun ω ↦ (maxThrow Z ω) ^ 2] ∧
      P[fun ω ↦ (maxThrow Z ω) ^ 2] ≤ (n : ℝ) * (s : ℝ) ^ 2 * (2 - 1 / (s : ℝ)) := by
  have hs : 0 < s := lt_of_lt_of_le hn hns
  have hint_max_sq : Integrable (fun ω ↦ (maxThrow Z ω) ^ 2) P :=
    integrable_sq_maxThrow_of_pos hs hZ
  have hint_Z_sq : ∀ i : Fin n, Integrable (fun ω ↦ (Z i ω) ^ 2) P :=
    fun i ↦ integrable_sq_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, 1 ≤ Z i ω :=
    ae_all_iff.2 fun i ↦ ae_one_le_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
  have hlower : (s : ℝ) ^ 2 * (2 - 1 / (s : ℝ)) ≤ P[fun ω ↦ (maxThrow Z ω) ^ 2] := by
    have hae_ge : (fun ω ↦ (Z ⟨0, hn⟩ ω) ^ 2) ≤ᵐ[P] fun ω ↦ (maxThrow Z ω) ^ 2 := by
      refine hall.mono fun ω hω ↦ ?_
      dsimp only
      rw [maxThrow_apply, sq_vecMax_of_nonneg hn fun i ↦ by linarith [hω i]]
      exact le_vecMax (fun j ↦ (Z j ω) ^ 2) ⟨0, hn⟩
    have hle := integral_mono_ae (hint_Z_sq ⟨0, hn⟩) hint_max_sq hae_ge
    rwa [integral_sq_of_hasLaw_shiftedGeometricRealLaw hs (hZ ⟨0, hn⟩)] at hle
  have hupper : P[fun ω ↦ (maxThrow Z ω) ^ 2] ≤ (n : ℝ) * (s : ℝ) ^ 2 * (2 - 1 / (s : ℝ)) := by
    have hae_le : (fun ω ↦ (maxThrow Z ω) ^ 2) ≤ᵐ[P] fun ω ↦ ∑ i : Fin n, (Z i ω) ^ 2 := by
      refine hall.mono fun ω hω ↦ ?_
      dsimp only
      rw [maxThrow_apply, sq_vecMax_of_nonneg hn fun i ↦ by linarith [hω i]]
      exact vecMax_le_sum_of_nonneg fun i ↦ sq_nonneg (Z i ω)
    have hint_sum_sq : Integrable (fun ω ↦ ∑ i : Fin n, (Z i ω) ^ 2) P :=
      integrable_finset_sum_fun Finset.univ fun i _ ↦ hint_Z_sq i
    have hle := integral_mono_ae hint_max_sq hint_sum_sq hae_le
    rw [integral_finset_sum_fun Finset.univ fun i _ ↦ hint_Z_sq i] at hle
    simp_rw [integral_sq_of_hasLaw_shiftedGeometricRealLaw hs (hZ _), Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul] at hle
    linarith
  exact ⟨hlower, hupper⟩

/-- Elementary two-sided variance bounds
$s^2 - s \le \mathrm{Var}(Y_n^s) \le s^2 (2n - 1) - n s$ under $0 < n \le s$
(Appendix C, Proposition C.2, Equation `\label{eq:VarBound1}`). -/
theorem variance_maxThrow_elementary_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    (s : ℝ) ^ 2 - (s : ℝ) ≤ ProbabilityTheory.variance (maxThrow Z) P ∧
      ProbabilityTheory.variance (maxThrow Z) P ≤
        (s : ℝ) ^ 2 * (2 * (n : ℝ) - 1) - (n : ℝ) * (s : ℝ) := by
  have hs : 0 < s := lt_of_lt_of_le hn hns
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  have hlower : (s : ℝ) ^ 2 - (s : ℝ) ≤ ProbabilityTheory.variance (maxThrow Z) P := by
    rw [variance_maxThrow_eq_formula hn hns hindep hZ]
    have hp0 : (0 : ℝ) < (s : ℝ)⁻¹ := by positivity
    have hp1 : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs)
    have hbase := one_sub_div_sq_le_nonRecVarianceFormula hp0 hp1 hn
    have halg : (1 - (s : ℝ)⁻¹) / ((s : ℝ)⁻¹) ^ 2 = (s : ℝ) ^ 2 - (s : ℝ) := by
      field_simp [hs_ne]
    linarith
  have hupper : ProbabilityTheory.variance (maxThrow Z) P ≤
      (s : ℝ) ^ 2 * (2 * (n : ℝ) - 1) - (n : ℝ) * (s : ℝ) := by
    rw [variance_eq_sub (memLp_maxThrow_of_pos hs hZ)]
    have h2 := (secondMoment_maxThrow_elementary_bounds hn hns hZ).2
    have h1 := (expectedValue_maxThrow_elementary_bounds hn hns hZ).2.1
    have h1_sq : (s : ℝ) ^ 2 ≤ (P[maxThrow Z]) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h2_simp : (n : ℝ) * (s : ℝ) ^ 2 * (2 - 1 / (s : ℝ)) =
        2 * (n : ℝ) * (s : ℝ) ^ 2 - (n : ℝ) * (s : ℝ) := by
      field_simp [hs_ne]
    change P[fun ω ↦ (maxThrow Z ω) ^ 2] - (P[maxThrow Z]) ^ 2 ≤ _
    linarith
  exact ⟨hlower, hupper⟩

/-- Asymptotic growth in the number of faces $s$ for fixed $n > 0$:
$\mathrm{Var}(Y_n^s) = O(s^2)$ as $s \to \infty$ (Appendix C). -/
theorem variance_maxThrow_isBigO_faces {n : ℕ} (hn : 0 < n) :
    (fun s : ℕ ↦
      ProbabilityTheory.variance (maxThrow (canonicalGeomVars n)) (canonicalGeomSpace n s))
      =O[Filter.atTop] (fun s : ℕ ↦ (s : ℝ) ^ 2) := by
  refine IsBigO.of_bound (2 * (n : ℝ) - 1) ?_
  refine Filter.eventually_atTop.mpr ⟨n, fun s hns ↦ ?_⟩
  have hvar_nonneg : 0 ≤
      ProbabilityTheory.variance (maxThrow (canonicalGeomVars n)) (canonicalGeomSpace n s) :=
    variance_nonneg _ _
  have hvar_ub := (variance_maxThrow_elementary_bounds hn hns (iIndepFun_canonicalGeomVars n s)
    (hasLaw_canonicalGeomVars n s)).2
  have hns_nonneg : 0 ≤ (n : ℝ) * (s : ℝ) := by positivity
  rw [Real.norm_of_nonneg hvar_nonneg, Real.norm_of_nonneg (sq_nonneg (s : ℝ))]
  linarith

/-! ### Section 5.2: Positive Association and Variance Subadditivity -/

/-- Esary–Proschan–Walkup positive association for a finite family of independent real random
variables (Section 5.2, Lemma 5.2): for any two coordinatewise
non-decreasing measurable functions `f, g : (Fin n → ℝ) → ℝ` with square-integrable compositions,
$\mathrm{Cov}(f(X), g(X)) \ge 0$. -/
theorem covariance_nonneg_of_iIndepFun_monotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {f g : (Fin n → ℝ) → ℝ} (hf_mono : Monotone f)
    (hg_mono : Monotone g) (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_mem : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 P)
    (hg_mem : MemLp (fun ω ↦ g (fun i ↦ X i ω)) 2 P) :
    0 ≤ ProbabilityTheory.covariance (fun ω ↦ f (fun i ↦ X i ω)) (fun ω ↦ g (fun i ↦ X i ω)) P :=
  (hindep.isPosAssociated hX_meas).covariance_comp_fintype_nonneg
    hf_mono hg_mono hf_meas hg_meas hf_mem hg_mem

private theorem monotone_sum_sub_vecMax (n : ℕ) :
    Monotone (fun x : Fin n → ℝ ↦ (∑ i : Fin n, x i) - vecMax x) := by
  intro x y hxy
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨i₀, hi₀⟩ := exists_eq_vecMax hn y
    have hmax_diff : vecMax y - vecMax x ≤ y i₀ - x i₀ := by
      rw [← hi₀]
      linarith [le_vecMax x i₀]
    have hcoord_sum : y i₀ - x i₀ ≤ ∑ i : Fin n, (y i - x i) :=
      Finset.single_le_sum (fun i _ ↦ sub_nonneg.mpr (hxy i)) (Finset.mem_univ i₀)
    rw [Finset.sum_sub_distrib] at hcoord_sum
    linarith

private theorem memLp_maxThrow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Z : Fin n → Ω → ℝ} (hZ_meas : ∀ i, AEMeasurable (Z i) P) (hZ_mem : ∀ i, MemLp (Z i) 2 P) :
    MemLp (maxThrow Z) 2 P := by
  have hm : AEStronglyMeasurable (maxThrow Z) P :=
    (aemeasurable_maxThrow hZ_meas).aestronglyMeasurable
  have hsum_abs : MemLp (fun ω ↦ ∑ i : Fin n, |Z i ω|) 2 P := by
    have h := memLp_finsetSum' Finset.univ fun i _ ↦ (hZ_mem i).norm
    convert h using 1
    ext ω
    simp [Real.norm_eq_abs]
  refine hsum_abs.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, maxThrow_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨i₀, hi₀⟩ := exists_eq_vecMax hn (fun j ↦ Z j ω)
    rw [← hi₀]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (Z j ω)) (Finset.mem_univ i₀)

private theorem variance_fun_sum_eq_sum_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ_mem : ∀ i, MemLp (Z i) 2 P) :
    ProbabilityTheory.variance (fun ω ↦ ∑ i : Fin n, Z i ω) P =
      ∑ i : Fin n, ProbabilityTheory.variance (Z i) P := by
  rw [variance_fun_sum hZ_mem]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · exact covariance_self (hZ_mem i).aestronglyMeasurable.aemeasurable
  · intro j _ hji
    exact (hindep.indepFun hji.symm).covariance_eq_zero (hZ_mem i) (hZ_mem j)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Subadditivity of variance for the maximum of independent square-integrable random variables
(Section 5.2, Lemma 5.3):
$\mathrm{Var}(\max_{i \le n} Z_i) \le \sum_{i=1}^n \mathrm{Var}(Z_i)$. -/
theorem variance_maxThrow_le_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ_meas : ∀ i, AEMeasurable (Z i) P) (hZ_mem : ∀ i, MemLp (Z i) 2 P) :
    ProbabilityTheory.variance (maxThrow Z) P ≤
      ∑ i : Fin n, ProbabilityTheory.variance (Z i) P := by
  let f : (Fin n → ℝ) → ℝ := vecMax
  let g : (Fin n → ℝ) → ℝ := fun x ↦ (∑ i : Fin n, x i) - vecMax x
  have hmax_eq : maxThrow Z = fun ω ↦ f (fun i ↦ Z i ω) := maxThrow_def Z
  have hf_meas : Measurable f := measurable_vecMax n
  have hg_meas : Measurable g :=
    (Finset.univ.measurable_sum fun i _ ↦ measurable_pi_apply i).sub (measurable_vecMax n)
  have hf_mem : MemLp (fun ω ↦ f (fun i ↦ Z i ω)) 2 P :=
    hmax_eq ▸ memLp_maxThrow_of_memLp hZ_meas hZ_mem
  have hsum_mem : MemLp (fun ω ↦ ∑ i : Fin n, Z i ω) 2 P := by
    have h := memLp_finsetSum' Finset.univ fun i _ ↦ hZ_mem i
    convert h using 1
    ext ω
    simp
  have hg_mem : MemLp (fun ω ↦ g (fun i ↦ Z i ω)) 2 P := hsum_mem.sub hf_mem
  have hcov : 0 ≤
      ProbabilityTheory.covariance (fun ω ↦ f (fun i ↦ Z i ω)) (fun ω ↦ g (fun i ↦ Z i ω)) P :=
    covariance_nonneg_of_iIndepFun_monotone hindep hZ_meas (monotone_vecMax n)
      (monotone_sum_sub_vecMax n) hf_meas hg_meas hf_mem hg_mem
  have hadd_fun :
      (fun ω ↦ f (fun i ↦ Z i ω)) + (fun ω ↦ g (fun i ↦ Z i ω)) = fun ω ↦ ∑ i : Fin n, Z i ω := by
    ext ω
    dsimp [f, g]
    ring
  have hvar_add := variance_add hf_mem hg_mem
  rw [hadd_fun, variance_fun_sum_eq_sum_of_iIndepFun hindep hZ_mem] at hvar_add
  have hvar_g_nonneg : 0 ≤ ProbabilityTheory.variance (fun ω ↦ g (fun i ↦ Z i ω)) P :=
    variance_nonneg _ _
  rw [hmax_eq]
  linarith

/-- Linear-in-$n$ variance upper bound $\mathrm{Var}(Y_n^s) \le n s (s - 1)$ valid for all
$n \in \mathbb{N}$ and $0 < s$ (without requiring $n \le s$). -/
theorem variance_maxThrow_le_mul_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    ProbabilityTheory.variance (maxThrow Z) P ≤ (n : ℝ) * (s : ℝ) * ((s : ℝ) - 1) := by
  have hle := variance_maxThrow_le_sum hindep (fun i ↦ (hZ i).aemeasurable)
    (fun i ↦ memLp_of_hasLaw_shiftedGeometricRealLaw hs (hZ i))
  simp_rw [variance_of_hasLaw_shiftedGeometricRealLaw hs (hZ _), Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at hle
  linarith

/-- Sharp linear-in-$n$ variance upper bound $\mathrm{Var}(Y_n^s) \le n s (s - 1)$ under
$0 < n \le s$ (Section 5.2, Proposition 5.4). -/
theorem variance_maxThrow_le_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    ProbabilityTheory.variance (maxThrow Z) P ≤ (n : ℝ) * (s : ℝ) * ((s : ℝ) - 1) :=
  variance_maxThrow_le_mul_of_pos (lt_of_lt_of_le hn hns) hindep hZ

/-- Asymptotic growth in the number of dice $n$ for fixed $s > 0$:
$\mathrm{Var}(Y_n^s) = O(n)$ as $n \to \infty$ (Section 1 & Proposition 5.4). -/
theorem variance_maxThrow_isBigO_dice {s : ℕ} (hs : 0 < s) :
    (fun n : ℕ ↦
      ProbabilityTheory.variance (maxThrow (canonicalGeomVars n)) (canonicalGeomSpace n s))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine IsBigO.of_bound ((s : ℝ) * ((s : ℝ) - 1)) ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hvar_nonneg : 0 ≤
      ProbabilityTheory.variance (maxThrow (canonicalGeomVars n)) (canonicalGeomSpace n s) :=
    variance_nonneg _ _
  have hvar_ub := variance_maxThrow_le_mul_of_pos hs (iIndepFun_canonicalGeomVars n s)
    (hasLaw_canonicalGeomVars n s)
  rw [Real.norm_of_nonneg hvar_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact hvar_ub.trans_eq (by ring)

/-! ### Figure 2 Bound Comparison, Cross-Approach Equivalence, and Section 1 Summary -/

/-- Analytical comparison from Figure 2: for all $n \ge 1$ and $s \ge 1$,
the linear-in-$n$ bound $n s (s - 1)$ improves on the elementary bound $s^2 (2n - 1) - n s$. -/
theorem linear_var_bound_le_elementary {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (n : ℝ) * (s : ℝ) * ((s : ℝ) - 1) ≤ (s : ℝ) ^ 2 * (2 * (n : ℝ) - 1) - (n : ℝ) * (s : ℝ) := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hs0 : (0 : ℝ) ≤ (s : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    positivity
  have hdiff :
      ((s : ℝ) ^ 2 * (2 * (n : ℝ) - 1) - (n : ℝ) * (s : ℝ)) -
        (n : ℝ) * (s : ℝ) * ((s : ℝ) - 1) = ((n : ℝ) - 1) * (s : ℝ) ^ 2 := by ring
  have hnonneg : 0 ≤ ((n : ℝ) - 1) * (s : ℝ) ^ 2 := mul_nonneg hn1 hs0
  linarith

/-- Strict improvement in Figure 2: whenever $n \ge 2$ and $s \ge 1$,
$n s (s - 1) < s^2 (2n - 1) - n s$. -/
theorem linear_var_bound_lt_elementary {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) :
    (n : ℝ) * (s : ℝ) * ((s : ℝ) - 1) < (s : ℝ) ^ 2 * (2 * (n : ℝ) - 1) - (n : ℝ) * (s : ℝ) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hs0 : (0 : ℝ) < (s : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    positivity
  have hdiff :
      ((s : ℝ) ^ 2 * (2 * (n : ℝ) - 1) - (n : ℝ) * (s : ℝ)) -
        (n : ℝ) * (s : ℝ) * ((s : ℝ) - 1) = ((n : ℝ) - 1) * (s : ℝ) ^ 2 := by ring
  have hpos : 0 < ((n : ℝ) - 1) * (s : ℝ) ^ 2 := mul_pos hn1 hs0
  linarith

/-- Cross-approach equivalence for the expected value: for all $0 < n$ and $0 < s$, the Markovian
expected absorption time `expectedAbsorptionTime n s` (Section 4) equals the expected maximum
`P[maxThrow Z]` of $n$ i.i.d. shifted geometric random variables (Section 3). -/
theorem expectedAbsorptionTime_eq_expectedValue_maxThrow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    expectedAbsorptionTime n s = P[maxThrow Z] := by
  rw [expectedAbsorptionTime_eq_formula hs n,
    expectedValue_maxThrow_eq_formula_of_pos hn hs hindep hZ]

/-- Cross-approach equivalence for the second moment: for all $0 < n$ and $0 < s$, the Markovian
second moment `secondMomentAbsorptionTime n s` (Section 4) equals `P[(maxThrow Z) ^ 2]`
(Section 3). -/
theorem secondMomentAbsorptionTime_eq_secondMoment_maxThrow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    secondMomentAbsorptionTime n s = P[fun ω ↦ (maxThrow Z ω) ^ 2] := by
  rw [secondMomentAbsorptionTime_eq_formula hs n,
    secondMoment_maxThrow_eq_formula_of_pos hn hs hindep hZ]

/-- Cross-approach equivalence for the variance: for all $0 < n$ and $0 < s$, the Markovian
variance `varianceAbsorptionTime n s` (Section 4) equals `ProbabilityTheory.variance (maxThrow Z) P`
(Section 3). -/
theorem varianceAbsorptionTime_eq_variance_maxThrow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    varianceAbsorptionTime n s = ProbabilityTheory.variance (maxThrow Z) P := by
  rw [varianceAbsorptionTime_eq_formula hs n,
    variance_maxThrow_eq_formula_of_pos hn hs hindep hZ]

/-- Section 1 summary bounds on the expected number of turns to finish the game under
$0 < n \le s$: $n \le s \le \mathbb{E}[Y_n^s] \le n s$. -/
theorem game_expected_turns_bounds {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) :
    (n : ℝ) ≤ (s : ℝ) ∧
      (s : ℝ) ≤ expectedAbsorptionTime n s ∧
      expectedAbsorptionTime n s ≤ (n : ℝ) * (s : ℝ) := by
  have hs : 0 < s := lt_of_lt_of_le hn hns
  rw [expectedAbsorptionTime_eq_expectedValue_maxThrow hn hs (iIndepFun_canonicalGeomVars n s)
    (hasLaw_canonicalGeomVars n s)]
  exact expectedValue_maxThrow_elementary_bounds hn hns (hasLaw_canonicalGeomVars n s)

/-- Section 1 summary bounds on the variance of the number of turns to finish the game under
$0 < n \le s$: $s^2 - s \le \mathrm{Var}(Y_n^s) \le n s (s - 1)$. -/
theorem game_variance_turns_bounds {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) :
    (s : ℝ) ^ 2 - (s : ℝ) ≤ varianceAbsorptionTime n s ∧
      varianceAbsorptionTime n s ≤ (n : ℝ) * (s : ℝ) * ((s : ℝ) - 1) := by
  have hs : 0 < s := lt_of_lt_of_le hn hns
  rw [varianceAbsorptionTime_eq_variance_maxThrow hn hs (iIndepFun_canonicalGeomVars n s)
    (hasLaw_canonicalGeomVars n s)]
  exact ⟨(variance_maxThrow_elementary_bounds hn hns (iIndepFun_canonicalGeomVars n s)
      (hasLaw_canonicalGeomVars n s)).1,
    variance_maxThrow_le_mul hn hns (iIndepFun_canonicalGeomVars n s)
      (hasLaw_canonicalGeomVars n s)⟩

end Papers.arxiv_2512_12262
