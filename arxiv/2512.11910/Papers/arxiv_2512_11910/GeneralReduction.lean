module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2512_11910.AlgebraicIdentities
public import Papers.arxiv_2512_11910.BranchCalculus
public import Papers.arxiv_2512_11910.Defs
public import Papers.arxiv_2512_11910.PolynomialIdentities

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# General Polynomial, Series, and Analytic Reductions

Formalizes the general polynomial, degree-4, infinite-series, and analytic-function reduction
theorems and source-equation counterexamples from `EIMT.tex` (`arXiv:2512.11910v1`): Equation (2)
for arbitrary real sequences `|a_k|`, the degree-4 reduction formula, counterexamples to
monomial-wise support integrability and printed typographical slips in Equations (5)–(7), and the
infinite-series and dominated-convergence reductions with entire analyticity of `A₁` and `A₂`
(Abstract and Section 1).
-/

namespace Papers.arxiv_2512_11910

open Polynomial MeasureTheory Set Filter Topology

public section

/-! ## Equation (2) with `|a_k|` and Degree-4 Reduction -/

/-- Equation (2) of `EIMT.tex` for arbitrary real sequences `a, b : Fin N → ℝ` with `|a k|`. -/
theorem glasser_polynomial_reduction_abs (N : ℕ) (a b : Fin N → ℝ) (p : Polynomial ℝ)
    {F : ℝ → ℝ}
    (hF : Integrable (fun x : ℝ => p.eval x * F (glasserMap N (fun k => |a k|) b x))) :
    ∫ x : ℝ, p.eval x * F (glasserMap N (fun k => |a k|) b x) =
      ∫ u : ℝ, (glasserPolyTransform N (fun k => |a k|) b p).eval u * F u :=
  glasser_polynomial_reduction (fun k => abs_nonneg (a k)) p hF

/-- Full Equation (2) package for `|a k|`: transformed integrability, exact degree preservation,
and integral equality. -/
theorem glasser_polynomial_reduction_abs_full (N : ℕ) (a b : Fin N → ℝ) (p : Polynomial ℝ)
    {F : ℝ → ℝ}
    (hF : Integrable (fun x : ℝ => p.eval x * F (glasserMap N (fun k => |a k|) b x))) :
    Integrable (fun u : ℝ => (glasserPolyTransform N (fun k => |a k|) b p).eval u * F u) ∧
      (glasserPolyTransform N (fun k => |a k|) b p).natDegree = p.natDegree ∧
      ∫ x : ℝ, p.eval x * F (glasserMap N (fun k => |a k|) b x) =
        ∫ u : ℝ, (glasserPolyTransform N (fun k => |a k|) b p).eval u * F u :=
  ⟨integrable_glasserPolyTransform_of_integrable (fun k => abs_nonneg (a k)) p hF,
    glasserPolyTransform_natDegree N (fun k => |a k|) b p,
    glasser_polynomial_reduction_abs N a b p hF⟩

/-- Degree-4 reduction identity obtained from `glasserWeightPoly_four_eq`. -/
theorem glasser_integral_deg_four {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k) {F : ℝ → ℝ}
    (hF : Integrable (fun x : ℝ => x ^ 4 * F (glasserMap n a b x))) :
    ∫ x : ℝ, x ^ 4 * F (glasserMap n a b x) =
      ∫ x : ℝ,
        (x ^ 4 + 3 * glasserCoeffAlpha n a 1 * x ^ 2 + 2 * (∑ k : Fin n, a k * b k) * x +
          (glasserCoeffAlpha n a 1 ^ 2 + ∑ k : Fin n, a k * b k ^ 2)) * F x := by
  have h := glasser_monomial_reduction ha 4 hF
  rw [glasserWeightPoly_four_eq] at h
  simpa only [eval_add, eval_mul, eval_pow, eval_X, eval_C] using h

/-! ## Support-Hypothesis and Equations (5)–(7) Counterexamples -/

/-- Counterexample showing `Integrable (p(x) * F(u(x)))` does not imply monomial-wise
integrability over `m ∈ p.support`. -/
theorem integrable_poly_mul_not_forall_support :
    ∃ (n : ℕ) (a b : Fin n → ℝ) (p : Polynomial ℝ) (F : ℝ → ℝ),
      Integrable (fun x : ℝ => p.eval x * F (glasserMap n a b x)) ∧
        ¬ (∀ m ∈ p.support, Integrable (fun x : ℝ => x ^ m * F (glasserMap n a b x))) := by
  let p : Polynomial ℝ := X - 1
  let F : ℝ → ℝ := fun x => if x = 1 then 0 else ((x - 1) * (x ^ 2 + 1))⁻¹
  refine ⟨0, Fin.elim0, Fin.elim0, p, F, ?_, ?_⟩
  · have h_ae : (fun x : ℝ => p.eval x * F (glasserMap 0 Fin.elim0 Fin.elim0 x)) =ᵐ[volume]
        fun x : ℝ => (1 + x ^ 2)⁻¹ := by
      have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      refine hne.mono fun x hx => ?_
      have hx0 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
      simp only [p, F, glasserMap_zero, eval_sub, eval_X, eval_one]
      rw [ite_eq_right hx]
      field_simp
      ring
    exact integrable_inv_one_add_sq.congr h_ae.symm
  · intro h_all
    have h0_mem : (0 : ℕ) ∈ p.support := by
      rw [mem_support_iff]
      simp [p]
    have hF_int : Integrable F := by
      have h := h_all 0 h0_mem
      simpa only [pow_zero, one_mul, glasserMap_zero] using h
    have hIoc_int : IntegrableOn F (Ioc 1 2) := hF_int.integrableOn
    have hF_nn : ∀ x ∈ Ioc (1 : ℝ) 2, 0 ≤ F x := fun x hx => by
      have hx1 : x ≠ 1 := ne_of_gt hx.1
      dsimp only [F]
      rw [ite_eq_right hx1]
      have : 0 < x - 1 := sub_pos.mpr hx.1
      positivity
    let C : ℝ := ∫ x in Ioc (1 : ℝ) 2, F x
    have hC_nn : 0 ≤ C := setIntegral_nonneg measurableSet_Ioc hF_nn
    let ε : ℝ := Real.exp (-(5 * C + 5))
    have hε_pos : 0 < ε := Real.exp_pos _
    have hε_lt : ε < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have hsub : Ioc (1 + ε) 2 ⊆ Ioc 1 2 := Set.Ioc_subset_Ioc_left (by linarith)
    have hle_C : ∫ x in (1 + ε)..2, F x ≤ C := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set hIoc_int
        (ae_restrict_of_forall_mem measurableSet_Ioc hF_nn) hsub.eventuallySubset
    have hlower_pt : ∀ x ∈ Icc (1 + ε) 2, (5 : ℝ)⁻¹ * (x - 1)⁻¹ ≤ F x := by
      intro x hx
      have hx1 : 1 < x := by linarith [hx.1]
      have hx1' : x ≠ 1 := ne_of_gt hx1
      have hden_pos : 0 < x - 1 := sub_pos.mpr hx1
      have hsq_le : x ^ 2 + 1 ≤ 5 := by nlinarith [hx.2]
      dsimp only [F]
      rw [ite_eq_right hx1', mul_inv, mul_comm ((x - 1)⁻¹)]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ (by norm_num) (by positivity)).mpr hsq_le) (inv_nonneg.mpr hden_pos.le)
    have hint_low : IntervalIntegrable (fun x : ℝ => (5 : ℝ)⁻¹ * (x - 1)⁻¹) volume (1 + ε) 2 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
      refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ ?_)
      intro x hx
      have hx1 : 1 < x := by linarith [hx.1]
      exact sub_ne_zero.mpr hx1.ne'
    have hint_F : IntervalIntegrable F volume (1 + ε) 2 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hIoc_int.mono_set hsub)
    have hmono : (5 : ℝ)⁻¹ * ∫ x in (1 + ε)..2, (x - 1)⁻¹ ≤ ∫ x in (1 + ε)..2, F x := by
      calc
        (5 : ℝ)⁻¹ * ∫ x in (1 + ε)..2, (x - 1)⁻¹ =
            ∫ x in (1 + ε)..2, (5 : ℝ)⁻¹ * (x - 1)⁻¹ :=
          (intervalIntegral.integral_const_mul (5 : ℝ)⁻¹ _).symm
        _ ≤ ∫ x in (1 + ε)..2, F x :=
          intervalIntegral.integral_mono_on (by linarith) hint_low hint_F hlower_pt
    have hinv_eq : ∫ x in (1 + ε)..2, (x - 1)⁻¹ = 5 * C + 5 := by
      rw [intervalIntegral.integral_comp_sub_right (f := fun x : ℝ => x⁻¹) (1 : ℝ)]
      have hleft : (1 + ε) - 1 = ε := by ring
      have hright : (2 : ℝ) - 1 = 1 := by ring
      rw [hleft, hright, integral_inv_of_pos hε_pos zero_lt_one, one_div, Real.log_inv]
      dsimp only [ε]
      rw [Real.log_exp]
      ring
    rw [hinv_eq] at hmono
    linarith

/-- Counterexample showing the printed branch upper limit `n` (instead of `n + 1`) in Equations (5)
and (7) of `EIMT.tex` fails even for `n = 1, a = 1, b = 0` (`j = 1` in Eq. (7), `m = 0` in
Eq. (5)). -/
theorem eq5_and_eq7_printed_branch_count_counterexample :
    let a : Fin 1 → ℝ := fun _ => 1
    let b : Fin 1 → ℝ := fun _ => 0
    ∀ (ha : ∀ k, 0 < a k) (hb : StrictMono b),
      (∑ k : Fin 1, (glasserBranch a b ha hb ⟨k.1, Nat.lt_succ_of_lt k.2⟩ 0) ^ 1) ≠
        glasserPowerSum a b ha hb 1 0 ∧
      (∫ u : ℝ,
        (∑ k : Fin 1,
          (glasserBranch a b ha hb ⟨k.1, Nat.lt_succ_of_lt k.2⟩ u) ^ 0 *
            deriv (glasserBranch a b ha hb ⟨k.1, Nat.lt_succ_of_lt k.2⟩) u) *
          Real.exp (-u ^ 2)) ≠
        ∫ x : ℝ, Real.exp (-glasserMap 1 a b x ^ 2) := by
  intro a b ha hb
  refine ⟨?_, ?_⟩
  · have hmem : glasserBranch a b ha hb 0 0 ∈ glasserInterval 1 b 0 :=
      glasserBranch_mem_interval ha hb 0 0
    rw [glasserInterval_zero_of_pos Nat.one_pos, mem_Iio] at hmem
    have hpow1 : glasserPowerSum a b ha hb 1 0 = 0 := by
      rw [← glasserPowerSumPoly_eval ha hb 1 0, glasserPowerSumPoly_succ,
        Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, zero_add, pow_zero,
        Nat.cast_zero, zero_add, mul_one, eval_mul, eval_C, one_mul,
        glasserRootEsymmPoly_one_eval, glasserCoeffBeta_one]
      simp [b]
    rw [Fin.sum_univ_one, pow_one, hpow1]
    exact ne_of_lt (by simpa [b] using hmem)
  · have hexp_int : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
      refine (integrable_exp_neg_mul_sq zero_lt_one).congr (Filter.Eventually.of_forall fun u => ?_)
      simp
    have hrhs_eq : ∫ x : ℝ, Real.exp (-glasserMap 1 a b x ^ 2) = ∫ u : ℝ, Real.exp (-u ^ 2) :=
      glasser_integral_deg_zero (n := 1) (fun _ => zero_le_one)
        ((integrable_comp_glasserMap_iff (fun _ => zero_le_one)).mpr hexp_int)
    rw [hrhs_eq]
    have hsum_one : ∀ u : ℝ,
        deriv (glasserBranch a b ha hb 0) u + deriv (glasserBranch a b ha hb 1) u = 1 := by
      intro u
      have h := sum_branch_pow_mul_deriv_eq_weightPoly ha hb 0 u
      rw [glasserWeightPoly_zero_eq, eval_one, Fin.sum_univ_two] at h
      simpa using h
    have hpos0 : ∀ u : ℝ, 0 < deriv (glasserBranch a b ha hb 0) u :=
      fun u => deriv_glasserBranch_pos ha hb 0 u
    have hpos1 : ∀ u : ℝ, 0 < deriv (glasserBranch a b ha hb 1) u :=
      fun u => deriv_glasserBranch_pos ha hb 1 u
    have hlt1 : ∀ u : ℝ, deriv (glasserBranch a b ha hb 0) u < 1 := fun u => by
      linarith [hsum_one u, hpos1 u]
    have hderiv_cont : Continuous (fun u : ℝ => deriv (glasserBranch a b ha hb 0) u) := by
      have hd : (fun u : ℝ => deriv (glasserBranch a b ha hb 0) u) =
          fun u => (1 + a 0 / (glasserBranch a b ha hb 0 u - b 0) ^ 2)⁻¹ := by
        ext u
        rw [(hasDerivAt_glasserBranch ha hb 0 u).deriv, Fin.sum_univ_one]
      rw [hd]
      refine Continuous.inv₀ (continuous_const.add (continuous_const.div
        (((continuous_glasserBranch ha hb 0).sub continuous_const).pow 2) fun u =>
          pow_ne_zero 2 (sub_ne_zero.mpr (notMem_range_of_mem_glasserInterval hb
            (glasserBranch_mem_interval ha hb 0 u) 0)))) fun u => ne_of_gt ?_
      have : 0 ≤ a 0 / (glasserBranch a b ha hb 0 u - b 0) ^ 2 :=
        div_nonneg (le_of_lt (ha 0)) (sq_nonneg _)
      linarith
    have hlhs_int : Integrable (fun u : ℝ =>
        (∑ k : Fin 1, (glasserBranch a b ha hb ⟨k.1, Nat.lt_succ_of_lt k.2⟩ u) ^ 0 *
          deriv (glasserBranch a b ha hb ⟨k.1, Nat.lt_succ_of_lt k.2⟩) u) *
          Real.exp (-u ^ 2)) := by
      have hbdd : ∀ᵐ u ∂volume, ‖deriv (glasserBranch a b ha hb 0) u‖ ≤ 1 :=
        Filter.Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (hpos0 u).le]
          exact (hlt1 u).le
      simpa using hexp_int.bdd_mul hderiv_cont.aestronglyMeasurable hbdd
    have hdiff_cont : Continuous (fun u : ℝ =>
        (1 - deriv (glasserBranch a b ha hb 0) u) * Real.exp (-u ^ 2)) :=
      (continuous_const.sub hderiv_cont).mul
        (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2)))
    have hdiff_pos : 0 < ∫ u : ℝ,
        (1 - deriv (glasserBranch a b ha hb 0) u) * Real.exp (-u ^ 2) := by
      refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) hdiff_cont ?_ ?_ ?_
      · exact (hexp_int.sub (by simpa using hlhs_int)).congr
          (Filter.Eventually.of_forall fun u => by simp only [Pi.sub_apply]; ring)
      · exact fun u => mul_nonneg (sub_nonneg.mpr (hlt1 u).le) (Real.exp_pos _).le
      · exact ne_of_gt (mul_pos (sub_pos.mpr (hlt1 0)) (Real.exp_pos _))
    have hlhs_simp : (∫ u : ℝ,
        (∑ k : Fin 1, (glasserBranch a b ha hb ⟨k.1, Nat.lt_succ_of_lt k.2⟩ u) ^ 0 *
          deriv (glasserBranch a b ha hb ⟨k.1, Nat.lt_succ_of_lt k.2⟩) u) *
          Real.exp (-u ^ 2)) =
        ∫ u : ℝ, deriv (glasserBranch a b ha hb 0) u * Real.exp (-u ^ 2) := by
      simp
    rw [hlhs_simp]
    have hsub_eq : ∫ u : ℝ, (1 - deriv (glasserBranch a b ha hb 0) u) * Real.exp (-u ^ 2) =
        (∫ u : ℝ, Real.exp (-u ^ 2)) -
          ∫ u : ℝ, deriv (glasserBranch a b ha hb 0) u * Real.exp (-u ^ 2) := by
      simp_rw [sub_mul, one_mul]
      exact integral_sub hexp_int (by simpa using hlhs_int)
    linarith

/-- Counterexample showing the printed sign `(-1)^k` in Equation (6) of `EIMT.tex` differs from
the true characteristic polynomial evaluation. -/
theorem eq6_printed_sign_counterexample :
    let a : Fin 1 → ℝ := fun _ => 1
    let b : Fin 1 → ℝ := fun _ => 0
    let u : ℝ := 1
    let x : ℝ := 2
    (u - x) * ∏ k : Fin 1, (x - b k) + ∑ k : Fin 1, a k * ∏ l ∈ Finset.univ.erase k, (x - b l) ≠
      x ^ (1 + 1) +
        ∑ k : Fin 2, (-1 : ℝ) ^ k.1 * (glasserRootEsymmPoly 1 a b (k.1 + 1)).eval u *
          x ^ (1 - k.1) := by
  intro a b u x
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, pow_zero, pow_one, one_mul,
    neg_one_mul, Nat.sub_zero, Nat.sub_self, glasserRootEsymmPoly_one_eval,
    glasserRootEsymmPoly_two_eval, glasserCoeffBeta_one, glasserCoeffAlpha_one]
  have hb2 : glasserCoeffBeta 1 b 2 = 0 := by
    rw [glasserCoeffBeta_def]; exact Multiset.esymm_of_card_lt (by simp)
  rw [hb2]
  norm_num [a, b, u, x]

/-! ## Infinite-Series and Analytic-Function Reductions (Abstract and Section 1) -/

private lemma glasserCharPolyComplex_monic_and_natDegree
    (n : ℕ) (a b : Fin n → ℝ) (u : ℂ) :
    (glasserCharPolyComplex n a b u).Monic ∧
      (glasserCharPolyComplex n a b u).natDegree = n + 1 := by
  rw [glasserCharPolyComplex_def]
  have hp_mon : (∏ k : Fin n, (X - C (b k : ℂ))).Monic :=
    monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have hp_deg : (∏ k : Fin n, (X - C (b k : ℂ))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]; simp
  have hlead : ((X - C u) * ∏ k : Fin n, (X - C (b k : ℂ))).Monic :=
    (monic_X_sub_C u).mul hp_mon
  have hdeg_lead : ((X - C u) * ∏ k : Fin n, (X - C (b k : ℂ))).natDegree = n + 1 := by
    rw [Polynomial.Monic.natDegree_mul (monic_X_sub_C u) hp_mon, natDegree_X_sub_C, hp_deg]; omega
  have htail :
      (∑ k : Fin n, C (a k : ℂ) * ∏ l ∈ Finset.univ.erase k, (X - C (b l : ℂ))).degree <
        ((X - C u) * ∏ k : Fin n, (X - C (b k : ℂ))).degree := by
    rw [degree_eq_natDegree hlead.ne_zero, hdeg_lead]
    refine (degree_sum_le Finset.univ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe (n + 1))).mpr fun k _ => ?_)
    have hmon : (∏ l ∈ Finset.univ.erase k, (X - C (b l : ℂ))).Monic :=
      monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
    have hdeg : (∏ l ∈ Finset.univ.erase k, (X - C (b l : ℂ))).natDegree = n - 1 := by
      rw [natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]; simp
    have hterm := (degree_mul_le (C (a k : ℂ))
      (∏ l ∈ Finset.univ.erase k, (X - C (b l : ℂ)))).trans (add_le_of_nonpos_left degree_C_le)
    rw [degree_eq_natDegree hmon.ne_zero, hdeg] at hterm
    have hlt : n - 1 < n + 1 := by omega
    exact hterm.trans_lt (WithBot.coe_lt_coe.mpr hlt)
  refine ⟨hlead.sub_of_left htail, ?_⟩
  have hdeg_sub := degree_sub_eq_left_of_degree_lt htail
  rw [degree_eq_natDegree (hlead.sub_of_left htail).ne_zero, degree_eq_natDegree hlead.ne_zero,
    hdeg_lead] at hdeg_sub
  exact WithBot.coe_eq_coe.mp hdeg_sub

/-- Every complex root `z` of `glasserCharPolyComplex n a b u` satisfies
`‖z‖ ≤ ‖u‖ + (∑ k, |b k|) + (∑ k, |a k|) + 1`. -/
theorem glasserCharPolyComplex_root_norm_le (n : ℕ) (a b : Fin n → ℝ) (u z : ℂ)
    (hz : (glasserCharPolyComplex n a b u).eval z = 0) :
    ‖z‖ ≤ ‖u‖ + (∑ k : Fin n, |b k|) + (∑ k : Fin n, |a k|) + 1 := by
  by_contra hgt; push Not at hgt
  have hsub_ge : ∀ k : Fin n, 1 ≤ ‖z - (b k : ℂ)‖ := fun k => by
    have hbk : ‖(b k : ℂ)‖ ≤ ∑ j : Fin n, |b j| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ k)
    have htri := norm_sub_norm_le z (b k : ℂ)
    have hasum : 0 ≤ ∑ j : Fin n, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg (a j)
    linarith [norm_nonneg u]
  have hne : ∀ k : Fin n, z - (b k : ℂ) ≠ 0 := fun k h => by
    have h0 := hsub_ge k; rw [h, norm_zero] at h0; linarith
  have hprod_ne : (∏ k : Fin n, (z - (b k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => hne k
  rw [glasserCharPolyComplex_eval, sub_eq_zero] at hz
  have hdiv : z - u = ∑ k : Fin n, (a k : ℂ) / (z - (b k : ℂ)) := by
    refine (eq_div_of_mul_eq hprod_ne hz).trans ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun l : Fin n => z - (b l : ℂ)) (Finset.mem_univ k),
      mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun l _ => hne l)]
  have hnorm_sub : ‖z - u‖ ≤ ∑ k : Fin n, |a k| := by
    rw [hdiv]; refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_self (abs_nonneg (a k)) (hsub_ge k)
  have htri_z : ‖z‖ ≤ ‖u‖ + ‖z - u‖ := by simpa [add_sub_cancel] using norm_add_le u (z - u)
  have hbsum : 0 ≤ ∑ k : Fin n, |b k| := Finset.sum_nonneg fun k _ => abs_nonneg (b k)
  linarith

private lemma norm_multiset_sum_le (s : Multiset ℂ) : ‖s.sum‖ ≤ (s.map norm).sum :=
  Multiset.induction_on s (by simp) fun a s ih => by
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    linarith [norm_add_le a s.sum]

private lemma norm_glasserPowerSumPoly_map_eval_le (n : ℕ) (a b : Fin n → ℝ) (k : ℕ) (w : ℂ) :
    ‖((glasserPowerSumPoly n a b k).map (algebraMap ℝ ℂ)).eval w‖ ≤
      ((n : ℝ) + 1) * (‖w‖ + (∑ j : Fin n, |b j|) + (∑ j : Fin n, |a j|) + 1) ^ k := by
  let Q : Polynomial ℂ := glasserCharPolyComplex n a b w
  obtain ⟨hQ_monic, hQ_deg⟩ := glasserCharPolyComplex_monic_and_natDegree n a b w
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hQ_card : Q.roots.card = n + 1 :=
    (Polynomial.splits_iff_card_roots.mp hQ_splits).trans hQ_deg
  rw [glasserCharPoly_complex_powerSum_eval Q.roots hQ_card
    (hQ_splits.eq_prod_roots_of_monic hQ_monic).symm k]
  let M : ℝ := ‖w‖ + (∑ j : Fin n, |b j|) + (∑ j : Fin n, |a j|) + 1
  have hterm : ∀ r ∈ (Q.roots.map (· ^ k)).map norm, r ≤ M ^ k := by
    intro r hr; obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.mp hr
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hz'
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) (glasserCharPolyComplex_root_norm_le n a b w z
      (Polynomial.isRoot_of_mem_roots hz).eq_zero) k
  have hns := Multiset.sum_le_card_nsmul ((Q.roots.map (· ^ k)).map norm) (M ^ k) hterm
  rw [Multiset.card_map, Multiset.card_map, hQ_card, nsmul_eq_mul] at hns
  exact (norm_multiset_sum_le _).trans (by simpa [Nat.cast_add, Nat.cast_one] using hns)

/-- Cauchy estimate for the complexified weight polynomial `q_m`:
`‖(q_m.map (algebraMap ℝ ℂ)).eval u‖ ≤ (n + 1) * (‖u‖ + ∑ |b_k| + ∑ |a_k| + 2)^(m + 1)`. -/
theorem norm_glasserWeightPoly_map_eval_le (n : ℕ) (a b : Fin n → ℝ) (m : ℕ) (u : ℂ) :
    ‖((glasserWeightPoly n a b m).map (algebraMap ℝ ℂ)).eval u‖ ≤
      ((n : ℝ) + 1) * (‖u‖ + (∑ j : Fin n, |b j|) + (∑ j : Fin n, |a j|) + 2) ^ (m + 1) := by
  let P : Polynomial ℂ := (glasserPowerSumPoly n a b (m + 1)).map (algebraMap ℝ ℂ)
  have hP_diff : DifferentiableOn ℂ (fun w : ℂ => P.eval w) Set.univ :=
    fun w _ => (P.hasDerivAt w).differentiableAt.differentiableWithinAt
  have hball : ∀ w ∈ Metric.sphere u 1, ‖P.eval w‖ ≤
      ((n : ℝ) + 1) * (‖u‖ + (∑ j : Fin n, |b j|) + (∑ j : Fin n, |a j|) + 2) ^ (m + 1) := by
    intro w hw; rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hwn : ‖w‖ ≤ ‖u‖ + 1 := by simpa [hw] using norm_add_le u (w - u)
    exact (norm_glasserPowerSumPoly_map_eval_le n a b (m + 1) w).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (add_nonneg (add_nonneg
        (norm_nonneg w) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)) zero_le_one) (by linarith) _) (by positivity))
  have hderiv_le : ‖deriv (fun w : ℂ => P.eval w) u‖ ≤
      ((n : ℝ) + 1) * (‖u‖ + (∑ j : Fin n, |b j|) + (∑ j : Fin n, |a j|) + 2) ^ (m + 1) := by
    rw [← Complex.cderiv_eq_deriv isOpen_univ hP_diff zero_lt_one (Set.subset_univ _)]
    simpa using Complex.norm_cderiv_le zero_lt_one hball
  have hq_eval : ((glasserWeightPoly n a b m).map (algebraMap ℝ ℂ)).eval u =
      ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * deriv (fun w : ℂ => P.eval w) u := by
    rw [glasserWeightPoly_def, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      eval_mul, eval_C, (P.hasDerivAt u).deriv]; rfl
  rw [hq_eval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hinv_le : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  exact (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)).trans (by simpa using hderiv_le)

private lemma glasserPolyTransform_sum_C_mul_X_pow (n : ℕ) (a b : Fin n → ℝ)
    (c : ℕ → ℝ) (N : ℕ) :
    glasserPolyTransform n a b (∑ m ∈ Finset.range N, C (c m) * X ^ m) =
      ∑ m ∈ Finset.range N, C (c m) * glasserWeightPoly n a b m := by
  have hadd : ∀ p q : Polynomial ℝ, glasserPolyTransform n a b (p + q) =
      glasserPolyTransform n a b p + glasserPolyTransform n a b q := fun p q => by
    apply Polynomial.funext; intro u; simp only [glasserPolyTransform_eval, eval_add]
    exact Polynomial.sum_add_index p q (fun m r => r * (glasserWeightPoly n a b m).eval u)
      (fun _ => zero_mul _) (fun _ r₁ r₂ => add_mul r₁ r₂ _)
  have hmon : ∀ (r : ℝ) (m : ℕ), glasserPolyTransform n a b (C r * X ^ m) =
      C r * glasserWeightPoly n a b m := fun r m => by
    apply Polynomial.funext; intro u
    rw [glasserPolyTransform_eval, eval_mul, eval_C, C_mul_X_pow_eq_monomial]
    exact Polynomial.sum_monomial_index r (fun k s => s * (glasserWeightPoly n a b k).eval u)
      (zero_mul _)
  induction N with
  | zero => simp [glasserPolyTransform_def]
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, hadd, ih, hmon]

private lemma measurable_glasserMap (n : ℕ) (a b : Fin n → ℝ) : Measurable (glasserMap n a b) := by
  have heq : glasserMap n a b = fun x : ℝ => x - ∑ k : Fin n, a k / (x - b k) := by
    ext x; simp [glasserMap_apply]
  rw [heq]
  exact measurable_id.sub (Finset.measurable_sum Finset.univ fun k _ =>
    measurable_const.div (measurable_id.sub measurable_const))

private lemma aestronglyMeasurable_comp_glasserMap {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    {F : ℝ → ℝ} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (fun x : ℝ => F (glasserMap n a b x)) volume := by
  let F₀ : ℝ → ℝ := hF.mk F
  obtain ⟨S₀, hS_sub, _, hS₀_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hF.ae_eq_mk)
  obtain ⟨M, a', b', ha', hb', hmap_ae, _⟩ := glasserWeightPoly_nonneg_eq_reduced n a b ha
  let χ : ℝ → ℝ := fun x => S₀.indicator (fun _ => (1 : ℝ)) (glasserMap M a' b' x)
  have hind_ae : (fun y : ℝ => S₀.indicator (fun _ => (1 : ℝ)) y) =ᵐ[volume] fun _ => (0 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy => ?_) hS₀_null
    by_contra hy_not; exact hy (Set.indicator_of_notMem hy_not _)
  have hzero_ae : ∀ j : Fin (M + 1), (fun u : ℝ =>
      deriv (glasserBranch a' b' ha' hb' j) u * χ (glasserBranch a' b' ha' hb' j u)) =ᵐ[volume]
      fun _ => (0 : ℝ) := fun j => hind_ae.mono fun u hu => by
    dsimp only [χ]; dsimp only at hu; rw [glasserMap_glasserBranch, hu, mul_zero]
  have hχ_int : Integrable χ := by
    rw [integrable_iff_integrableOn_glasserInterval hb']
    exact fun j => (integrableOn_glasserInterval_iff ha' hb' j _).mpr
      ((integrable_zero ℝ ℝ volume).congr (hzero_ae j).symm)
  have hχ_ae_zero : χ =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      hχ_int).mp (by
        rw [integral_eq_sum_glasserInterval hb' hχ_int]
        exact Finset.sum_eq_zero fun j _ => by
          rw [setIntegral_glasserInterval_eq ha' hb' j]; exact integral_eq_zero_of_ae (hzero_ae j))
  have hae_eq : (fun x : ℝ => F (glasserMap n a b x)) =ᵐ[volume]
      fun x : ℝ => F₀ (glasserMap n a b x) := by
    filter_upwards [hmap_ae, hχ_ae_zero] with x hx_map hx_χ
    by_contra hne
    have hmem : glasserMap M a' b' x ∈ S₀ := hS_sub (by
      change F (glasserMap M a' b' x) ≠ F₀ (glasserMap M a' b' x); rwa [← hx_map])
    have h1 : χ x = 1 := Set.indicator_of_mem hmem _
    rw [h1] at hx_χ; exact one_ne_zero hx_χ
  exact (hF.stronglyMeasurable_mk.measurable.comp
    (measurable_glasserMap n a b)).aestronglyMeasurable.congr hae_eq.symm

private lemma tendstoLocallyUniformly_of_ball {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : ∀ K : ℕ, TendstoUniformlyOn F f atTop (Metric.ball 0 K)) :
    TendstoLocallyUniformly F f atTop := by
  rw [← tendstoLocallyUniformlyOn_univ, show (Set.univ : Set ℂ) = ⋃ K : ℕ, Metric.ball 0 K by
    ext z; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_ball, dist_zero_right, true_iff]
    exact exists_nat_gt ‖z‖]
  exact tendstoLocallyUniformlyOn_iUnion (fun _ => Metric.isOpen_ball)
    fun K => (h K).tendstoLocallyUniformlyOn

private lemma tendstoLocallyUniformly_powerSeries_of_summable
    {c : ℕ → ℝ} (hc : ∀ R : ℝ, Summable (fun m => ‖c m‖ * R ^ m)) :
    TendstoLocallyUniformly
      (fun N (z : ℂ) =>
        ((∑ m ∈ Finset.range N, C (c m) * X ^ m).map (algebraMap ℝ ℂ)).eval z)
      (fun z : ℂ => ∑' m : ℕ, (c m : ℂ) * z ^ m) atTop := by
  refine tendstoLocallyUniformly_of_ball fun K => ?_
  have heq : (fun N (z : ℂ) =>
        ((∑ m ∈ Finset.range N, C (c m) * X ^ m).map (algebraMap ℝ ℂ)).eval z) =
      fun N (z : ℂ) => ∑ m ∈ Finset.range N, (c m : ℂ) * z ^ m := by
    ext N z; rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom z, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_C, eval_pow, eval_X,
      Complex.coe_algebraMap]
  rw [heq]
  refine tendstoUniformlyOn_tsum_nat (hc K) fun m z hz => ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [norm_mul, Complex.norm_real, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le m) (norm_nonneg _)

private lemma tendstoLocallyUniformly_glasserWeightPoly_series
    (n : ℕ) (a b : Fin n → ℝ) {c : ℕ → ℝ}
    (hc : ∀ R : ℝ, Summable (fun m => ‖c m‖ * R ^ m)) :
    TendstoLocallyUniformly
      (fun N (u : ℂ) =>
        ((glasserPolyTransform n a b (∑ m ∈ Finset.range N, C (c m) * X ^ m)).map
          (algebraMap ℝ ℂ)).eval u)
      (fun u : ℂ =>
        ∑' m : ℕ, (c m : ℂ) * ((glasserWeightPoly n a b m).map (algebraMap ℝ ℂ)).eval u) atTop := by
  refine tendstoLocallyUniformly_of_ball fun K => ?_
  let C₀ : ℝ := (∑ j : Fin n, |b j|) + (∑ j : Fin n, |a j|) + 2
  have heq : (fun N (u : ℂ) =>
        ((glasserPolyTransform n a b (∑ m ∈ Finset.range N, C (c m) * X ^ m)).map
          (algebraMap ℝ ℂ)).eval u) =
      fun N (u : ℂ) => ∑ m ∈ Finset.range N,
        (c m : ℂ) * ((glasserWeightPoly n a b m).map (algebraMap ℝ ℂ)).eval u := by
    ext N u
    rw [glasserPolyTransform_sum_C_mul_X_pow, Polynomial.map_sum,
      ← Polynomial.coe_evalRingHom u, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, eval_mul,
      eval_C, Complex.coe_algebraMap]
  rw [heq]
  refine tendstoUniformlyOn_tsum_nat ((hc ((K : ℝ) + C₀)).mul_left (((n : ℝ) + 1) * ((K : ℝ) + C₀)))
    fun m u hu => ?_
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hle : ‖u‖ + C₀ ≤ (K : ℝ) + C₀ := by linarith
  have hnn : 0 ≤ ‖u‖ + C₀ := add_nonneg (norm_nonneg u) (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    zero_le_two)
  have hq : ‖((glasserWeightPoly n a b m).map (algebraMap ℝ ℂ)).eval u‖ ≤
      ((n : ℝ) + 1) * (‖u‖ + C₀) ^ (m + 1) := by
    dsimp only [C₀]; simpa only [add_assoc] using norm_glasserWeightPoly_map_eval_le n a b m u
  rw [norm_mul, Complex.norm_real]
  refine (mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hnn hle _) (by positivity))) (norm_nonneg _)).trans_eq ?_
  rw [pow_succ]; ring

private lemma analyticOnNhd_of_tendstoLocallyUniformlyOn_poly {q : ℕ → Polynomial ℝ}
    {A : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hq : TendstoLocallyUniformlyOn
      (fun N (z : ℂ) => ((q N).map (algebraMap ℝ ℂ)).eval z) A atTop U) :
    AnalyticOnNhd ℂ A U :=
  (Complex.analyticOnNhd_iff_differentiableOn hU).mpr <|
    hq.differentiableOn (Eventually.of_forall fun N z _ =>
      (((q N).map (algebraMap ℝ ℂ)).hasDerivAt z).differentiableAt.differentiableWithinAt)
      hU

private lemma tendsto_eval_re_of_tendstoLocallyUniformlyOn {q : ℕ → Polynomial ℝ}
    {A : ℂ → ℂ} {U : Set ℂ} (hUR : ∀ x : ℝ, (x : ℂ) ∈ U)
    (hq : TendstoLocallyUniformlyOn
      (fun N (z : ℂ) => ((q N).map (algebraMap ℝ ℂ)).eval z) A atTop U) (x : ℝ) :
    Tendsto (fun N : ℕ => (q N).eval x) atTop (𝓝 (A x).re) := by
  have hc := hq.tendsto_at (hUR x)
  refine (Complex.continuous_re.continuousAt.tendsto.comp hc).congr fun N => ?_
  dsimp only [Function.comp_def]
  rw [eval_map, ← Complex.coe_algebraMap, eval₂_at_apply, Complex.coe_algebraMap,
    Complex.ofReal_re]

/-- Analytic-function reduction on open complex neighborhoods of `ℝ` (Abstract and Section 1 of
`EIMT.tex`): if complexified polynomials `p_N` and their transforms `q_N = glasserPolyTransform
n a b (p_N)` converge locally uniformly on open sets `U, V ⊆ ℂ` containing `ℝ` to `A₁` and `A₂`,
then `A₁` is analytic on `U`, `A₂` is analytic on `V`, and under integrable dominating bounds on
`p_N(x) F(u(x))` and `q_N(u) F(u)`, the limit integrals are integrable and equal. -/
theorem glasser_analytic_reduction_on
    {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hUR : ∀ x : ℝ, (x : ℂ) ∈ U) (hVR : ∀ u : ℝ, (u : ℂ) ∈ V)
    {p : ℕ → Polynomial ℝ} {A₁ A₂ : ℂ → ℂ}
    (hp₁ : TendstoLocallyUniformlyOn
      (fun N (z : ℂ) => ((p N).map (algebraMap ℝ ℂ)).eval z) A₁ atTop U)
    (hp₂ : TendstoLocallyUniformlyOn
      (fun N (z : ℂ) =>
        ((glasserPolyTransform n a b (p N)).map (algebraMap ℝ ℂ)).eval z)
      A₂ atTop V)
    {F : ℝ → ℝ} (hF_meas : AEStronglyMeasurable F volume)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hdom₁ : ∀ N : ℕ, ∀ᵐ x ∂volume, ‖(p N).eval x * F (glasserMap n a b x)‖ ≤ g₁ x)
    (hdom₂ : ∀ N : ℕ, ∀ᵐ u ∂volume,
      ‖(glasserPolyTransform n a b (p N)).eval u * F u‖ ≤ g₂ u) :
    AnalyticOnNhd ℂ A₁ U ∧
      AnalyticOnNhd ℂ A₂ V ∧
      Integrable (fun x : ℝ => (A₁ x).re * F (glasserMap n a b x)) ∧
      Integrable (fun u : ℝ => (A₂ u).re * F u) ∧
      ∫ x : ℝ, (A₁ x).re * F (glasserMap n a b x) = ∫ u : ℝ, (A₂ u).re * F u := by
  have hlim₁ := tendsto_eval_re_of_tendstoLocallyUniformlyOn hUR hp₁
  have hlim₂ := tendsto_eval_re_of_tendstoLocallyUniformlyOn hVR hp₂
  have hF_comp := aestronglyMeasurable_comp_glasserMap (b := b) ha hF_meas
  have hm₁ : ∀ N : ℕ,
      AEStronglyMeasurable (fun x : ℝ => (p N).eval x * F (glasserMap n a b x)) volume :=
    fun N => (p N).continuous.aestronglyMeasurable.mul hF_comp
  have hm₂ : ∀ N : ℕ,
      AEStronglyMeasurable (fun u : ℝ => (glasserPolyTransform n a b (p N)).eval u * F u) volume :=
    fun N => (glasserPolyTransform n a b (p N)).continuous.aestronglyMeasurable.mul hF_meas
  have hlim_int₁ : ∀ᵐ x ∂volume, Tendsto (fun N : ℕ => (p N).eval x * F (glasserMap n a b x))
      atTop (𝓝 ((A₁ x).re * F (glasserMap n a b x))) :=
    Filter.Eventually.of_forall fun x => (hlim₁ x).mul_const _
  have hlim_int₂ : ∀ᵐ u ∂volume,
      Tendsto (fun N : ℕ => (glasserPolyTransform n a b (p N)).eval u * F u)
        atTop (𝓝 ((A₂ u).re * F u)) :=
    Filter.Eventually.of_forall fun u => (hlim₂ u).mul_const _
  have hint_lim₁ : Integrable (fun x : ℝ => (A₁ x).re * F (glasserMap n a b x)) :=
    hg₁.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm₁ hlim_int₁)
      ((ae_all_iff.mpr hdom₁).mono fun x hx =>
        le_of_tendsto ((hlim₁ x).mul_const _).norm (Filter.Eventually.of_forall hx))
  have hint_lim₂ : Integrable (fun u : ℝ => (A₂ u).re * F u) :=
    hg₂.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm₂ hlim_int₂)
      ((ae_all_iff.mpr hdom₂).mono fun u hu =>
        le_of_tendsto ((hlim₂ u).mul_const _).norm (Filter.Eventually.of_forall hu))
  have htend₁ := tendsto_integral_of_dominated_convergence g₁ hm₁ hg₁ hdom₁ hlim_int₁
  have htend₂ := tendsto_integral_of_dominated_convergence g₂ hm₂ hg₂ hdom₂ hlim_int₂
  rw [show (fun N : ℕ => ∫ x : ℝ, (p N).eval x * F (glasserMap n a b x)) =
      fun N : ℕ => ∫ u : ℝ, (glasserPolyTransform n a b (p N)).eval u * F u from
    funext fun N => glasser_polynomial_reduction ha (p N) (hg₁.mono' (hm₁ N) (hdom₁ N))] at htend₁
  exact ⟨analyticOnNhd_of_tendstoLocallyUniformlyOn_poly hU hp₁,
    analyticOnNhd_of_tendstoLocallyUniformlyOn_poly hV hp₂,
    hint_lim₁, hint_lim₂, tendsto_nhds_unique htend₁ htend₂⟩

/-- Analytic-function reduction (Abstract and Section 1 of `EIMT.tex`): if complexified
polynomials `p_N` and their transforms `q_N = glasserPolyTransform n a b (p_N)` converge locally
uniformly on `ℂ` to `A₁` and `A₂`, then `A₁` and `A₂` are entire analytic functions, and under
integrable dominating bounds on `p_N(x) F(u(x))` and `q_N(u) F(u)`, the limit integrals are
integrable and equal. -/
theorem glasser_analytic_reduction_of_tendstoLocallyUniformly
    {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    {p : ℕ → Polynomial ℝ} {A₁ A₂ : ℂ → ℂ}
    (hp₁ : TendstoLocallyUniformly
      (fun N (z : ℂ) => ((p N).map (algebraMap ℝ ℂ)).eval z) A₁ atTop)
    (hp₂ : TendstoLocallyUniformly
      (fun N (z : ℂ) =>
        ((glasserPolyTransform n a b (p N)).map (algebraMap ℝ ℂ)).eval z)
      A₂ atTop)
    {F : ℝ → ℝ} (hF_meas : AEStronglyMeasurable F volume)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hdom₁ : ∀ N : ℕ, ∀ᵐ x ∂volume, ‖(p N).eval x * F (glasserMap n a b x)‖ ≤ g₁ x)
    (hdom₂ : ∀ N : ℕ, ∀ᵐ u ∂volume,
      ‖(glasserPolyTransform n a b (p N)).eval u * F u‖ ≤ g₂ u) :
    AnalyticOnNhd ℂ A₁ Set.univ ∧
      AnalyticOnNhd ℂ A₂ Set.univ ∧
      Integrable (fun x : ℝ => (A₁ x).re * F (glasserMap n a b x)) ∧
      Integrable (fun u : ℝ => (A₂ u).re * F u) ∧
      ∫ x : ℝ, (A₁ x).re * F (glasserMap n a b x) = ∫ u : ℝ, (A₂ u).re * F u :=
  glasser_analytic_reduction_on ha isOpen_univ isOpen_univ (fun _ => Set.mem_univ _)
    (fun _ => Set.mem_univ _) (tendstoLocallyUniformlyOn_univ.mpr hp₁)
    (tendstoLocallyUniformlyOn_univ.mpr hp₂) hF_meas hg₁ hg₂ hdom₁ hdom₂

/-- Entire power-series reduction (Abstract and Section 1 of `EIMT.tex`): for any entire power
series `A₁(z) = ∑' m, c_m z^m`, the transformed series `A₂(u) = ∑' m, c_m q_m(u)` converges
locally uniformly on `ℂ` to an entire analytic function, and under integrable dominating bounds on
partial sums, `∫ x, (A₁ x).re * F (u(x)) = ∫ u, (A₂ u).re * F u`. -/
theorem glasser_powerSeries_entire_reduction
    {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    {c : ℕ → ℝ} (hc : ∀ R : ℝ, Summable (fun m => ‖c m‖ * R ^ m))
    {F : ℝ → ℝ} (hF_meas : AEStronglyMeasurable F volume)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hdom₁ : ∀ N : ℕ, ∀ᵐ x ∂volume,
      ‖(∑ m ∈ Finset.range N, C (c m) * X ^ m).eval x * F (glasserMap n a b x)‖ ≤ g₁ x)
    (hdom₂ : ∀ N : ℕ, ∀ᵐ u ∂volume,
      ‖(glasserPolyTransform n a b (∑ m ∈ Finset.range N, C (c m) * X ^ m)).eval u * F u‖ ≤
        g₂ u) :
    let A₁ : ℂ → ℂ := fun z => ∑' m : ℕ, (c m : ℂ) * z ^ m
    let A₂ : ℂ → ℂ := fun u =>
      ∑' m : ℕ, (c m : ℂ) * ((glasserWeightPoly n a b m).map (algebraMap ℝ ℂ)).eval u
    AnalyticOnNhd ℂ A₁ Set.univ ∧
      AnalyticOnNhd ℂ A₂ Set.univ ∧
      TendstoLocallyUniformly
        (fun N (u : ℂ) =>
          ((glasserPolyTransform n a b (∑ m ∈ Finset.range N, C (c m) * X ^ m)).map
            (algebraMap ℝ ℂ)).eval u)
        A₂ atTop ∧
      Integrable (fun x : ℝ => (A₁ x).re * F (glasserMap n a b x)) ∧
      Integrable (fun u : ℝ => (A₂ u).re * F u) ∧
      ∫ x : ℝ, (A₁ x).re * F (glasserMap n a b x) = ∫ u : ℝ, (A₂ u).re * F u := by
  intro A₁ A₂
  have hp₁ := tendstoLocallyUniformly_powerSeries_of_summable hc
  have hp₂ := tendstoLocallyUniformly_glasserWeightPoly_series n a b hc
  obtain ⟨hA₁, hA₂, hint₁, hint₂, heq⟩ :=
    glasser_analytic_reduction_of_tendstoLocallyUniformly ha hp₁ hp₂ hF_meas hg₁ hg₂ hdom₁ hdom₂
  exact ⟨hA₁, hA₂, hp₂, hint₁, hint₂, heq⟩

/-- Concrete non-vacuity witness for `glasser_powerSeries_entire_reduction` using the exponential
series `A₁(x) = exp x`, the Cauchy–Schlömilch map `u(x) = x - 1 / x`, and `F(y) = exp (-y^2)`. -/
theorem nonvacuity_glasser_analytic_reduction :
    let a : Fin 1 → ℝ := fun _ => 1
    let b : Fin 1 → ℝ := fun _ => 0
    let c : ℕ → ℝ := fun m => 1 / (m.factorial : ℝ)
    let A₂ : ℂ → ℂ := fun u =>
      ∑' m : ℕ, (c m : ℂ) * ((glasserWeightPoly 1 a b m).map (algebraMap ℝ ℂ)).eval u
    AnalyticOnNhd ℂ Complex.exp Set.univ ∧
      AnalyticOnNhd ℂ A₂ Set.univ ∧
      Integrable (fun x : ℝ => Real.exp x * Real.exp (-glasserMap 1 a b x ^ 2)) ∧
      Integrable (fun u : ℝ => (A₂ u).re * Real.exp (-u ^ 2)) ∧
      ∫ x : ℝ, Real.exp x * Real.exp (-glasserMap 1 a b x ^ 2) =
        ∫ u : ℝ, (A₂ u).re * Real.exp (-u ^ 2) := by
  intro a b c A₂
  have ha : ∀ k : Fin 1, 0 ≤ a k := fun _ => zero_le_one
  have hc : ∀ R : ℝ, Summable (fun m : ℕ => ‖c m‖ * R ^ m) := fun R =>
    (Real.summable_pow_div_factorial R).congr fun m => by
      dsimp only [c]; rw [Real.norm_of_nonneg (by positivity)]; ring
  let F : ℝ → ℝ := fun y => Real.exp (-y ^ 2)
  have hF_meas : AEStronglyMeasurable F volume :=
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).aestronglyMeasurable
  let g₁ : ℝ → ℝ := fun x => Real.exp (5 / 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  let g₂ : ℝ → ℝ := fun u => 2 * Real.exp 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)
  have hg₁ : Integrable g₁ :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hg₂ : Integrable g₂ :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hdom₁ : ∀ N : ℕ, ∀ᵐ x ∂volume,
      ‖(∑ m ∈ Finset.range N, C (c m) * X ^ m).eval x * F (glasserMap 1 a b x)‖ ≤ g₁ x := by
    refine fun N => Filter.Eventually.of_forall fun x => ?_
    have heval : |(∑ m ∈ Finset.range N, C (c m) * X ^ m).eval x| ≤ Real.exp |x| := by
      simp only [← Polynomial.coe_evalRingHom x, map_sum, map_mul, map_pow,
        Polynomial.coe_evalRingHom, eval_C, eval_X]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun m _ => ?_).trans (Real.sum_le_exp_of_nonneg (abs_nonneg x) N))
      dsimp only [c]; rw [abs_mul, abs_pow, abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]
    have hmap_sq : x ^ 2 - 2 ≤ (glasserMap 1 a b x) ^ 2 := by
      simp only [glasserMap_apply, Fin.sum_univ_one, a, b, sub_zero]
      by_cases hx : x = 0
      · subst hx; simp
      · have hsq : (x - 1 / x) ^ 2 = x ^ 2 - 2 + (1 / x) ^ 2 := by field_simp; ring
        linarith [sq_nonneg (1 / x)]
    have hexp_abs : |x| ≤ x ^ 2 / 2 + 1 / 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul (heval.trans (Real.exp_le_exp.mpr hexp_abs))
      (Real.exp_le_exp.mpr (show -glasserMap 1 a b x ^ 2 ≤ 2 - x ^ 2 by linarith))
      (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_
    dsimp only [g₁]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hdom₂ : ∀ N : ℕ, ∀ᵐ u ∂volume,
      ‖(glasserPolyTransform 1 a b (∑ m ∈ Finset.range N, C (c m) * X ^ m)).eval u * F u‖ ≤
        g₂ u := by
    refine fun N => Filter.Eventually.of_forall fun u => ?_
    have hq_bound : ‖(glasserPolyTransform 1 a b (∑ m ∈ Finset.range N, C (c m) * X ^ m)).eval u‖ ≤
        2 * Real.exp (2 * |u| + 6) := by
      rw [glasserPolyTransform_sum_C_mul_X_pow]
      have hcoe : (((∑ m ∈ Finset.range N, C (c m) * glasserWeightPoly 1 a b m).eval u : ℝ) : ℂ) =
          ∑ m ∈ Finset.range N,
            (c m : ℂ) * ((glasserWeightPoly 1 a b m).map (algebraMap ℝ ℂ)).eval (u : ℂ) := by
        rw [← Complex.coe_algebraMap, ← eval₂_at_apply, ← eval_map, Polynomial.map_sum,
          Complex.coe_algebraMap, ← Polynomial.coe_evalRingHom (u : ℂ), map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, eval_mul,
          eval_C, Complex.coe_algebraMap]
      rw [← Complex.norm_real, hcoe]
      have hC_eq : ‖(u : ℂ)‖ + (∑ j : Fin 1, |b j|) + (∑ j : Fin 1, |a j|) + 2 = |u| + 3 := by
        simp [a, b, Complex.norm_real, Real.norm_eq_abs]; ring
      have hsum_le : ∑ m ∈ Finset.range N,
            ‖(c m : ℂ) * ((glasserWeightPoly 1 a b m).map (algebraMap ℝ ℂ)).eval (u : ℂ)‖ ≤
          2 * (|u| + 3) * Real.exp (|u| + 3) := by
        refine (Finset.sum_le_sum
          (g := fun m => 2 * (|u| + 3) * ((|u| + 3) ^ m / m.factorial)) fun m _ => ?_).trans ?_
        · have hq := norm_glasserWeightPoly_map_eval_le 1 a b m (u : ℂ)
          rw [hC_eq, Nat.cast_one] at hq
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          dsimp only [c]
          exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by rw [pow_succ]; ring)
        · rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) N)
            (by positivity)
      refine ((norm_sum_le _ _).trans hsum_le).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)) (by norm_num))
        (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hexp_u : 2 * |u| ≤ u ^ 2 / 2 + 2 := by nlinarith [sq_nonneg (|u| - 2), sq_abs u]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_right (hq_bound.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show 2 * |u| + 6 ≤ u ^ 2 / 2 + 8 by linarith)) (by norm_num)))
      (Real.exp_pos _).le).trans_eq ?_
    dsimp only [g₂]; rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hmain := glasser_powerSeries_entire_reduction ha hc hF_meas hg₁ hg₂ hdom₁ hdom₂
  dsimp only at hmain
  have hA₁_eq : (fun z : ℂ => ∑' m : ℕ, (c m : ℂ) * z ^ m) = Complex.exp := by
    ext z; rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]; refine tsum_congr fun m => ?_
    dsimp only [c]; rw [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      one_div]
  have hA₁_re : ∀ x : ℝ, (∑' m : ℕ, (c m : ℂ) * (x : ℂ) ^ m).re = Real.exp x := fun x => by
    simpa [Complex.exp_ofReal_re] using congrArg (fun f : ℂ → ℂ => (f x).re) hA₁_eq
  rw [hA₁_eq] at hmain
  rcases hmain with ⟨hA₁, hA₂, _, hint₁, hint₂, heq⟩
  exact ⟨hA₁, hA₂, hint₁.congr (Filter.Eventually.of_forall fun x => by
    dsimp only [F]; rw [hA₁_re x]), hint₂,
    heq ▸ integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only [F]; rw [hA₁_re x])⟩

end

end Papers.arxiv_2512_11910
