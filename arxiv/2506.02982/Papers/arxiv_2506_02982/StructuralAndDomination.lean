module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2506_02982.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Structural Constant, Walk Domination, Kernel Method, and Branch-Point Refutation

This module formalizes the structural and analytic core of Pierre Nicodème, *Bounded Discrete
Bridges* (`arXiv:2506.02982v3`), using only standard Lean axioms:

1. Strict convexity of `P(u)` on `(0, ∞)`, existence and uniqueness of the structural constant
   `τ > 0` with `P'(τ) = 0`, monotonicity of `P` around `τ`, and exact values of `(τ, ρ)` for
   the paper's concrete walk witnesses.
2. Walk combinatorics, the bounded-walk recurrence (`eq:fnu`), exponential domination of
   unbounded and height-exceeding bridge counts by `P(τ)^n`, and analyticity of `B_h(z)` on the
   open disk `‖z‖ < ρ = 1 / P(τ)` together with `B_h(z) = z B̄_h(z)` for `h ≥ 0`.
3. Lagrange interpolation algebra for the Vandermonde kernel system, generating function
   `W_m(z) = [u^m](1 - z P(u))⁻¹`, and Theorem 2 (Banderier–Flajolet 2002) for `m < c`.
4. Lemma 1 (Banderier–Flajolet 2002): real analyticity of `u_1(x)` on `(0, ρ)` and strict
   domination of `u_1(x)` and `v_1(x)` for aperiodic walks on `x ∈ (0, ρ)`.
5. Refutation of Property 1 (`prop:domin`, `rhbridge.tex:877-886`): for the aperiodic, reduced walk
   `branchPointWalk` (satisfying all v3 standing hypotheses as well as the stronger pre-v3
   Assumption 1), there is a real critical point `v ∈ (-4, -3)` with `ζ = 1 / P(v) ∈ (0, ρ)`
   where `K(ζ, u)` has a multiple root strictly inside the punctured disk `0 < ‖z‖ < ρ`.
6. Verification of the three concrete examples illustrating Definition 3 (`secOrderR`,
   `secOrderS`).
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators
open Polynomial Finset

/-! ### Section 1: Convexity and Unique Structural Constant `τ > 0` -/

/-- For every `u > 0`, the characteristic Laurent polynomial satisfies `P(u) > 0`. -/
theorem DirectedWalk.evalPReal_pos (W : DirectedWalk) {u : ℝ} (hu : 0 < u) :
    0 < W.evalPReal u := by
  rw [W.evalPReal_def]
  refine Finset.sum_pos' (fun j _ => mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j))
    (zpow_nonneg (le_of_lt hu) j)) ⟨-(W.c : ℤ), ?_, ?_⟩
  · rw [W.mem_jumpRange_iff]; have := W.hc; have := W.hd; omega
  · exact mul_pos (Rat.cast_pos.mpr W.weight_neg_c_pos) (zpow_pos hu _)

/-- For every `u > 0`, the second derivative satisfies `P''(u) > 0` (strict convexity of `P`). -/
theorem DirectedWalk.deriv2PReal_pos (W : DirectedWalk) {u : ℝ} (hu : 0 < u) :
    0 < W.deriv2PReal u := by
  rw [W.deriv2PReal_def]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨-(W.c : ℤ), ?_, ?_⟩
  · have hjj : (0 : ℝ) ≤ (j : ℝ) * ((j : ℝ) - 1) := by
      rcases le_or_gt j 0 with h | h
      · have : (j : ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith
      · have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
        nlinarith
    have h1 := mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j)) hjj)
      (zpow_nonneg (le_of_lt hu) (j - 2))
    linarith
  · rw [W.mem_jumpRange_iff]; have := W.hc; have := W.hd; omega
  · have hc1 : (1 : ℝ) ≤ (W.c : ℝ) := by exact_mod_cast W.hc
    have hjj : (0 : ℝ) < ((-(W.c : ℤ) : ℤ) : ℝ) * (((-(W.c : ℤ) : ℤ) : ℝ) - 1) := by
      push_cast; nlinarith
    have h1 := mul_pos (mul_pos (Rat.cast_pos.mpr W.weight_neg_c_pos) hjj)
      (zpow_pos hu (-(W.c : ℤ) - 2))
    linarith

/-- `P'` is strictly increasing on `(0, ∞)`. -/
theorem DirectedWalk.strictMonoOn_derivPReal (W : DirectedWalk) :
    StrictMonoOn W.derivPReal (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (fun x hx => (W.hasDerivAt_derivPReal (ne_of_gt hx)).continuousAt.continuousWithinAt)
    fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(W.hasDerivAt_derivPReal (ne_of_gt hx)).deriv]
  exact W.deriv2PReal_pos hx

private lemma derivPReal_neg_near_zero (W : DirectedWalk) :
    ∃ a : ℝ, 0 < a ∧ W.derivPReal a < 0 := by
  set M : ℝ := ∑ j ∈ W.jumpRange, (W.weight j : ℝ) * |(j : ℝ)|
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j)) (abs_nonneg _)
  set A : ℝ := (W.weight (-(W.c : ℤ)) : ℝ) * (W.c : ℝ)
  have hA : 0 < A := mul_pos (Rat.cast_pos.mpr W.weight_neg_c_pos) (Nat.cast_pos.mpr W.hc)
  set a : ℝ := min 1 (A / (2 * (M + 1)))
  have ha_pos : 0 < a := lt_min zero_lt_one (div_pos hA (by linarith))
  have ha1 : a ≤ 1 := min_le_left _ _
  refine ⟨a, ha_pos, ?_⟩
  rw [W.derivPReal_def]
  have hmem : -(W.c : ℤ) ∈ W.jumpRange := by
    rw [W.mem_jumpRange_iff]; have := W.hc; have := W.hd; omega
  rw [← Finset.add_sum_erase _ _ hmem]
  have hmain : (W.weight (-(W.c : ℤ)) : ℝ) * ((-(W.c : ℤ) : ℤ) : ℝ) * a ^ (-(W.c : ℤ) - 1) ≤
      -(A * a⁻¹) := by
    have hpow : a⁻¹ ≤ a ^ (-(W.c : ℤ) - 1) := by
      rw [← zpow_neg_one a]
      exact zpow_le_zpow_right_of_le_one₀ ha_pos ha1 (by have := W.hc; omega)
    have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt hA)
    push_cast; nlinarith
  have hrest : ∑ j ∈ W.jumpRange.erase (-(W.c : ℤ)),
      (W.weight j : ℝ) * (j : ℝ) * a ^ (j - 1) ≤ M := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ =>
        mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j)) (abs_nonneg _))
    have hw : (0 : ℝ) ≤ (W.weight j : ℝ) := Rat.cast_nonneg.mpr (W.weight_nonneg j)
    rcases le_or_gt j 0 with hj | hj
    · have hjr : (j : ℝ) ≤ 0 := by exact_mod_cast hj
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw hjr)
        (zpow_nonneg (le_of_lt ha_pos) _)) (mul_nonneg hw (abs_nonneg _))
    · have hjr : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_of_lt hj
      have hpow : a ^ (j - 1) ≤ 1 := by
        simpa using zpow_le_zpow_right_of_le_one₀ ha_pos ha1 (show (0 : ℤ) ≤ j - 1 by omega)
      calc (W.weight j : ℝ) * (j : ℝ) * a ^ (j - 1)
          ≤ (W.weight j : ℝ) * (j : ℝ) * 1 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hw hjr)
        _ = (W.weight j : ℝ) * |(j : ℝ)| := by rw [mul_one, abs_of_nonneg hjr]
  have hinv : 2 * (M + 1) ≤ A * a⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha_pos]
    have hmul := mul_le_mul_of_nonneg_left (min_le_right 1 (A / (2 * (M + 1))))
      (show 0 ≤ 2 * (M + 1) by linarith)
    rwa [mul_div_cancel₀ _ (by linarith : (2 * (M + 1) : ℝ) ≠ 0)] at hmul
  linarith

private lemma derivPReal_pos_large (W : DirectedWalk) :
    ∃ b : ℝ, 0 < b ∧ 0 < W.derivPReal b := by
  set M : ℝ := ∑ j ∈ W.jumpRange, (W.weight j : ℝ) * |(j : ℝ)|
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j)) (abs_nonneg _)
  set B : ℝ := (W.weight (W.d : ℤ) : ℝ) * (W.d : ℝ)
  have hB : 0 < B := mul_pos (Rat.cast_pos.mpr W.weight_d_pos) (Nat.cast_pos.mpr W.hd)
  set b : ℝ := max 1 (2 * M / B + 1)
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  refine ⟨b, hb_pos, ?_⟩
  rw [W.derivPReal_def]
  have hmem : (W.d : ℤ) ∈ W.jumpRange := by
    rw [W.mem_jumpRange_iff]; have := W.hc; have := W.hd; omega
  rw [← Finset.add_sum_erase _ _ hmem]
  have hmain : B ≤ (W.weight (W.d : ℤ) : ℝ) * ((W.d : ℤ) : ℝ) * b ^ ((W.d : ℤ) - 1) := by
    have hpow : (1 : ℝ) ≤ b ^ ((W.d : ℤ) - 1) :=
      one_le_zpow₀ hb1 (show (0 : ℤ) ≤ (W.d : ℤ) - 1 by have := W.hd; omega)
    have := mul_le_mul_of_nonneg_left hpow (le_of_lt hB)
    simpa [B] using this
  have hrest : -(M * b⁻¹) ≤ ∑ j ∈ W.jumpRange.erase (W.d : ℤ),
      (W.weight j : ℝ) * (j : ℝ) * b ^ (j - 1) := by
    have hsum_neg : ∑ j ∈ W.jumpRange.erase (W.d : ℤ), -((W.weight j : ℝ) * |(j : ℝ)| * b⁻¹) ≤
        ∑ j ∈ W.jumpRange.erase (W.d : ℤ), (W.weight j : ℝ) * (j : ℝ) * b ^ (j - 1) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hw : (0 : ℝ) ≤ (W.weight j : ℝ) := Rat.cast_nonneg.mpr (W.weight_nonneg j)
      rcases le_or_gt 0 j with hj | hj
      · have hjr : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have h1 := mul_nonneg (mul_nonneg hw hjr) (zpow_nonneg (le_of_lt hb_pos) (j - 1))
        have h2 := mul_nonneg (mul_nonneg hw (abs_nonneg (j : ℝ)))
          (inv_nonneg.mpr (le_of_lt hb_pos))
        linarith
      · have hjr : (j : ℝ) ≤ 0 := by exact_mod_cast le_of_lt hj
        have hpow : b ^ (j - 1) ≤ b⁻¹ := by
          rw [← zpow_neg_one b]; exact zpow_le_zpow_right₀ hb1 (by omega)
        have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hw (show 0 ≤ -(j : ℝ) by linarith))
        rw [abs_of_nonpos hjr]; linarith
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset (W.d : ℤ) W.jumpRange)
      fun j _ _ => mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j)) (abs_nonneg (j : ℝ))
    have hmul := mul_le_mul_of_nonneg_right hsub (inv_nonneg.mpr (le_of_lt hb_pos))
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hsum_neg
    linarith
  have hsmall : M * b⁻¹ < B := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hb_pos]
    have hgt : 2 * M / B < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have := (div_lt_iff₀ hB).mp hgt
    linarith
  linarith

/-- Every directed walk has a unique positive structural constant `τ > 0` with `P'(τ) = 0`. -/
theorem DirectedWalk.existsUnique_structuralConst (W : DirectedWalk) :
    ∃! τ : ℝ, 0 < τ ∧ W.derivPReal τ = 0 := by
  rcases derivPReal_neg_near_zero W with ⟨a, ha_pos, ha_neg⟩
  rcases derivPReal_pos_large W with ⟨b, hb_pos, hb_pos'⟩
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    linarith [W.strictMonoOn_derivPReal hb_pos ha_pos hlt]
  have hcont : ContinuousOn W.derivPReal (Set.Icc a b) := fun x hx =>
    (W.hasDerivAt_derivPReal
      (ne_of_gt (lt_of_lt_of_le ha_pos hx.1))).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc hab hcont ⟨le_of_lt ha_neg, le_of_lt hb_pos'⟩ with ⟨τ, hτ, hτ0⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le ha_pos hτ.1
  refine ⟨τ, ⟨hτ_pos, hτ0⟩, ?_⟩
  rintro τ' ⟨hτ'_pos, hτ'_zero⟩
  rcases lt_trichotomy τ' τ with hlt | rfl | hgt
  · exact absurd (hτ'_zero.trans hτ0.symm)
      (ne_of_lt (W.strictMonoOn_derivPReal hτ'_pos hτ_pos hlt))
  · rfl
  · exact absurd (hτ0.trans hτ'_zero.symm)
      (ne_of_lt (W.strictMonoOn_derivPReal hτ_pos hτ'_pos hgt))

/-- The unique structural constant `τ > 0` of `W` satisfying `P'(τ) = 0`. -/
noncomputable def DirectedWalk.structuralConst (W : DirectedWalk) : ℝ :=
  Classical.choose W.existsUnique_structuralConst

/-- The dominant singularity `ρ = 1 / P(τ) > 0` of `W`. -/
noncomputable def DirectedWalk.domSingularity (W : DirectedWalk) : ℝ :=
  (W.evalPReal W.structuralConst)⁻¹

lemma DirectedWalk.domSingularity_def (W : DirectedWalk) :
    W.domSingularity = (W.evalPReal W.structuralConst)⁻¹ := by
  unfold DirectedWalk.domSingularity; rfl

theorem DirectedWalk.structuralConst_pos (W : DirectedWalk) : 0 < W.structuralConst :=
  (Classical.choose_spec W.existsUnique_structuralConst).1.1

theorem DirectedWalk.derivPReal_structuralConst (W : DirectedWalk) :
    W.derivPReal W.structuralConst = 0 :=
  (Classical.choose_spec W.existsUnique_structuralConst).1.2

theorem DirectedWalk.structuralConst_eq_of (W : DirectedWalk) {u : ℝ} (hu : 0 < u)
    (hderiv : W.derivPReal u = 0) : W.structuralConst = u :=
  ((Classical.choose_spec W.existsUnique_structuralConst).2 u ⟨hu, hderiv⟩).symm

theorem DirectedWalk.domSingularity_pos (W : DirectedWalk) : 0 < W.domSingularity := by
  rw [W.domSingularity_def]; exact inv_pos.mpr (W.evalPReal_pos W.structuralConst_pos)

/-- `P` is strictly decreasing on `(0, τ]`. -/
theorem DirectedWalk.strictAntiOn_evalPReal (W : DirectedWalk) :
    StrictAntiOn W.evalPReal (Set.Ioc 0 W.structuralConst) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 W.structuralConst)
    (fun x hx => (W.hasDerivAt_evalPReal (ne_of_gt hx.1)).continuousAt.continuousWithinAt)
    fun x hx => ?_
  rw [interior_Ioc] at hx
  rw [(W.hasDerivAt_evalPReal (ne_of_gt hx.1)).deriv, ← W.derivPReal_structuralConst]
  exact W.strictMonoOn_derivPReal hx.1 W.structuralConst_pos hx.2

/-- `P` is strictly increasing on `[τ, ∞)`. -/
theorem DirectedWalk.strictMonoOn_evalPReal (W : DirectedWalk) :
    StrictMonoOn W.evalPReal (Set.Ici W.structuralConst) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici W.structuralConst)
    (fun x hx => (W.hasDerivAt_evalPReal
      (ne_of_gt (lt_of_lt_of_le W.structuralConst_pos hx))).continuousAt.continuousWithinAt)
    fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(W.hasDerivAt_evalPReal (ne_of_gt (lt_trans W.structuralConst_pos hx))).deriv,
    ← W.derivPReal_structuralConst]
  exact W.strictMonoOn_derivPReal W.structuralConst_pos (lt_trans W.structuralConst_pos hx) hx

/-- `P(τ)` is the global minimum of `P` on `(0, ∞)`. -/
theorem DirectedWalk.evalPReal_structuralConst_le (W : DirectedWalk) {u : ℝ} (hu : 0 < u) :
    W.evalPReal W.structuralConst ≤ W.evalPReal u := by
  rcases le_total u W.structuralConst with h | h
  · exact W.strictAntiOn_evalPReal.antitoneOn ⟨hu, h⟩ ⟨W.structuralConst_pos, le_rfl⟩ h
  · exact W.strictMonoOn_evalPReal.monotoneOn le_rfl h h

theorem motzkinWalk_structuralConst : motzkinWalk.structuralConst = 1 :=
  motzkinWalk.structuralConst_eq_of zero_lt_one (by rw [motzkinWalk_derivPReal]; norm_num)

theorem motzkinWalk_domSingularity : motzkinWalk.domSingularity = 1 / 3 := by
  rw [DirectedWalk.domSingularity_def, motzkinWalk_structuralConst, motzkinWalk_evalPReal]; norm_num

theorem probMotzkinWalk_structuralConst : probMotzkinWalk.structuralConst = 1 :=
  probMotzkinWalk.structuralConst_eq_of zero_lt_one (by rw [probMotzkinWalk_derivPReal]; norm_num)

theorem probMotzkinWalk_domSingularity : probMotzkinWalk.domSingularity = 1 := by
  rw [DirectedWalk.domSingularity_def, probMotzkinWalk_structuralConst,
    probMotzkinWalk_evalPReal]; norm_num

theorem dyckWalk_structuralConst : dyckWalk.structuralConst = 1 :=
  dyckWalk.structuralConst_eq_of zero_lt_one (by rw [dyckWalk_derivPReal]; norm_num)

theorem dyckWalk_domSingularity : dyckWalk.domSingularity = 1 / 2 := by
  rw [DirectedWalk.domSingularity_def, dyckWalk_structuralConst, dyckWalk_evalPReal]; norm_num

theorem exampleNegCoeffWalk_structuralConst : exampleNegCoeffWalk.structuralConst = 1 :=
  exampleNegCoeffWalk.structuralConst_eq_of zero_lt_one
    (by rw [exampleNegCoeffWalk_derivPReal]; norm_num)

theorem exampleNegCoeffWalk_domSingularity : exampleNegCoeffWalk.domSingularity = 1 := by
  rw [DirectedWalk.domSingularity_def, exampleNegCoeffWalk_structuralConst,
    exampleNegCoeffWalk_evalPReal]; norm_num

/-! ### Section 2: Walk Combinatorics, Domination & Analyticity of `B_h(z)` -/

private lemma prod_zpow_eq_zpow_sum {ι K : Type*} [Field K] (s : Finset ι) (f : ι → ℤ)
    {u : K} (hu : u ≠ 0) :
    ∏ i ∈ s, u ^ (f i) = u ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hu]

private lemma evalP_pow_eq_sum_walks (W : DirectedWalk) (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (W.evalP w) ^ n =
      ∑ s : Fin n → W.jumpRange, (W.walkWeight s : ℂ) * w ^ (partialSum s (Fin.last n)) := by
  rw [W.evalP_def]
  have hpow : (∑ j ∈ W.jumpRange, (W.weight j : ℂ) * w ^ j) ^ n =
      ∏ _i : Fin n, ∑ j : W.jumpRange, (W.weight j.1 : ℂ) * w ^ j.1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact congrArg (· ^ n)
      (Finset.sum_coe_sort W.jumpRange (fun j => (W.weight j : ℂ) * w ^ j)).symm
  rw [hpow, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, W.walkWeight_def, Rat.cast_prod, partialSum_last,
    prod_zpow_eq_zpow_sum Finset.univ (fun i : Fin n => (s i).1) hw]

/-- Expanding `P(u)^n` over all `n`-step paths `s : Fin n → W.jumpRange`. -/
theorem DirectedWalk.evalPReal_pow_eq_sum_walks (W : DirectedWalk) (n : ℕ) {u : ℝ} (hu : u ≠ 0) :
    (W.evalPReal u) ^ n =
      ∑ s : Fin n → W.jumpRange, (W.walkWeight s : ℝ) * u ^ (partialSum s (Fin.last n)) := by
  have h := evalP_pow_eq_sum_walks W n (Complex.ofReal_ne_zero.mpr hu)
  rw [W.evalP_ofReal] at h; exact_mod_cast h

/-- For every `u > 0`, the total weight of `n`-step bridges is at most `P(u)^n`. -/
theorem DirectedWalk.unboundedBridgeCount_le_evalPReal_pow (W : DirectedWalk) (n : ℕ) {u : ℝ}
    (hu : 0 < u) : (W.unboundedBridgeCount n : ℝ) ≤ (W.evalPReal u) ^ n := by
  classical
  rw [W.unboundedBridgeCount_def, Rat.cast_sum, W.evalPReal_pow_eq_sum_walks n (ne_of_gt hu)]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs with h
  · rw [isBridge_iff] at h; rw [h, zpow_zero, mul_one]
  · rw [Rat.cast_zero]
    exact mul_nonneg (Rat.cast_nonneg.mpr (W.walkWeight_nonneg s)) (zpow_nonneg (le_of_lt hu) _)

/-- Unbounded bridge counts are dominated by `P(τ)^n`. -/
theorem DirectedWalk.unboundedBridgeCount_le_pow_evalP_tau (W : DirectedWalk) (n : ℕ) :
    (W.unboundedBridgeCount n : ℝ) ≤ (W.evalPReal W.structuralConst) ^ n :=
  W.unboundedBridgeCount_le_evalPReal_pow n W.structuralConst_pos

/-- Height-exceeding bridge counts are dominated by `P(τ)^n`. -/
theorem DirectedWalk.bridgeExceedingCount_le_pow_evalP_tau (W : DirectedWalk) (h : ℝ) (n : ℕ) :
    (W.bridgeExceedingCount h n : ℝ) ≤ (W.evalPReal W.structuralConst) ^ n :=
  le_trans (Rat.cast_le.mpr (W.bridgeExceedingCount_le_unbounded h n))
    (W.unboundedBridgeCount_le_pow_evalP_tau n)

private lemma partialSum_snoc_castSucc {W : DirectedWalk} {n : ℕ} (s : Fin n → W.jumpRange)
    (j : W.jumpRange) (k : Fin (n + 1)) :
    partialSum (Fin.snoc s j) k.castSucc = partialSum s k := by
  rw [partialSum_def, partialSum_def]
  refine Finset.sum_bij (fun i hi => ⟨i.1, by
    rw [Finset.mem_filter] at hi; exact lt_of_lt_of_le hi.2 (Nat.le_of_lt_succ k.2)⟩)
    (fun i hi => by rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩)
    (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi => ⟨i.castSucc, by rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩,
      Fin.ext rfl⟩)
    fun i hi => by
      rw [Finset.mem_filter] at hi
      have hlt : i.1 < n := lt_of_lt_of_le hi.2 (Nat.le_of_lt_succ k.2)
      conv_lhs => rw [show i = (⟨i.1, hlt⟩ : Fin n).castSucc from Fin.ext rfl]
      rw [Fin.snoc_castSucc]

private lemma partialSum_snoc_last {W : DirectedWalk} {n : ℕ} (s : Fin n → W.jumpRange)
    (j : W.jumpRange) :
    partialSum (Fin.snoc s j) (Fin.last (n + 1)) = partialSum s (Fin.last n) + j.1 := by
  rw [partialSum_last, partialSum_last, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Equation (`eq:fnu`, `rhbridge.tex:532–535`): recurrence for bounded walk weights
`f_{n+1, m}` when `m ≤ h`. -/
theorem DirectedWalk.boundedWalkWeight_succ (W : DirectedWalk) (h : ℝ) (n : ℕ) (m : ℤ)
    (hm : (m : ℝ) ≤ h) :
    W.boundedWalkWeight h (n + 1) m =
      ∑ j ∈ W.jumpRange, W.weight j * W.boundedWalkWeight h n (m - j) := by
  classical
  rw [W.boundedWalkWeight_def]
  let e : (Fin (n + 1) → W.jumpRange) ≃ (Fin n → W.jumpRange) × W.jumpRange :=
    { toFun := fun s => (Fin.init s, s (Fin.last n))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun s => Fin.snoc_init_self s
      right_inv := fun p => by ext i <;> simp [Fin.init] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right,
    ← Finset.sum_coe_sort W.jumpRange (fun j => W.weight j * W.boundedWalkWeight h n (m - j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [W.boundedWalkWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcond :
      (StaysBelowHeight h (Fin.snoc s j) ∧ partialSum (Fin.snoc s j) (Fin.last (n + 1)) = m) ↔
      (StaysBelowHeight h s ∧ partialSum s (Fin.last n) = m - j.1) := by
    rw [staysBelowHeight_iff, staysBelowHeight_iff, partialSum_snoc_last]
    refine ⟨fun ⟨hst, hend⟩ => ⟨fun k => ?_, by omega⟩, fun ⟨hst, hend⟩ => ⟨fun k => ?_, by omega⟩⟩
    · have hk := hst k.castSucc; rwa [partialSum_snoc_castSucc] at hk
    · refine Fin.lastCases ?_ (fun k' => ?_) k
      · rw [partialSum_snoc_last, show partialSum s (Fin.last n) + j.1 = m by omega]; exact hm
      · rw [partialSum_snoc_castSucc]; exact hst k'
  have hwt : W.walkWeight (Fin.snoc s j) = W.weight j.1 * W.walkWeight s := by
    rw [W.walkWeight_def, W.walkWeight_def, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring
  change @ite _ (StaysBelowHeight h (Fin.snoc s j) ∧
      partialSum (Fin.snoc s j) (Fin.last (n + 1)) = m) (Classical.propDecidable _)
      (W.walkWeight (Fin.snoc s j)) 0 =
    W.weight j.1 * @ite _ (StaysBelowHeight h s ∧ partialSum s (Fin.last n) = m - j.1)
      (Classical.propDecidable _) (W.walkWeight s) 0
  by_cases h1 : StaysBelowHeight h (Fin.snoc s j) ∧
      partialSum (Fin.snoc s j) (Fin.last (n + 1)) = m
  · simp [h1, hcond.mp h1, hwt]
  · simp [h1, mt hcond.mpr h1]

private lemma summable_bridgeExceedingCount_mul_pow (W : DirectedWalk) (h : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) W.domSingularity) :
    Summable (fun n : ℕ => (W.bridgeExceedingCount h n : ℂ) * z ^ n) := by
  have hz_lt : ‖z‖ < W.domSingularity := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hP : 0 < W.evalPReal W.structuralConst := W.evalPReal_pos W.structuralConst_pos
  have hr_lt : ‖z‖ * W.evalPReal W.structuralConst < 1 := by
    rw [W.domSingularity_def] at hz_lt
    have hmul := mul_lt_mul_of_pos_right hz_lt hP
    rwa [inv_mul_cancel₀ (ne_of_gt hP)] at hmul
  refine Summable.of_norm_bounded (g := fun n : ℕ => (‖z‖ * W.evalPReal W.structuralConst) ^ n)
    (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg z) (le_of_lt hP)) hr_lt) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_ratCast,
    abs_of_nonneg (Rat.cast_nonneg.mpr (W.bridgeExceedingCount_nonneg h n)),
    mul_pow, mul_comm (‖z‖ ^ n)]
  exact mul_le_mul_of_nonneg_right (W.bridgeExceedingCount_le_pow_evalP_tau h n)
    (pow_nonneg (norm_nonneg z) n)

/-- The bridge-exceedance generating function `B_h(z)` is represented by its power series on
the open disk `‖z‖ < ρ = 1 / P(τ)`. -/
theorem DirectedWalk.hasFPowerSeriesOnBall_bridgeExceedingGF (W : DirectedWalk) (h : ℝ) :
    HasFPowerSeriesOnBall (W.bridgeExceedingGF h)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (W.bridgeExceedingCount h n : ℂ)))
      0 (ENNReal.ofReal W.domSingularity) := by
  set p := FormalMultilinearSeries.ofScalars ℂ (fun n => (W.bridgeExceedingCount h n : ℂ))
  have hρ_pos : 0 < W.domSingularity := W.domSingularity_pos
  refine ⟨?_, ENNReal.ofReal_pos.mpr hρ_pos, ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound p (1 : ℝ) fun n => ?_
    have hnorm : ‖p n‖ = (W.bridgeExceedingCount h n : ℝ) := by
      rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_ratCast,
        abs_of_nonneg (Rat.cast_nonneg.mpr (W.bridgeExceedingCount_nonneg h n))]
    have hP_pos : 0 < W.evalPReal W.structuralConst := W.evalPReal_pos W.structuralConst_pos
    rw [hnorm, Real.coe_toNNReal _ (le_of_lt hρ_pos), W.domSingularity_def]
    calc (W.bridgeExceedingCount h n : ℝ) * ((W.evalPReal W.structuralConst)⁻¹) ^ n
        ≤ (W.evalPReal W.structuralConst) ^ n * ((W.evalPReal W.structuralConst)⁻¹) ^ n :=
          mul_le_mul_of_nonneg_right (W.bridgeExceedingCount_le_pow_evalP_tau h n)
            (pow_nonneg (inv_nonneg.mpr (le_of_lt hP_pos)) n)
      _ = (W.evalPReal W.structuralConst * (W.evalPReal W.structuralConst)⁻¹) ^ n :=
          (mul_pow _ _ n).symm
      _ = 1 := by rw [mul_inv_cancel₀ (ne_of_gt hP_pos), one_pow]
  · intro y hy
    have hy_ball : y ∈ Metric.ball (0 : ℂ) W.domSingularity := by
      rwa [Metric.eball_ofReal] at hy
    rw [zero_add, W.bridgeExceedingGF_def]
    refine (summable_bridgeExceedingCount_mul_pow W h hy_ball).hasSum.congr_fun fun n => ?_
    simp [p, mul_comm]

/-- `B_h(z)` is holomorphic on the open disk `Metric.ball 0 ρ`. -/
theorem DirectedWalk.differentiableOn_bridgeExceedingGF (W : DirectedWalk) (h : ℝ) :
    DifferentiableOn ℂ (W.bridgeExceedingGF h) (Metric.ball 0 W.domSingularity) := by
  have h1 := (W.hasFPowerSeriesOnBall_bridgeExceedingGF h).analyticOnNhd.differentiableOn
  rwa [Metric.eball_ofReal] at h1

/-- For `h ≥ 0` and `‖z‖ < ρ`, `B_h(z) = z B̄_h(z)`. -/
theorem DirectedWalk.bridgeExceedingGF_eq_mul_bar (W : DirectedWalk) {h : ℝ} (hh : 0 ≤ h)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) W.domSingularity) :
    W.bridgeExceedingGF h z = z * W.bridgeExceedingGFBar h z := by
  rw [W.bridgeExceedingGF_def, W.bridgeExceedingGFBar_def]
  rw [(summable_bridgeExceedingCount_mul_pow W h hz).tsum_eq_zero_add,
    W.bridgeExceedingCount_zero hh, Rat.cast_zero, zero_mul, zero_add, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [pow_succ']; ring

/-! ### Section 3: Kernel Method Lagrange Algebra & Theorem 2 (`theo:heightm`) -/

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- The `k`-th Lagrange polynomial `Q_k(u) = ∏_{m ≠ k} (u - v_m)` (`eq:Piofi`). -/
noncomputable def lagrangeQ {d : ℕ} (v : Fin d → ℂ) (k : Fin d) : Polynomial ℂ :=
  ∏ m ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (v m))

lemma lagrangeQ_def {d : ℕ} (v : Fin d → ℂ) (k : Fin d) :
    lagrangeQ v k = ∏ m ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (v m)) := by
  unfold lagrangeQ; rfl

@[simp]
lemma lagrangeQ_eval {d : ℕ} (v : Fin d → ℂ) (k : Fin d) (u : ℂ) :
    (lagrangeQ v k).eval u = ∏ m ∈ Finset.univ.erase k, (u - v m) := by
  rw [lagrangeQ_def, Polynomial.eval_prod]; exact Finset.prod_congr rfl fun m _ => by simp

lemma lagrangeQ_eval_self_ne_zero {d : ℕ} {v : Fin d → ℂ} (hv : Function.Injective v)
    (k : Fin d) : (lagrangeQ v k).eval (v k) ≠ 0 := by
  rw [lagrangeQ_eval, Finset.prod_ne_zero_iff]
  exact fun m hm => sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hm).1 (hv heq).symm)

lemma lagrangeQ_eval_of_ne {d : ℕ} (v : Fin d → ℂ) {i k : Fin d} (hik : i ≠ k) :
    (lagrangeQ v k).eval (v i) = 0 := by
  rw [lagrangeQ_eval]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩) (sub_self (v i))

/-- Exact Cramer/Lagrange solution of the Vandermonde kernel system (`eq:Piofi`, `eq:flargerh`). -/
theorem lagrange_kernel_system {d : ℕ} (h : ℕ) {v : Fin d → ℂ} (hv_inj : Function.Injective v)
    (hv_ne : ∀ k, v k ≠ 0) :
    let c : Fin d → ℂ := fun k => (v k ^ (h + 1) * (lagrangeQ v k).eval (v k))⁻¹
    ∀ i : Fin d,
      (∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (h + 1) * lagrangeQ v k).eval (v i) =
        1 := by
  intro c i
  rw [eval_finset_sum_poly, Finset.sum_eq_single i]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, c]
    have hne := mul_ne_zero (pow_ne_zero (h + 1) (hv_ne i)) (lagrangeQ_eval_self_ne_zero hv_inj i)
    rw [mul_assoc, inv_mul_cancel₀ hne]
  · intro k _ hki; simp [lagrangeQ_eval_of_ne v (Ne.symm hki)]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma hasDerivAt_kernelPoly_eval (W : DirectedWalk) (z : ℂ) {u : ℂ} (hu : u ≠ 0) :
    (Polynomial.derivative (W.kernelPoly z)).eval u =
      (W.c : ℂ) * u ^ (W.c - 1) * (1 - z * W.evalP u) - z * u ^ W.c * W.derivP u := by
  have h1 := (W.kernelPoly z).hasDerivAt u
  have h2 : HasDerivAt (fun w : ℂ => w ^ W.c * (1 - z * W.evalP w))
      (((W.c : ℂ) * u ^ (W.c - 1)) * (1 - z * W.evalP u) + u ^ W.c * (0 - z * W.derivP u)) u :=
    (hasDerivAt_pow W.c u).mul
      ((hasDerivAt_const u (1 : ℂ)).sub ((W.hasDerivAt_evalP hu).const_mul z))
  have hev : (fun w : ℂ => (W.kernelPoly z).eval w) =ᶠ[nhds u]
      (fun w : ℂ => w ^ W.c * (1 - z * W.evalP w)) := by
    filter_upwards [isOpen_ne.mem_nhds hu] with w hw
    exact W.kernelPoly_eval_eq z hw
  rw [h1.unique (h2.congr_of_eventuallyEq hev)]; ring

private lemma eval_derivative_mul_prod_linear {n : ℕ} (a : ℂ) (r : Fin n → ℂ) (i : Fin n) :
    (Polynomial.derivative
      (Polynomial.C a * ∏ j : Fin n, (Polynomial.X - Polynomial.C (r j)))).eval (r i) =
      a * ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  have hfac : Polynomial.C a * ∏ j : Fin n, (Polynomial.X - Polynomial.C (r j)) =
      (Polynomial.X - Polynomial.C (r i)) *
        (Polynomial.C a * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j))) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - Polynomial.C (r j))
      (Finset.mem_univ i)]; ring
  rw [hfac, Polynomial.derivative_mul]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
    one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod]

private lemma partial_fraction_simple_roots {n : ℕ} {a : ℂ} (ha : a ≠ 0) {r : Fin n → ℂ}
    (hr : Function.Injective r) (P : Polynomial ℂ) :
    let K : Polynomial ℂ := Polynomial.C a * ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))
    ∃ Q : Polynomial ℂ, ∀ w : ℂ, (∀ i, w ≠ r i) →
      P.eval w / K.eval w =
        Q.eval w + ∑ i : Fin n, (P.eval (r i) / (Polynomial.derivative K).eval (r i)) *
          (w - r i)⁻¹ := by
  intro K
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨Polynomial.C a⁻¹ * P, fun w _ => ?_⟩
    simp [K, div_eq_inv_mul]
  set K₀ : Polynomial ℂ := ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))
  have hK₀_monic : K₀.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)
  have hK₀_deg : K₀.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)]
    simp
  refine ⟨Polynomial.C a⁻¹ * (P /ₘ K₀), fun w hw => ?_⟩
  set Rem : Polynomial ℂ := P %ₘ K₀
  have hdiv : Rem + K₀ * (P /ₘ K₀) = P := Polynomial.modByMonic_add_div P K₀
  have hRem_eval : ∀ i : Fin n, Rem.eval (r i) = P.eval (r i) := fun i => by
    have hK₀i : K₀.eval (r i) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have := congrArg (Polynomial.eval (r i)) hdiv
    simpa [hK₀i] using this
  let L : Polynomial ℂ :=
    ∑ i : Fin n, Polynomial.C (P.eval (r i) / (Polynomial.derivative K).eval (r i)) *
      (Polynomial.C a * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j)))
  have hRem_eq_L : Rem = L := by
    have hdeg_Rem : Rem.natDegree < n := by
      rw [← hK₀_deg]
      exact Polynomial.natDegree_modByMonic_lt P hK₀_monic (by
        intro hK₀1; rw [hK₀1, Polynomial.natDegree_one] at hK₀_deg; exact hn0 hK₀_deg.symm)
    have hdeg_L : L.natDegree < n := by
      have hle : L.natDegree ≤ n - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => by
          have hp_deg : (∏ j ∈ Finset.univ.erase i,
              (Polynomial.X - Polynomial.C (r j))).natDegree = n - 1 := by
            rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (r j)]
            simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
          exact le_trans (Polynomial.natDegree_C_mul_le _ _)
            (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hp_deg))
      omega
    have hdiff_eval : ∀ x ∈ Finset.univ.image r, (Rem - L).eval x = 0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [Polynomial.eval_sub, hRem_eval i, sub_eq_zero]
      simp only [L, eval_finset_sum_poly]
      rw [Finset.sum_eq_single i]
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have hder := eval_derivative_mul_prod_linear a r i
        have hder_ne : (Polynomial.derivative K).eval (r i) ≠ 0 := by
          rw [show (Polynomial.derivative K).eval (r i) =
              a * ∏ j ∈ Finset.univ.erase i, (r i - r j) from hder]
          exact mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun j hj =>
            sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hj).1 (hr heq).symm))
        have hprod_eq : a * ∏ j ∈ Finset.univ.erase i,
            (Polynomial.X - Polynomial.C (r j)).eval (r i) =
              (Polynomial.derivative K).eval (r i) := by
          rw [show (Polynomial.derivative K).eval (r i) =
              a * ∏ j ∈ Finset.univ.erase i, (r i - r j) from hder]
          congr 1; exact Finset.prod_congr rfl fun j _ => by simp
        rw [hprod_eq, div_mul_cancel₀ _ hder_ne]
      · intro j _ hji
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have h0 : (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r l)).eval (r i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩) (by simp)
        rw [h0, mul_zero, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    have hcard : (Finset.univ.image r).card = n := by
      rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
    have hdeg_diff : (Rem - L).natDegree < (Finset.univ.image r).card := by
      rw [hcard]
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hdeg_Rem hdeg_L)
    exact sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
      (Rem - L) (Finset.univ.image r) hdiff_eval hdeg_diff)
  have hK₀w_ne : K₀.eval w ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simp [sub_ne_zero.mpr (hw i)]
  have hKw_eq : K.eval w = a * K₀.eval w := by simp [K, K₀]
  have hPw : P.eval w = K₀.eval w * (P /ₘ K₀).eval w + L.eval w := by
    have := congrArg (Polynomial.eval w) hdiv
    simp only [Polynomial.eval_add, Polynomial.eval_mul] at this
    rw [← this, hRem_eq_L]; ring
  rw [hPw, add_div]
  have hfirst : K₀.eval w * (P /ₘ K₀).eval w / K.eval w =
      (Polynomial.C a⁻¹ * (P /ₘ K₀)).eval w := by
    rw [hKw_eq, Polynomial.eval_mul, Polynomial.eval_C, mul_comm a (K₀.eval w),
      mul_div_mul_left _ _ hK₀w_ne, div_eq_inv_mul]
  rw [hfirst]; congr 1
  rw [show L.eval w = ∑ i : Fin n,
      (Polynomial.C (P.eval (r i) / (Polynomial.derivative K).eval (r i)) *
        (Polynomial.C a * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j)))).eval w
      from eval_finset_sum_poly _ _ _, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hKfac : K.eval w = (w - r i) * (a * ∏ j ∈ Finset.univ.erase i, (w - r j)) := by
    simp only [K, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hpe := Finset.mul_prod_erase Finset.univ
      (fun j : Fin n => (Polynomial.X - Polynomial.C (r j)).eval w) (Finset.mem_univ i)
    rw [← hpe]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
  have hnum : (Polynomial.C (P.eval (r i) / (Polynomial.derivative K).eval (r i)) *
      (Polynomial.C a * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j)))).eval w =
      (P.eval (r i) / (Polynomial.derivative K).eval (r i)) *
        (a * ∏ j ∈ Finset.univ.erase i, (w - r j)) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
  have hprod_ne : a * ∏ j ∈ Finset.univ.erase i, (w - r j) ≠ 0 :=
    mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hw j))
  rw [hnum, hKfac, mul_div_mul_right _ _ hprod_ne, div_eq_mul_inv]

/-- Total weight of `n`-step paths of `W` ending at integer altitude `m`. -/
def DirectedWalk.altitudeWalkCount (W : DirectedWalk) (n : ℕ) (m : ℤ) : ℚ :=
  ∑ s : Fin n → W.jumpRange, if partialSum s (Fin.last n) = m then W.walkWeight s else 0

lemma DirectedWalk.altitudeWalkCount_def (W : DirectedWalk) (n : ℕ) (m : ℤ) :
    W.altitudeWalkCount n m =
      ∑ s : Fin n → W.jumpRange, if partialSum s (Fin.last n) = m then W.walkWeight s else 0 := by
  unfold DirectedWalk.altitudeWalkCount; rfl

/-- Generating function `W_m(z) = ∑_{n ≥ 0} [u^m] P(u)^n z^n` of paths ending at altitude `m`. -/
noncomputable def DirectedWalk.altitudeGF (W : DirectedWalk) (m : ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (W.altitudeWalkCount n m : ℂ) * z ^ n

lemma DirectedWalk.altitudeGF_def (W : DirectedWalk) (m : ℤ) (z : ℂ) :
    W.altitudeGF m z = ∑' n : ℕ, (W.altitudeWalkCount n m : ℂ) * z ^ n := by
  unfold DirectedWalk.altitudeGF; rfl

private lemma circleIntegral_zpow_zero {R : ℝ} (hR : 0 < R) (k : ℤ) :
    (∮ w in C((0 : ℂ), R), w ^ k) = if k = -1 then 2 * Real.pi * Complex.I else 0 := by
  by_cases hk : k = -1
  · subst hk; simp only [↓reduceIte, zpow_neg_one]
    simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) hR.ne'
  · simp only [hk, ↓reduceIte]
    have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast (show (k + 1 : ℤ) ≠ 0 by omega)
    refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
      (f := fun w : ℂ => (k + 1 : ℂ)⁻¹ * w ^ (k + 1)) hR.le fun w hw => ?_
    have hw0 : w ≠ 0 := fun h0 => by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw; linarith
    have hz := (hasDerivAt_zpow (k + 1) w (Or.inl hw0)).const_mul ((k + 1 : ℂ)⁻¹)
    rw [show ((k + 1 : ℤ) : ℂ) = (k : ℂ) + 1 by push_cast; ring, add_sub_cancel_right,
      ← mul_assoc, inv_mul_cancel₀ hk1, one_mul] at hz
    exact hz.hasDerivWithinAt

private lemma circleIntegral_evalP_pow (W : DirectedWalk) (n : ℕ) (m : ℤ) {R : ℝ}
    (hR : 0 < R) :
    (2 * Real.pi * Complex.I)⁻¹ *
        ∮ w in C((0 : ℂ), R), w ^ (-m - 1 : ℤ) * (W.evalP w) ^ n =
      (W.altitudeWalkCount n m : ℂ) := by
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hsphere_ne : ∀ w ∈ Metric.sphere (0 : ℂ) R, w ≠ 0 := fun w hw h0 => by
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw; linarith
  have hint_eq : ∮ w in C((0 : ℂ), R), w ^ (-m - 1 : ℤ) * (W.evalP w) ^ n =
      ∮ w in C((0 : ℂ), R), ∑ s : Fin n → W.jumpRange,
        (W.walkWeight s : ℂ) * w ^ (partialSum s (Fin.last n) - m - 1) := by
    refine circleIntegral.integral_congr hR.le fun w hw => ?_
    rw [evalP_pow_eq_sum_walks W n (hsphere_ne w hw), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_left_comm, ← zpow_add₀ (hsphere_ne w hw)]; congr 2; omega
  have hci : ∀ s : Fin n → W.jumpRange, CircleIntegrable
      (fun w : ℂ => (W.walkWeight s : ℂ) * w ^ (partialSum s (Fin.last n) - m - 1)) 0 R :=
    fun s => ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul
      (continuousOn_id.zpow₀ _ fun w hw => Or.inl (hsphere_ne w hw)))
  rw [hint_eq, circleIntegral.integral_fun_sum fun s _ => hci s, W.altitudeWalkCount_def,
    Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [circleIntegral.integral_const_mul, circleIntegral_zpow_zero hR]
  split_ifs with h1 h2
  · rw [← mul_assoc, mul_comm ((2 * (Real.pi : ℂ) * Complex.I)⁻¹), mul_assoc,
      inv_mul_cancel₀ h2pi_ne, mul_one]
  · omega
  · omega
  · simp

/-- Generating function identity `W_m(z) = (2πi)⁻¹ ∮ w^{-m-1} / (1 - z P(w)) dw` whenever
`‖z P(w)‖ < 1` on the circle `|w| = R`. -/
theorem DirectedWalk.altitudeGF_eq_circleIntegral (W : DirectedWalk) (m : ℤ) {z : ℂ} {R : ℝ}
    (hR : 0 < R) (hbound : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖z * W.evalP w‖ < 1) :
    W.altitudeGF m z =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ w in C((0 : ℂ), R), w ^ (-m - 1 : ℤ) / (1 - z * W.evalP w) := by
  have hsphere_ne : ∀ w ∈ Metric.sphere (0 : ℂ) R, w ≠ 0 := fun w hw h0 => by
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw; linarith
  have hcont_P : ContinuousOn W.evalP (Metric.sphere (0 : ℂ) R) := fun w hw =>
    (W.hasDerivAt_evalP (hsphere_ne w hw)).continuousAt.continuousWithinAt
  have hcont_norm : ContinuousOn (fun w : ℂ => ‖z * W.evalP w‖) (Metric.sphere (0 : ℂ) R) :=
    (continuousOn_const.mul hcont_P).norm
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMaxOn
    ⟨(R : ℂ), by simp [abs_of_pos hR]⟩ hcont_norm
  set M : ℝ := ‖z * W.evalP w₀‖
  set f : ℕ → ℂ → ℂ := fun n w => w ^ (-m - 1 : ℤ) * (z * W.evalP w) ^ n
  set u : ℕ → ℝ := fun n => R ^ (-m - 1 : ℤ) * M ^ n
  have hu : Summable u := (summable_geometric_of_lt_one (norm_nonneg _) (hbound w₀ hw₀)).mul_left _
  have hfu : ∀ n w, w ∈ Metric.sphere (0 : ℂ) R → ‖f n w‖ ≤ u n := fun n w hw => by
    have hwn : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    calc ‖f n w‖ = ‖w‖ ^ (-m - 1 : ℤ) * ‖z * W.evalP w‖ ^ n := by simp [f, norm_zpow, norm_pow]
      _ ≤ u n := by
        rw [hwn]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax hw) n)
          (zpow_nonneg hR.le _)
  have hlim_geom : TendstoUniformlyOn (fun N w => ∑ n ∈ Finset.range N, f n w)
      (fun w => w ^ (-m - 1 : ℤ) / (1 - z * W.evalP w)) Filter.atTop
      (Metric.sphere (0 : ℂ) R) := by
    refine (tendstoUniformlyOn_tsum_nat hu hfu).congr_right fun w hw => ?_
    simp only [f, tsum_mul_left, tsum_geometric_of_norm_lt_one (hbound w hw), div_eq_mul_inv]
  have hf_cont : ∀ n : ℕ, ContinuousOn (f n) (Metric.sphere (0 : ℂ) R) := fun n =>
    (continuousOn_id.zpow₀ (-m - 1) fun w hw => Or.inl (hsphere_ne w hw)).mul
      ((continuousOn_const.mul hcont_P).pow n)
  have hpart_cont : ∀ N : ℕ,
      ContinuousOn (fun w => ∑ n ∈ Finset.range N, f n w) (Metric.sphere (0 : ℂ) R) := by
    intro N; induction N with
    | zero => simp [continuousOn_const]
    | succ N ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hf_cont N)
  have hterm_eq : ∀ n : ℕ,
      (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C((0 : ℂ), R), f n w =
        (W.altitudeWalkCount n m : ℂ) * z ^ n := fun n => by
    have hmul : ∀ w : ℂ, f n w = z ^ n * (w ^ (-m - 1 : ℤ) * (W.evalP w) ^ n) := fun w => by
      simp only [f, mul_pow]; ring
    simp_rw [hmul, circleIntegral.integral_const_mul, mul_left_comm _ (z ^ n),
      circleIntegral_evalP_pow W n m hR, mul_comm (z ^ n)]
  have hpart_eq : ∀ N : ℕ,
      (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C((0 : ℂ), R), ∑ n ∈ Finset.range N, f n w =
        ∑ n ∈ Finset.range N, (W.altitudeWalkCount n m : ℂ) * z ^ n := fun N => by
    rw [circleIntegral.integral_fun_sum fun n _ => (hf_cont n).circleIntegrable hR.le,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => hterm_eq n
  have hsumm : Summable (fun n : ℕ => (W.altitudeWalkCount n m : ℂ) * z ^ n) := by
    refine Summable.of_norm_bounded (hu.mul_left R) fun n => ?_
    rw [← hterm_eq n]
    simpa [smul_eq_mul] using
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le (hfu n)
  rw [W.altitudeGF_def]
  refine tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat ?_
  have htend := (tendsto_const_nhds (x := (2 * Real.pi * Complex.I)⁻¹)).mul
    (hlim_geom.tendsto_circleIntegral_of_continuousOn hR.le
      (Filter.Eventually.of_forall hpart_cont))
  simpa only [hpart_eq] using htend

/-- **Theorem 2** (`theo:heightm`, Banderier–Flajolet 2002): Cauchy integral representation of
`[u^m] (1 - z P(u))⁻¹` for `m < c` in terms of the small kernel roots `u_j` and their derivatives
`u'_j`, together with the generating function equality `W_m(z) = [u^m](1 - z P(u))⁻¹` whenever
`‖z P(w)‖ < 1` on `|w| = R`. -/
theorem theorem_heightm (W : DirectedWalk) {z : ℂ} (hz : z ≠ 0) (m : ℤ) (hm : m < W.c)
    {R : ℝ} (hR : 0 < R)
    (u : Fin W.c → ℂ) (v : Fin W.d → ℂ) (u' : Fin W.c → ℂ)
    (hfac : W.kernelPoly z =
      Polynomial.C (-(W.weight W.d : ℂ) * z) *
        (∏ j : Fin W.c, (Polynomial.X - Polynomial.C (u j))) *
        (∏ k : Fin W.d, (Polynomial.X - Polynomial.C (v k))))
    (hu_inj : Function.Injective u)
    (hu_ne : ∀ j, u j ≠ 0) (hu_lt : ∀ j, ‖u j‖ < R) (hv_gt : ∀ k, R < ‖v k‖)
    (hu' : ∀ j, 1 + z ^ 2 * W.derivP (u j) * u' j = 0) :
    (2 * Real.pi * Complex.I)⁻¹ *
        ∮ w in C((0 : ℂ), R), w ^ (-m - 1 : ℤ) / (1 - z * W.evalP w) =
      z * ∑ j : Fin W.c, u' j / (u j) ^ (m + 1 : ℤ) ∧
    ((∀ w ∈ Metric.sphere (0 : ℂ) R, ‖z * W.evalP w‖ < 1) →
      W.altitudeGF m z = z * ∑ j : Fin W.c, u' j / (u j) ^ (m + 1 : ℤ)) := by
  let a : ℂ := -(W.weight W.d : ℂ) * z
  have ha : a ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Rat.cast_ne_zero.mpr (ne_of_gt W.weight_d_pos))) hz
  let K_in : Polynomial ℂ := ∏ j : Fin W.c, (Polynomial.X - Polynomial.C (u j))
  let K_out_poly : Polynomial ℂ :=
    Polynomial.C a * ∏ k : Fin W.d, (Polynomial.X - Polynomial.C (v k))
  let K_out : ℂ → ℂ := fun w => K_out_poly.eval w
  have hK_split : W.kernelPoly z = K_in * K_out_poly := by
    rw [hfac]; simp only [K_in, K_out_poly, a]; ring
  have hK_out_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) R, K_out w ≠ 0 := fun w hw => by
    simp only [K_out, K_out_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr fun heq => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, heq] at hw; linarith [hv_gt k]
  set N : ℕ := (W.c - 1 - m).toNat
  have hN_eq : (N : ℤ) = (W.c : ℤ) - 1 - m := by omega
  let g : ℂ → ℂ := fun w => w ^ N / K_out w
  have hg_diff : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R) :=
    ⟨(differentiable_pow N).differentiableOn.div K_out_poly.differentiable.differentiableOn
        (fun w hw => hK_out_ne w (Metric.ball_subset_closedBall hw)),
     by rw [closure_ball (0 : ℂ) hR.ne']
        exact (continuous_pow N).continuousOn.div
          K_out_poly.differentiable.continuous.continuousOn hK_out_ne⟩
  rcases partial_fraction_simple_roots one_ne_zero hu_inj (1 : Polynomial ℂ) with ⟨Q, hPF⟩
  have hsphere_ne : ∀ w ∈ Metric.sphere (0 : ℂ) R, ∀ j : Fin W.c, w ≠ u j := fun w hw j heq => by
    rw [Metric.mem_sphere, dist_zero_right, heq] at hw; linarith [hu_lt j]
  have hint_eq :
      ∮ w in C((0 : ℂ), R), w ^ (-m - 1 : ℤ) / (1 - z * W.evalP w) =
      ∮ w in C((0 : ℂ), R), (Q.eval w * g w +
        ∑ j : Fin W.c, ((Polynomial.derivative K_in).eval (u j))⁻¹ * ((w - u j)⁻¹ * g w)) := by
    refine circleIntegral.integral_congr hR.le fun w hw => ?_
    have hw_ne : w ≠ 0 := fun h0 => by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw; linarith
    have hpow : w ^ N = w ^ W.c * w ^ (-m - 1 : ℤ) := by
      rw [← zpow_natCast w N, ← zpow_natCast w W.c, ← zpow_add₀ hw_ne, hN_eq]; congr 1; omega
    have hLHS : w ^ (-m - 1 : ℤ) / (1 - z * W.evalP w) = (K_in.eval w)⁻¹ * g w := by
      rw [← mul_div_mul_left (w ^ (-m - 1 : ℤ)) _ (pow_ne_zero _ hw_ne), ← hpow,
        ← W.kernelPoly_eval_eq z hw_ne, show (W.kernelPoly z).eval w = K_in.eval w * K_out w by
          rw [hK_split, Polynomial.eval_mul]]
      simp only [g, div_eq_mul_inv, mul_inv]; ring
    have hPFw := hPF w (hsphere_ne w hw)
    have hC1 : Polynomial.C (1 : ℂ) * ∏ j : Fin W.c, (Polynomial.X - Polynomial.C (u j)) =
        K_in := by simp [K_in]
    rw [hC1, Polynomial.eval_one, one_div] at hPFw
    rw [hLHS, hPFw, add_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]
  have hg_cont_sph : ContinuousOn g (Metric.sphere (0 : ℂ) R) :=
    hg_diff.continuousOn.mono
      (by rw [closure_ball (0 : ℂ) hR.ne']; exact Metric.sphere_subset_closedBall)
  have hQg_diff : DiffContOnCl ℂ (fun w => Q.eval w * g w) (Metric.ball (0 : ℂ) R) :=
    ⟨Q.differentiable.differentiableOn.mul hg_diff.1,
      Q.differentiable.continuous.continuousOn.mul hg_diff.2⟩
  have hQg_int : CircleIntegrable (fun w => Q.eval w * g w) 0 R :=
    ContinuousOn.circleIntegrable hR.le (Q.differentiable.continuous.continuousOn.mul hg_cont_sph)
  have hterm_int : ∀ j : Fin W.c, CircleIntegrable
      (fun w : ℂ => ((Polynomial.derivative K_in).eval (u j))⁻¹ * ((w - u j)⁻¹ * g w)) 0 R :=
    fun j => ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul
      ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
        fun w hw => sub_ne_zero.mpr (hsphere_ne w hw j)).mul hg_cont_sph))
  have hsum_int : CircleIntegrable (fun w : ℂ =>
      ∑ j : Fin W.c, ((Polynomial.derivative K_in).eval (u j))⁻¹ * ((w - u j)⁻¹ * g w)) 0 R := by
    convert CircleIntegrable.sum Finset.univ (fun j _ => hterm_int j) using 1
    ext w; simp [Finset.sum_apply]
  have hcontour : (2 * Real.pi * Complex.I)⁻¹ *
      ∮ w in C((0 : ℂ), R), w ^ (-m - 1 : ℤ) / (1 - z * W.evalP w) =
      z * ∑ j : Fin W.c, u' j / (u j) ^ (m + 1 : ℤ) := by
    rw [hint_eq, circleIntegral.integral_add hQg_int hsum_int,
      hQg_diff.circleIntegral_eq_zero hR.le, zero_add,
      circleIntegral.integral_fun_sum fun j _ => hterm_int j, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [circleIntegral.integral_const_mul, mul_left_comm]
    have hcauchy : (2 * Real.pi * Complex.I)⁻¹ *
        ∮ w in C((0 : ℂ), R), (w - u j)⁻¹ * g w = g (u j) := by
      simpa [smul_eq_mul] using hg_diff.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
        (by rw [Metric.mem_ball, dist_zero_right]; exact hu_lt j)
    have hK_in_uj : K_in.eval (u j) = 0 := by
      simp only [K_in,
        Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have hder_split : (Polynomial.derivative (W.kernelPoly z)).eval (u j) =
        (Polynomial.derivative K_in).eval (u j) * K_out (u j) := by
      rw [hK_split, Polynomial.derivative_mul]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hK_in_uj, zero_mul, add_zero, K_out]
    have h1zP : 1 - z * W.evalP (u j) = 0 := by
      have hKuj : (W.kernelPoly z).eval (u j) = 0 := by
        rw [hK_split, Polynomial.eval_mul, hK_in_uj, zero_mul]
      rw [W.kernelPoly_eval_eq z (hu_ne j)] at hKuj
      exact (mul_eq_zero.mp hKuj).resolve_left (pow_ne_zero _ (hu_ne j))
    rw [hcauchy, show ((Polynomial.derivative K_in).eval (u j))⁻¹ * g (u j) =
        u j ^ N / (Polynomial.derivative (W.kernelPoly z)).eval (u j) by
      simp only [g, hder_split, div_eq_mul_inv, mul_inv]; ring,
      hasDerivAt_kernelPoly_eval W z (hu_ne j), h1zP, mul_zero, zero_sub]
    have hderivP_ne : W.derivP (u j) ≠ 0 := fun h0 => by
      have := hu' j; rw [h0, mul_zero, zero_mul, add_zero] at this; exact one_ne_zero this
    rw [mul_div_assoc', div_eq_div_iff (neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero hz (pow_ne_zero _ (hu_ne j))) hderivP_ne)) (zpow_ne_zero _ (hu_ne j)),
      show u j ^ N * u j ^ (m + 1 : ℤ) = u j ^ W.c by
        rw [← zpow_natCast (u j) N, ← zpow_add₀ (hu_ne j), hN_eq, ← zpow_natCast (u j) W.c]
        congr 1; omega]
    linear_combination u j ^ W.c * hu' j
  exact ⟨hcontour, fun hnorm => (W.altitudeGF_eq_circleIntegral m hR hnorm).trans hcontour⟩

/-! ### Section 4: Lemma 1 (`lem:domin`, Banderier–Flajolet Lemma 2) -/

private lemma pow_gcd_eq_one_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℕ) {w : ℂ}
    (hw : ∀ x ∈ s, w ^ (f x) = 1) : w ^ (s.gcd f) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.gcd_insert]
    change w ^ Nat.gcd (f a) (s.gcd f) = 1
    have ha1 : w ^ (f a) = 1 := hw a (Finset.mem_insert_self a s)
    have hs1 : w ^ (s.gcd f) = 1 := ih fun x hx => hw x (Finset.mem_insert_of_mem hx)
    by_cases hw0 : w = 0
    · subst hw0
      by_cases hfa : f a = 0
      · rw [hfa, Nat.gcd_zero_left]; exact hs1
      · rw [zero_pow hfa] at ha1; exact absurd ha1 zero_ne_one
    · have hbez := Nat.gcd_eq_gcd_ab (f a) (s.gcd f)
      rw [← zpow_natCast w (Nat.gcd (f a) (s.gcd f)), hbez, zpow_add₀ hw0,
        zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ha1, hs1, one_zpow, one_zpow, mul_one]

/-- Equation (`eq:triangle`): for an aperiodic walk, `‖P(r e^{it})‖ < P(r)` whenever `r > 0`
and `t` is not an integer multiple of `2π`. -/
theorem DirectedWalk.norm_evalP_lt_of_aperiodic (W : DirectedWalk) (haper : W.IsAperiodic)
    {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : ∀ k : ℤ, t ≠ 2 * Real.pi * k) :
    ‖W.evalP ((r : ℂ) * Complex.exp (Complex.I * t))‖ < W.evalPReal r := by
  set w : ℂ := Complex.exp (Complex.I * t)
  set u : ℂ := (r : ℂ) * w
  have hw_norm : ‖w‖ = 1 := by
    simp only [w, mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I]
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  have hu_pow : ∀ j : ℤ, u ^ j = ((r ^ j : ℝ) : ℂ) * w ^ j := fun j => by
    rw [mul_zpow, Complex.ofReal_zpow]
  have hle : ‖W.evalP u‖ ≤ W.evalPReal r := by
    rw [W.evalP_def, W.evalPReal_def]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
    have hw_nn : (0 : ℝ) ≤ (W.weight j : ℝ) := Rat.cast_nonneg.mpr (W.weight_nonneg j)
    simp only [hu_pow, norm_mul, Complex.norm_ratCast, Complex.norm_real, norm_zpow, hw_norm,
      one_zpow, mul_one, Real.norm_of_nonneg (le_of_lt hr), abs_of_nonneg hw_nn]
    exact le_rfl
  refine lt_of_le_of_ne hle fun heq => ?_
  set Z : ℂ := w ^ (W.c : ℤ) * W.evalP u
  have hZ_norm : ‖Z‖ = W.evalPReal r := by
    rw [norm_mul, norm_zpow, hw_norm, one_zpow, one_mul, heq]
  have hZ_ne : Z ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hZ_norm; linarith [W.evalPReal_pos hr]
  set ζ : ℂ := Z / (‖Z‖ : ℂ)
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Z),
      div_self (norm_ne_zero_iff.mpr hZ_ne)]
  have hZ_eq : (Z * starRingEnd ℂ ζ).re = W.evalPReal r := by
    have hmul : Z * starRingEnd ℂ Z = ((‖Z‖ : ℝ) ^ 2 : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have h1 : Z * starRingEnd ℂ ζ = (‖Z‖ : ℂ) := by
      simp only [ζ, map_div₀, Complex.conj_ofReal, ← mul_div_assoc, hmul, sq]
      rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hZ_ne))]
    rw [h1, Complex.ofReal_re, hZ_norm]
  have hZ_expand : Z = ∑ j ∈ W.jumpRange,
      (((W.weight j : ℝ) * r ^ j : ℝ) : ℂ) * w ^ (j + W.c) := by
    simp only [Z, W.evalP_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu_pow j, zpow_add₀ hw_ne]; push_cast; ring
  have hre_sum : ∑ j ∈ W.jumpRange,
      ((W.weight j : ℝ) * r ^ j) * (1 - (w ^ (j + W.c) * starRingEnd ℂ ζ).re) = 0 := by
    have h1 : ∑ j ∈ W.jumpRange,
        ((W.weight j : ℝ) * r ^ j) * (w ^ (j + W.c) * starRingEnd ℂ ζ).re = W.evalPReal r := by
      rw [← hZ_eq, hZ_expand, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc (((W.weight j : ℝ) * r ^ j : ℝ) : ℂ), Complex.re_ofReal_mul]
    rw [W.evalPReal_def] at h1
    calc ∑ j ∈ W.jumpRange, ((W.weight j : ℝ) * r ^ j) * (1 - (w ^ (j + W.c) * starRingEnd ℂ ζ).re)
        = (∑ j ∈ W.jumpRange, (W.weight j : ℝ) * r ^ j) -
          (∑ j ∈ W.jumpRange,
            ((W.weight j : ℝ) * r ^ j) * (w ^ (j + W.c) * starRingEnd ℂ ζ).re) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h1, sub_self]
  have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
    have hre_le : (w ^ (j + W.c) * starRingEnd ℂ ζ).re ≤ 1 := by
      calc (w ^ (j + W.c) * starRingEnd ℂ ζ).re ≤ ‖w ^ (j + W.c) * starRingEnd ℂ ζ‖ :=
            Complex.re_le_norm _
        _ = 1 := by rw [norm_mul, norm_zpow, hw_norm, one_zpow, Complex.norm_conj, hζ_norm, mul_one]
    exact mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j))
      (zpow_nonneg (le_of_lt hr) j)) (sub_nonneg.mpr hre_le)).mp hre_sum
  have hw_eq_zeta : ∀ j ∈ W.jumpSet, w ^ (j + W.c) = ζ := by
    intro j hj
    have hj_range : j ∈ W.jumpRange := by
      rw [W.jumpSet_def] at hj; exact Finset.mem_of_mem_filter j hj
    have hw_pos : 0 < (W.weight j : ℝ) * r ^ j :=
      mul_pos (Rat.cast_pos.mpr (W.mem_jumpSet_iff.mp hj)) (zpow_pos hr j)
    have hre1 : (w ^ (j + W.c) * starRingEnd ℂ ζ).re = 1 := by
      rcases mul_eq_zero.mp (hzero_each j hj_range) with h1 | h2 <;> linarith
    have hnorm1 : ‖w ^ (j + W.c) * starRingEnd ℂ ζ‖ = 1 := by
      rw [norm_mul, norm_zpow, hw_norm, one_zpow, Complex.norm_conj, hζ_norm, mul_one]
    have him0 : (w ^ (j + W.c) * starRingEnd ℂ ζ).im = 0 := by
      have hsq := Complex.normSq_eq_norm_sq (w ^ (j + W.c) * starRingEnd ℂ ζ)
      rw [Complex.normSq_apply, hnorm1, hre1] at hsq; nlinarith
    have hζζ : starRingEnd ℂ ζ * ζ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]; norm_num
    have hprod1 : w ^ (j + W.c) * starRingEnd ℂ ζ = 1 := Complex.ext hre1 him0
    calc w ^ (j + W.c) = (w ^ (j + W.c) * starRingEnd ℂ ζ) * ζ := by rw [mul_assoc, hζζ, mul_one]
      _ = ζ := by rw [hprod1, one_mul]
  have hζ_one : ζ = 1 := by
    have h := hw_eq_zeta (-(W.c : ℤ)) W.neg_c_mem_jumpSet; simpa using h.symm
  have hw_pow_one : ∀ j ∈ W.jumpSet, w ^ (j + W.c).natAbs = 1 := fun j hj => by
    have hj_range : j ∈ W.jumpRange := by
      rw [W.jumpSet_def] at hj; exact Finset.mem_of_mem_filter j hj
    have hnn : 0 ≤ j + W.c := by rw [W.mem_jumpRange_iff] at hj_range; omega
    have h1 := hw_eq_zeta j hj; rw [hζ_one] at h1
    rwa [← Int.natAbs_of_nonneg hnn, zpow_natCast] at h1
  have hgcd_one : W.jumpSet.gcd (fun j => (j + W.c).natAbs) = 1 := by
    rw [← W.fundamentalPeriod_def, ← W.isAperiodic_iff]; exact haper
  have hw1 : w = 1 := by
    simpa [hgcd_one] using pow_gcd_eq_one_of_forall W.jumpSet (fun j => (j + W.c).natAbs) hw_pow_one
  rcases Complex.exp_eq_one_iff.mp hw1 with ⟨k, hk⟩
  apply ht k
  have hk' : (t : ℂ) = (2 * Real.pi * k : ℝ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero; push_cast; linear_combination hk
  exact_mod_cast hk'

/-- For every `x ∈ (0, ρ)`, there is a unique dominant small real root `u₁ ∈ (0, τ)` of
`1 - x P(u) = 0`. -/
theorem DirectedWalk.existsUnique_domSmallRoot (W : DirectedWalk) {x : ℝ} (hx0 : 0 < x)
    (hx : x < W.domSingularity) :
    ∃! u : ℝ, 0 < u ∧ u < W.structuralConst ∧ 1 - x * W.evalPReal u = 0 := by
  have hτ : 0 < W.structuralConst := W.structuralConst_pos
  have hPτ_lt : W.evalPReal W.structuralConst < x⁻¹ := by
    rw [W.domSingularity_def] at hx
    exact (lt_inv_comm₀ hx0 (W.evalPReal_pos hτ)).mp hx
  set c_wt : ℝ := (W.weight (-(W.c : ℤ)) : ℝ)
  have hc_wt_pos : 0 < c_wt := Rat.cast_pos.mpr W.weight_neg_c_pos
  set a : ℝ := min (W.structuralConst / 2) (min 1 (c_wt / (x⁻¹ + 1)))
  have ha_pos : 0 < a :=
    lt_min (half_pos hτ) (lt_min zero_lt_one (div_pos hc_wt_pos (by linarith [inv_pos.mpr hx0])))
  have ha_lt_τ : a < W.structuralConst := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hτ)
  have ha_le1 : a ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ha_div : a ≤ c_wt / (x⁻¹ + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hPa_ge : x⁻¹ + 1 ≤ W.evalPReal a := by
    rw [W.evalPReal_def]
    have hmem : -(W.c : ℤ) ∈ W.jumpRange := by
      rw [W.mem_jumpRange_iff]; have := W.hc; have := W.hd; omega
    have hsingle := Finset.single_le_sum (f := fun j => (W.weight j : ℝ) * a ^ j)
      (fun j _ => mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j))
        (zpow_nonneg (le_of_lt ha_pos) j)) hmem
    have hpow : a⁻¹ ≤ a ^ (-(W.c : ℤ)) := by
      rw [← zpow_neg_one a]
      exact zpow_le_zpow_right_of_le_one₀ ha_pos ha_le1 (by have := W.hc; omega)
    have hbound : x⁻¹ + 1 ≤ c_wt * a⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ ha_pos]
      have hpos : 0 < x⁻¹ + 1 := by linarith [inv_pos.mpr hx0]
      have hmul := mul_le_mul_of_nonneg_left ha_div (le_of_lt hpos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hpos)] at hmul
    exact le_trans hbound (le_trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hc_wt_pos)) hsingle)
  have hcont : ContinuousOn W.evalPReal (Set.Icc a W.structuralConst) := fun u hu =>
    (W.hasDerivAt_evalPReal (ne_of_gt (lt_of_lt_of_le ha_pos hu.1))).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc' (le_of_lt ha_lt_τ) hcont ⟨le_of_lt hPτ_lt, by linarith⟩ with
    ⟨u, hu_mem, hu_eq⟩
  have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu_mem.1
  have hu_lt_τ : u < W.structuralConst :=
    lt_of_le_of_ne hu_mem.2 fun hEq => by rw [hEq] at hu_eq; linarith
  refine ⟨u, ⟨hu_pos, hu_lt_τ, by rw [hu_eq, mul_inv_cancel₀ (ne_of_gt hx0), sub_self]⟩, ?_⟩
  rintro u' ⟨hu'_pos, hu'_lt, hu'_eq⟩
  have hPu' : W.evalPReal u' = x⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
  rcases lt_trichotomy u' u with hlt | rfl | hgt
  · exact absurd (hPu'.trans hu_eq.symm) (ne_of_gt
      (W.strictAntiOn_evalPReal ⟨hu'_pos, le_of_lt hu'_lt⟩ ⟨hu_pos, le_of_lt hu_lt_τ⟩ hlt))
  · rfl
  · exact absurd (hu_eq.trans hPu'.symm) (ne_of_gt
      (W.strictAntiOn_evalPReal ⟨hu_pos, le_of_lt hu_lt_τ⟩ ⟨hu'_pos, le_of_lt hu'_lt⟩ hgt))

/-- For every `x ∈ (0, ρ)`, there is a unique dominant large real root `v₁ ∈ (τ, ∞)` of
`1 - x P(v) = 0`. -/
theorem DirectedWalk.existsUnique_domLargeRoot (W : DirectedWalk) {x : ℝ} (hx0 : 0 < x)
    (hx : x < W.domSingularity) :
    ∃! v : ℝ, W.structuralConst < v ∧ 1 - x * W.evalPReal v = 0 := by
  have hτ : 0 < W.structuralConst := W.structuralConst_pos
  have hPτ_lt : W.evalPReal W.structuralConst < x⁻¹ := by
    rw [W.domSingularity_def] at hx; exact (lt_inv_comm₀ hx0 (W.evalPReal_pos hτ)).mp hx
  set d_wt : ℝ := (W.weight (W.d : ℤ) : ℝ)
  have hd_wt_pos : 0 < d_wt := Rat.cast_pos.mpr W.weight_d_pos
  set b : ℝ := max (W.structuralConst + 1) (max 1 ((x⁻¹ + 1) / d_wt))
  have hb_gt_τ : W.structuralConst < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb_div : (x⁻¹ + 1) / d_wt ≤ b := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb_pos : 0 < b := lt_trans hτ hb_gt_τ
  have hPb_ge : x⁻¹ + 1 ≤ W.evalPReal b := by
    rw [W.evalPReal_def]
    have hmem : (W.d : ℤ) ∈ W.jumpRange := by
      rw [W.mem_jumpRange_iff]; have := W.hc; have := W.hd; omega
    have hsingle := Finset.single_le_sum (f := fun j => (W.weight j : ℝ) * b ^ j)
      (fun j _ => mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j))
        (zpow_nonneg (le_of_lt hb_pos) j)) hmem
    have hpow : b ≤ b ^ (W.d : ℤ) := by
      calc b = b ^ (1 : ℤ) := (zpow_one b).symm
        _ ≤ b ^ (W.d : ℤ) :=
          zpow_le_zpow_right₀ hb1 (show (1 : ℤ) ≤ (W.d : ℤ) by have := W.hd; omega)
    have hbound : x⁻¹ + 1 ≤ d_wt * b := by
      have := mul_le_mul_of_nonneg_left hb_div (le_of_lt hd_wt_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hd_wt_pos)] at this
    exact le_trans hbound (le_trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hd_wt_pos)) hsingle)
  have hcont : ContinuousOn W.evalPReal (Set.Icc W.structuralConst b) := fun v hv =>
    (W.hasDerivAt_evalPReal (ne_of_gt (lt_of_lt_of_le hτ hv.1))).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc (le_of_lt hb_gt_τ) hcont ⟨le_of_lt hPτ_lt, by linarith⟩ with
    ⟨v, hv_mem, hv_eq⟩
  have hv_gt_τ : W.structuralConst < v :=
    lt_of_le_of_ne hv_mem.1 fun hEq => by rw [← hEq] at hv_eq; linarith
  refine ⟨v, ⟨hv_gt_τ, by rw [hv_eq, mul_inv_cancel₀ (ne_of_gt hx0), sub_self]⟩, ?_⟩
  rintro v' ⟨hv'_gt, hv'_eq⟩
  have hPv' : W.evalPReal v' = x⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
  rcases lt_trichotomy v' v with hlt | rfl | hgt
  · exact absurd (hPv'.trans hv_eq.symm)
      (ne_of_lt (W.strictMonoOn_evalPReal (le_of_lt hv'_gt) (le_of_lt hv_gt_τ) hlt))
  · rfl
  · exact absurd (hv_eq.trans hPv'.symm)
      (ne_of_lt (W.strictMonoOn_evalPReal (le_of_lt hv_gt_τ) (le_of_lt hv'_gt) hgt))

private lemma eq_ofReal_norm_of_arg_eq {w : ℂ} {k : ℤ} (hk : Complex.arg w = 2 * Real.pi * k) :
    w = (‖w‖ : ℂ) := by
  have hexp : Complex.exp (Complex.arg w * Complex.I) = 1 := by
    rw [hk]
    have : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this]; exact Complex.exp_int_mul_two_pi_mul_I k
  calc w = (‖w‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
    _ = (‖w‖ : ℂ) := by rw [hexp, mul_one]

/-- **Lemma 1** (`lem:domin`, Banderier–Flajolet Lemma 2): for an aperiodic walk and real
`x ∈ (0, ρ)`, the unique real roots `u₁ ∈ (0, τ)` and `v₁ ∈ (τ, ∞)` strictly dominate all other
small and large roots respectively (`‖u‖ < u₁ < v₁ < ‖v‖`). -/
theorem lemma_domin_aperiodic (W : DirectedWalk) (haper : W.IsAperiodic)
    {x : ℝ} (hx0 : 0 < x) (hx : x < W.domSingularity)
    {u₁ v₁ : ℝ}
    (hu₁ : 0 < u₁ ∧ u₁ < W.structuralConst ∧ 1 - x * W.evalPReal u₁ = 0)
    (hv₁ : W.structuralConst < v₁ ∧ 1 - x * W.evalPReal v₁ = 0)
    {w : ℂ} (hw : w ≠ 0) (hroot : 1 - (x : ℂ) * W.evalP w = 0) :
    (‖w‖ ≤ W.structuralConst → w ≠ (u₁ : ℂ) → ‖w‖ < u₁) ∧
    (W.structuralConst ≤ ‖w‖ → w ≠ (v₁ : ℂ) → v₁ < ‖w‖) := by
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hPw_norm : ‖W.evalP w‖ = x⁻¹ := by
    have h1 := congrArg norm (show (x : ℂ) * W.evalP w = 1 by linear_combination -hroot)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx0), norm_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hPu₁ : W.evalPReal u₁ = x⁻¹ := eq_inv_of_mul_eq_one_right (by linarith [hu₁.2.2])
  have hPv₁ : W.evalPReal v₁ = x⁻¹ := eq_inv_of_mul_eq_one_right (by linarith [hv₁.2])
  have hw_polar : w = (‖w‖ : ℂ) * Complex.exp (Complex.I * Complex.arg w) := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [mul_comm (Complex.arg w : ℂ) Complex.I] at h; exact h.symm
  have hnot_tau : ∀ k : ℤ, Complex.arg w = 2 * Real.pi * k → ‖w‖ ≠ W.structuralConst := by
    intro k hk hnorm_eq
    have hw_real : w = (W.structuralConst : ℂ) := by rw [eq_ofReal_norm_of_arg_eq hk, hnorm_eq]
    rw [hw_real, W.evalP_ofReal] at hroot
    have hreal : 1 - x * W.evalPReal W.structuralConst = 0 := by exact_mod_cast hroot
    have hPτ : x = W.domSingularity := by
      rw [W.domSingularity_def]; exact eq_inv_of_mul_eq_one_left (by linarith)
    linarith
  constructor
  · intro hle hne
    by_cases harg : ∃ k : ℤ, Complex.arg w = 2 * Real.pi * k
    · rcases harg with ⟨k, hk⟩
      have hw_real : w = (‖w‖ : ℂ) := eq_ofReal_norm_of_arg_eq hk
      have hroot_r : 1 - x * W.evalPReal ‖w‖ = 0 := by
        rw [hw_real, W.evalP_ofReal] at hroot; exact_mod_cast hroot
      rcases W.existsUnique_domSmallRoot hx0 hx with ⟨r₀, _, hr₀⟩
      have heq_u₁ : ‖w‖ = u₁ :=
        (hr₀ ‖w‖ ⟨hw_norm_pos, lt_of_le_of_ne hle (hnot_tau k hk), hroot_r⟩).trans
          (hr₀ u₁ hu₁).symm
      exact absurd (by rw [hw_real, heq_u₁]) hne
    · push Not at harg
      have hstrict : W.evalPReal u₁ < W.evalPReal ‖w‖ := by
        rw [hPu₁, ← hPw_norm]
        conv_lhs => rw [hw_polar]
        exact W.norm_evalP_lt_of_aperiodic haper hw_norm_pos harg
      by_contra hge; push Not at hge
      linarith [W.strictAntiOn_evalPReal.antitoneOn
        ⟨hu₁.1, le_of_lt hu₁.2.1⟩ ⟨hw_norm_pos, hle⟩ hge]
  · intro hge hne
    by_cases harg : ∃ k : ℤ, Complex.arg w = 2 * Real.pi * k
    · rcases harg with ⟨k, hk⟩
      have hw_real : w = (‖w‖ : ℂ) := eq_ofReal_norm_of_arg_eq hk
      have hroot_r : 1 - x * W.evalPReal ‖w‖ = 0 := by
        rw [hw_real, W.evalP_ofReal] at hroot; exact_mod_cast hroot
      rcases W.existsUnique_domLargeRoot hx0 hx with ⟨r₀, _, hr₀⟩
      have heq_v₁ : ‖w‖ = v₁ :=
        (hr₀ ‖w‖ ⟨lt_of_le_of_ne hge (Ne.symm (hnot_tau k hk)), hroot_r⟩).trans
          (hr₀ v₁ hv₁).symm
      exact absurd (by rw [hw_real, heq_v₁]) hne
    · push Not at harg
      have hstrict : W.evalPReal v₁ < W.evalPReal ‖w‖ := by
        rw [hPv₁, ← hPw_norm]
        conv_lhs => rw [hw_polar]
        exact W.norm_evalP_lt_of_aperiodic haper hw_norm_pos harg
      by_contra hle; push Not at hle
      linarith [W.strictMonoOn_evalPReal.monotoneOn hge (le_of_lt hv₁.1) hle]

/-- Unique dominant small real root `u₁(x) ∈ (0, τ)` of `1 - x P(u) = 0` on `(0, ρ)`. -/
noncomputable def DirectedWalk.domSmallRoot (W : DirectedWalk) (x : ℝ) : ℝ :=
  @dite _ (x ∈ Set.Ioo 0 W.domSingularity) (Classical.propDecidable _)
    (fun hx => Classical.choose (W.existsUnique_domSmallRoot hx.1 hx.2)) (fun _ => 0)

/-- Unique dominant large real root `v₁(x) ∈ (τ, ∞)` of `1 - x P(v) = 0` on `(0, ρ)`. -/
noncomputable def DirectedWalk.domLargeRoot (W : DirectedWalk) (x : ℝ) : ℝ :=
  @dite _ (x ∈ Set.Ioo 0 W.domSingularity) (Classical.propDecidable _)
    (fun hx => Classical.choose (W.existsUnique_domLargeRoot hx.1 hx.2)) (fun _ => 0)

theorem DirectedWalk.domSmallRoot_pos (W : DirectedWalk) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 W.domSingularity) : 0 < W.domSmallRoot x := by
  simpa only [domSmallRoot, hx, ↓reduceDIte] using
    (Classical.choose_spec (W.existsUnique_domSmallRoot hx.1 hx.2)).1.1

theorem DirectedWalk.domSmallRoot_lt_structuralConst (W : DirectedWalk) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 W.domSingularity) : W.domSmallRoot x < W.structuralConst := by
  simpa only [domSmallRoot, hx, ↓reduceDIte] using
    (Classical.choose_spec (W.existsUnique_domSmallRoot hx.1 hx.2)).1.2.1

theorem DirectedWalk.domSmallRoot_root (W : DirectedWalk) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 W.domSingularity) : 1 - x * W.evalPReal (W.domSmallRoot x) = 0 := by
  simpa only [domSmallRoot, hx, ↓reduceDIte] using
    (Classical.choose_spec (W.existsUnique_domSmallRoot hx.1 hx.2)).1.2.2

theorem DirectedWalk.domSmallRoot_eq_of (W : DirectedWalk) {x u : ℝ}
    (hx : x ∈ Set.Ioo 0 W.domSingularity) (hu0 : 0 < u) (hu_lt : u < W.structuralConst)
    (hu_root : 1 - x * W.evalPReal u = 0) : W.domSmallRoot x = u := by
  simpa only [domSmallRoot, hx, ↓reduceDIte] using
    ((Classical.choose_spec (W.existsUnique_domSmallRoot hx.1 hx.2)).2 u ⟨hu0, hu_lt, hu_root⟩).symm

theorem DirectedWalk.structuralConst_lt_domLargeRoot (W : DirectedWalk) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 W.domSingularity) : W.structuralConst < W.domLargeRoot x := by
  simpa only [domLargeRoot, hx, ↓reduceDIte] using
    (Classical.choose_spec (W.existsUnique_domLargeRoot hx.1 hx.2)).1.1

theorem DirectedWalk.domLargeRoot_root (W : DirectedWalk) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 W.domSingularity) : 1 - x * W.evalPReal (W.domLargeRoot x) = 0 := by
  simpa only [domLargeRoot, hx, ↓reduceDIte] using
    (Classical.choose_spec (W.existsUnique_domLargeRoot hx.1 hx.2)).1.2

theorem DirectedWalk.domLargeRoot_eq_of (W : DirectedWalk) {x v : ℝ}
    (hx : x ∈ Set.Ioo 0 W.domSingularity) (hv_gt : W.structuralConst < v)
    (hv_root : 1 - x * W.evalPReal v = 0) : W.domLargeRoot x = v := by
  simpa only [domLargeRoot, hx, ↓reduceDIte] using
    ((Classical.choose_spec (W.existsUnique_domLargeRoot hx.1 hx.2)).2 v ⟨hv_gt, hv_root⟩).symm

/-- Any small-root branch `u₁ : ℝ → ℝ` solving `1 - x P(u₁(x)) = 0` with `0 < u₁(x) < τ`
on `(0, ρ)` is real-analytic on `(0, ρ)`. -/
theorem DirectedWalk.analyticOnNhd_of_domSmallRoot (W : DirectedWalk) {u₁ : ℝ → ℝ}
    (hu₁ : ∀ x ∈ Set.Ioo 0 W.domSingularity,
      0 < u₁ x ∧ u₁ x < W.structuralConst ∧ 1 - x * W.evalPReal (u₁ x) = 0) :
    AnalyticOnNhd ℝ u₁ (Set.Ioo 0 W.domSingularity) := by
  intro x₀ hx₀
  obtain ⟨ha_pos, ha_lt, ha_root⟩ := hu₁ x₀ hx₀
  set a : ℝ := u₁ x₀
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  set F : ℝ → ℝ := fun u => (W.evalPReal u)⁻¹
  have hPa_ne : W.evalPReal a ≠ 0 := ne_of_gt (W.evalPReal_pos ha_pos)
  have hP_ana : AnalyticAt ℝ W.evalPReal a := by
    rw [funext W.evalPReal_def]
    exact Finset.analyticAt_fun_sum W.jumpRange fun j _ =>
      analyticAt_const.mul (analyticAt_id.zpow ha_ne)
  have hF_ana : AnalyticAt ℝ F a := hP_ana.inv hPa_ne
  have hF_deriv : HasDerivAt F (-(W.derivPReal a) / (W.evalPReal a) ^ 2) a :=
    (W.hasDerivAt_evalPReal ha_ne).inv hPa_ne
  have hderivP_neg : W.derivPReal a < 0 := by
    rw [← W.derivPReal_structuralConst]
    exact W.strictMonoOn_derivPReal ha_pos W.structuralConst_pos ha_lt
  have hF'_ne : deriv F a ≠ 0 := by
    rw [hF_deriv.deriv]
    exact div_ne_zero (neg_ne_zero.mpr (ne_of_lt hderivP_neg)) (pow_ne_zero 2 hPa_ne)
  have hFa : F a = x₀ := (eq_inv_of_mul_eq_one_left (by linarith)).symm
  set g : ℝ → ℝ := hF_ana.hasStrictDerivAt.localInverse F (deriv F a) a hF'_ne
  have hg_ana : AnalyticAt ℝ g x₀ := by rw [← hFa]; exact hF_ana.analyticAt_localInverse hF'_ne
  have hg_at : g x₀ = a := by rw [← hFa]; exact HasStrictFDerivAt.localInverse_apply_image _
  have hg_tend : Filter.Tendsto g (nhds x₀) (nhds a) := by
    simpa only [hg_at] using hg_ana.continuousAt.tendsto
  have hright : ∀ᶠ x in nhds x₀, F (g x) = x := by
    simpa only [hFa] using hF_ana.hasStrictDerivAt.eventually_right_inverse hF'_ne
  refine hg_ana.congr ?_
  filter_upwards [hg_tend.eventually (isOpen_Ioo.mem_nhds ⟨ha_pos, ha_lt⟩),
    isOpen_Ioo.mem_nhds hx₀, hright] with x hgx hx hFx
  have hPx_ne : W.evalPReal (g x) ≠ 0 := ne_of_gt (W.evalPReal_pos hgx.1)
  have hgx_root : 1 - x * W.evalPReal (g x) = 0 := by
    have h1 : F (g x) * W.evalPReal (g x) = 1 := inv_mul_cancel₀ hPx_ne
    rw [hFx] at h1; linarith
  rcases W.existsUnique_domSmallRoot hx.1 hx.2 with ⟨u₀, _, hu₀⟩
  exact (hu₀ (g x) ⟨hgx.1, hgx.2, hgx_root⟩).trans (hu₀ (u₁ x) (hu₁ x hx)).symm

/-- The principal small root `u₁` is real-analytic (`AnalyticOnNhd`) on `(0, ρ)`. -/
theorem DirectedWalk.analyticOnNhd_domSmallRoot (W : DirectedWalk) :
    AnalyticOnNhd ℝ W.domSmallRoot (Set.Ioo 0 W.domSingularity) :=
  W.analyticOnNhd_of_domSmallRoot fun _ hx =>
    ⟨W.domSmallRoot_pos hx, W.domSmallRoot_lt_structuralConst hx, W.domSmallRoot_root hx⟩

/-- The principal small root `u₁` is real-analytic (`AnalyticOn`) on `(0, ρ)`. -/
theorem DirectedWalk.analyticOn_domSmallRoot (W : DirectedWalk) :
    AnalyticOn ℝ W.domSmallRoot (Set.Ioo 0 W.domSingularity) :=
  W.analyticOnNhd_domSmallRoot.analyticOn

/-- **Lemma 1** (`lem:domin`, Banderier–Flajolet Lemma 2): for an aperiodic walk, the principal
small branch `u₁` is real-analytic on `(0, ρ)` and, together with `v₁`, strictly dominates all
other small and large kernel roots on `(0, ρ)`. -/
theorem lemma_domin (W : DirectedWalk) (haper : W.IsAperiodic) :
    AnalyticOn ℝ W.domSmallRoot (Set.Ioo 0 W.domSingularity) ∧
    ∀ x ∈ Set.Ioo 0 W.domSingularity, ∀ {w : ℂ}, w ≠ 0 → 1 - (x : ℂ) * W.evalP w = 0 →
      (‖w‖ ≤ W.structuralConst → w ≠ (W.domSmallRoot x : ℂ) → ‖w‖ < W.domSmallRoot x) ∧
      (W.structuralConst ≤ ‖w‖ → w ≠ (W.domLargeRoot x : ℂ) → W.domLargeRoot x < ‖w‖) :=
  ⟨W.analyticOn_domSmallRoot, fun _ hx {_} hw hroot =>
    lemma_domin_aperiodic W haper hx.1 hx.2
      ⟨W.domSmallRoot_pos hx, W.domSmallRoot_lt_structuralConst hx, W.domSmallRoot_root hx⟩
      ⟨W.structuralConst_lt_domLargeRoot hx, W.domLargeRoot_root hx⟩ hw hroot⟩

/-! ### Section 5: Refutation of Property 1 (`prop:domin`) -/

/-- **Refutation of Property 1 (`prop:domin`, `rhbridge.tex:877–886`)**:
For the aperiodic, reduced walk `branchPointWalk` (`P(u) = u^3 + 6 u^2 + u + 1 + u^{-1}`),
which satisfies Assumption 1 (`branchPointWalk_standing_hypotheses`), there exists a real
critical point `v ∈ (-4, -3)` with `P'(v) = 0`, `P''(v) ≠ 0`, and `ζ = 1 / P(v) ∈ (0, ρ)` such
that `K(ζ, u)` has a multiple root at `u = v` strictly inside the punctured disk `0 < ‖z‖ < ρ`. -/
theorem property_domin_false :
    ∃ (v : ℝ) (ζ : ℂ),
      v ∈ Set.Ioo (-4 : ℝ) (-3) ∧
      branchPointWalk.derivP (v : ℂ) = 0 ∧
      branchPointWalk.deriv2P (v : ℂ) ≠ 0 ∧
      ζ = (branchPointWalk.evalP (v : ℂ))⁻¹ ∧
      0 < ‖ζ‖ ∧
      ‖ζ‖ < branchPointWalk.domSingularity ∧
      (branchPointWalk.kernelPoly ζ).eval (v : ℂ) = 0 ∧
      (Polynomial.derivative (branchPointWalk.kernelPoly ζ)).eval (v : ℂ) = 0 := by
  have hm4 : 0 < branchPointWalk.derivPReal (-4) := by rw [branchPointWalk_derivPReal]; norm_num
  have hm3 : branchPointWalk.derivPReal (-3) < 0 := by rw [branchPointWalk_derivPReal]; norm_num
  have hcont : ContinuousOn branchPointWalk.derivPReal (Set.Icc (-4 : ℝ) (-3)) := fun u hu =>
    (branchPointWalk.hasDerivAt_derivPReal (by linarith [hu.2])).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc' (by norm_num : (-4 : ℝ) ≤ -3) hcont
      ⟨le_of_lt hm3, le_of_lt hm4⟩ with ⟨v, hv_Icc, hv_zero⟩
  have hv_Ioo : v ∈ Set.Ioo (-4 : ℝ) (-3) :=
    ⟨lt_of_le_of_ne hv_Icc.1 fun hEq => by rw [← hEq] at hv_zero; linarith,
     lt_of_le_of_ne hv_Icc.2 fun hEq => by rw [hEq] at hv_zero; linarith⟩
  have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hv_Ioo.2])
  have hderivP : branchPointWalk.derivP (v : ℂ) = 0 := by
    rw [branchPointWalk.derivP_ofReal, hv_zero, Complex.ofReal_zero]
  have hderiv2P : branchPointWalk.deriv2P (v : ℂ) ≠ 0 :=
    (branchPointWalk.noRepeatedCriticalPoints_iff.mp
      (branchPointWalk.satisfiesAssumption1_iff.mp branchPointWalk_standing_hypotheses.1).1)
      (v : ℂ) hv_ne hderivP
  have hPv_gt10 : (10 : ℝ) < branchPointWalk.evalPReal v := by
    rw [branchPointWalk_evalPReal]
    have hvinv : -1 < v⁻¹ := by
      rw [← one_div]
      exact (lt_div_iff_of_neg (by linarith [hv_Ioo.2])).mpr (by linarith [hv_Ioo.2])
    have hv2 : (9 : ℝ) < v ^ 2 := by nlinarith [hv_Ioo.2]
    have hcub : (18 : ℝ) < 6 * v ^ 2 + v ^ 3 := by nlinarith [hv_Ioo.1, hv_Ioo.2]
    linarith [hv_Ioo.1]
  have hPτ_le10 : branchPointWalk.evalPReal branchPointWalk.structuralConst ≤ 10 := by
    rw [← show branchPointWalk.evalPReal 1 = 10 by rw [branchPointWalk_evalPReal]; norm_num]
    exact branchPointWalk.evalPReal_structuralConst_le zero_lt_one
  have hPv_pos : 0 < branchPointWalk.evalPReal v := by linarith
  set ζ : ℂ := (branchPointWalk.evalP (v : ℂ))⁻¹
  have hζ_norm : ‖ζ‖ = (branchPointWalk.evalPReal v)⁻¹ := by
    simp only [ζ, branchPointWalk.evalP_ofReal, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hPv_pos.le]
  have hPv_ne : branchPointWalk.evalP (v : ℂ) ≠ 0 := by
    rw [branchPointWalk.evalP_ofReal]; exact Complex.ofReal_ne_zero.mpr hPv_pos.ne'
  have h1zP : 1 - ζ * branchPointWalk.evalP (v : ℂ) = 0 := by
    simp only [ζ, inv_mul_cancel₀ hPv_ne, sub_self]
  refine ⟨v, ζ, hv_Ioo, hderivP, hderiv2P, rfl, by rw [hζ_norm]; exact inv_pos.mpr hPv_pos,
    ?_, ?_, ?_⟩
  · rw [hζ_norm, branchPointWalk.domSingularity_def]
    exact inv_strictAnti₀ (branchPointWalk.evalPReal_pos branchPointWalk.structuralConst_pos)
      (lt_of_le_of_lt hPτ_le10 hPv_gt10)
  · rw [branchPointWalk.kernelPoly_eval_eq ζ hv_ne, h1zP, mul_zero]
  · rw [hasDerivAt_kernelPoly_eval branchPointWalk ζ hv_ne, h1zP, hderivP,
      mul_zero, mul_zero, sub_zero]

/-! ### Section 6: Definition 3 Examples (`rhbridge.tex:1119–1125`) -/

/-- First example of Definition 3 (`rhbridge.tex:1121`): `P(u) = u^3 + u + u^{-2} + u^{-5}`. -/
def secOrderEx1Walk : DirectedWalk :=
  { c := 5, d := 3, hc := by omega, hd := by omega
    weight j := if j = -5 ∨ j = -2 ∨ j = 1 ∨ j = 3 then 1 else 0
    weight_nonneg _ := by split_ifs <;> norm_num
    weight_eq_zero_of_lt j hj := by simp [show ¬ (j = -5 ∨ j = -2 ∨ j = 1 ∨ j = 3) by omega]
    weight_eq_zero_of_gt j hj := by simp [show ¬ (j = -5 ∨ j = -2 ∨ j = 1 ∨ j = 3) by omega]
    weight_neg_c_pos := by norm_num, weight_d_pos := by norm_num }

/-- Second example of Definition 3 (`rhbridge.tex:1122`): `P(u) = u^3 + u^{-1} + u^{-2}`. -/
def secOrderEx2Walk : DirectedWalk :=
  { c := 2, d := 3, hc := by omega, hd := by omega
    weight j := if j = -2 ∨ j = -1 ∨ j = 3 then 1 else 0
    weight_nonneg _ := by split_ifs <;> norm_num
    weight_eq_zero_of_lt j hj := by simp [show ¬ (j = -2 ∨ j = -1 ∨ j = 3) by omega]
    weight_eq_zero_of_gt j hj := by simp [show ¬ (j = -2 ∨ j = -1 ∨ j = 3) by omega]
    weight_neg_c_pos := by norm_num, weight_d_pos := by norm_num }

/-- Third example family of Definition 3 (`rhbridge.tex:1123`): `P(u) = u^d + u^{-c}`. -/
def twoJumpWalk (c d : ℕ) (hc : 0 < c) (hd : 0 < d) : DirectedWalk :=
  { c := c, d := d, hc := hc, hd := hd
    weight j := if j = -(c : ℤ) ∨ j = (d : ℤ) then 1 else 0
    weight_nonneg _ := by split_ifs <;> norm_num
    weight_eq_zero_of_lt j hj := by simp [show ¬ (j = -(c : ℤ) ∨ j = (d : ℤ)) by omega]
    weight_eq_zero_of_gt j hj := by simp [show ¬ (j = -(c : ℤ) ∨ j = (d : ℤ)) by omega]
    weight_neg_c_pos := by norm_num, weight_d_pos := by norm_num }

lemma secOrderEx1Walk_jumpSet : secOrderEx1Walk.jumpSet = {-5, -2, 1, 3} := by
  ext j; simp only [DirectedWalk.mem_jumpSet_iff, secOrderEx1Walk, Finset.mem_insert,
    Finset.mem_singleton]; split_ifs with h <;> simp_all

lemma secOrderEx2Walk_jumpSet : secOrderEx2Walk.jumpSet = {-2, -1, 3} := by
  ext j; simp only [DirectedWalk.mem_jumpSet_iff, secOrderEx2Walk, Finset.mem_insert,
    Finset.mem_singleton]; split_ifs with h <;> simp_all

lemma twoJumpWalk_jumpSet (c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
    (twoJumpWalk c d hc hd).jumpSet = {-(c : ℤ), (d : ℤ)} := by
  ext j; simp only [DirectedWalk.mem_jumpSet_iff, twoJumpWalk, Finset.mem_insert,
    Finset.mem_singleton]; split_ifs with h <;> simp_all

/-- Verification of Example 1 of Definition 3 (`rhbridge.tex:1121`):
`r = r̃ = 1`, `s = -s̃ = 2` for `P(u) = u^3 + u + u^{-2} + u^{-5}`. -/
theorem secOrderEx1Walk_values :
    secOrderEx1Walk.secOrderRTilde = 1 ∧ secOrderEx1Walk.secOrderR = 1 ∧
      secOrderEx1Walk.secOrderSTilde = -2 ∧ secOrderEx1Walk.secOrderS = 2 := by
  have hr : secOrderEx1Walk.secOrderRTilde = 1 := by
    rw [DirectedWalk.secOrderRTilde_def]
    simp only [secOrderEx1Walk_jumpSet, show secOrderEx1Walk.d = 3 from rfl]; decide
  have hs : secOrderEx1Walk.secOrderSTilde = -2 := by
    rw [DirectedWalk.secOrderSTilde_def]
    simp only [secOrderEx1Walk_jumpSet, show secOrderEx1Walk.c = 5 from rfl]; decide
  refine ⟨hr, by rw [DirectedWalk.secOrderR_def, hr]; decide, hs,
    by rw [DirectedWalk.secOrderS_def, hs]; decide⟩

/-- Verification of Example 2 of Definition 3 (`rhbridge.tex:1122`):
`r̃ = -1`, `r = 0`, `s = -s̃ = 1` for `P(u) = u^3 + u^{-1} + u^{-2}`. -/
theorem secOrderEx2Walk_values :
    secOrderEx2Walk.secOrderRTilde = -1 ∧ secOrderEx2Walk.secOrderR = 0 ∧
      secOrderEx2Walk.secOrderSTilde = -1 ∧ secOrderEx2Walk.secOrderS = 1 := by
  have hr : secOrderEx2Walk.secOrderRTilde = -1 := by
    rw [DirectedWalk.secOrderRTilde_def]
    simp only [secOrderEx2Walk_jumpSet, show secOrderEx2Walk.d = 3 from rfl]; decide
  have hs : secOrderEx2Walk.secOrderSTilde = -1 := by
    rw [DirectedWalk.secOrderSTilde_def]
    simp only [secOrderEx2Walk_jumpSet, show secOrderEx2Walk.c = 2 from rfl]; decide
  refine ⟨hr, by rw [DirectedWalk.secOrderR_def, hr]; decide, hs,
    by rw [DirectedWalk.secOrderS_def, hs]; decide⟩

/-- Verification of Example 3 of Definition 3 (`rhbridge.tex:1123`):
`r̃ = -c`, `r = 0`, `s̃ = d`, `s = 0` for `P(u) = u^d + u^{-c}`. -/
theorem twoJumpWalk_secOrder_values (c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
    (twoJumpWalk c d hc hd).secOrderRTilde = -(c : ℤ) ∧
      (twoJumpWalk c d hc hd).secOrderR = 0 ∧
      (twoJumpWalk c d hc hd).secOrderSTilde = (d : ℤ) ∧
      (twoJumpWalk c d hc hd).secOrderS = 0 := by
  have hr : (twoJumpWalk c d hc hd).secOrderRTilde = -(c : ℤ) := by
    rw [DirectedWalk.secOrderRTilde_def]
    have hset : (twoJumpWalk c d hc hd).jumpSet.erase ((twoJumpWalk c d hc hd).d : ℤ) =
        {-(c : ℤ)} := by
      rw [twoJumpWalk_jumpSet]; ext x; simp [twoJumpWalk]; omega
    simp only [hset, Finset.max'_singleton]
  have hs : (twoJumpWalk c d hc hd).secOrderSTilde = (d : ℤ) := by
    rw [DirectedWalk.secOrderSTilde_def]
    have hset : (twoJumpWalk c d hc hd).jumpSet.erase (-((twoJumpWalk c d hc hd).c : ℤ)) =
        {(d : ℤ)} := by
      rw [twoJumpWalk_jumpSet]; ext x; simp [twoJumpWalk]; omega
    simp only [hset, Finset.min'_singleton]
  refine ⟨hr, by rw [DirectedWalk.secOrderR_def, hr]; exact max_eq_right (by omega),
    hs, by rw [DirectedWalk.secOrderS_def, hs]; exact max_eq_right (by omega)⟩

end

end Papers.arxiv_2506_02982
