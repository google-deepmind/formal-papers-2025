module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Abadi, "Large Deviation inequalities for sums of positive correlated variables with
clustering", arXiv:2512.10085, https://arxiv.org/abs/2512.10085. Original paper copyright (c) 2025
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Separable
import PaperLib.Analysis.Real.CardanoCubic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Polynomial Root Geometry and Cubic Optimization

Formalization of Appendix Sections 5.1 and 5.2 of Miguel Abadi, *Large Deviation inequalities for
sums of positive correlated variables with clustering* (`arXiv:2512.10085v1`): roots of
`a_p(z) = z ^ q - z ^ (q - 1) - d` (`d > 0`), Cardano's cubic reduction, and minimization of
`e(x) = a * x ^ 3 + b * x ^ 2 - δ * x`.

## Main declarations

- `Papers.arxiv_2512_10085.clusterCharPoly`, `Papers.arxiv_2512_10085.clusterCharPolyReal`:
  complex and real characteristic polynomials `X ^ q - X ^ (q - 1) - C d`.
- `Papers.arxiv_2512_10085.clusterLeadingRoot`, `Papers.arxiv_2512_10085.clusterRoots`: unique
  positive real root `z₀` and injective enumeration `Fin q → ℂ` of all `q` simple complex roots.
- `Papers.arxiv_2512_10085.sharpRadiusFn`, `Papers.arxiv_2512_10085.sharpRadiusBound`: strictly
  increasing radius function `f(r)` and its positive inverse `f⁻¹(d)` bounding secondary root
  moduli.
- `Papers.arxiv_2512_10085.signedCbrt`: signed real cube root on `ℝ`.
- `Papers.arxiv_2512_10085.homogeneousCubic`, `Papers.arxiv_2512_10085.homogeneousCubicMin`:
  homogeneous cubic `a * x ^ 3 + b * x ^ 2 - δ * x` and its positive minimizer `x_min`.

## Source correspondence

- Lemma 3 (`2021-06-25.tex`, lines 1174–1182):
  `Papers.arxiv_2512_10085.clusterLeadingRoot_bounds`,
  `Papers.arxiv_2512_10085.separable_clusterCharPoly`,
  `Papers.arxiv_2512_10085.norm_le_clusterLeadingRoot_of_isRoot`,
  `Papers.arxiv_2512_10085.clusterCharPoly_eq_prod`.
- Lemma 4 (`2021-06-25.tex`, lines 1190–1236):
  `Papers.arxiv_2512_10085.not_isRoot_of_arg_le_pi_div`,
  `Papers.arxiv_2512_10085.exists_secondary_root_sharproots`.
- Lemma 5 (`2021-06-25.tex`, lines 1255–1264):
  `Papers.arxiv_2512_10085.norm_lt_of_arg_lt_of_isRoot`,
  `Papers.arxiv_2512_10085.exists_min_pos_arg_root_bound`.
- Lemma 6 (`2021-06-25.tex`, lines 1272–1298):
  `Papers.arxiv_2512_10085.lower_counterexample_q_two`,
  `Papers.arxiv_2512_10085.norm_lower_bound_le_two`,
  `Papers.arxiv_2512_10085.norm_lower_bound_ge_two`,
  `Papers.arxiv_2512_10085.norm_lower_bound_min`.
- Lemma 7 (`2021-06-25.tex`, lines 1324–1336):
  `Papers.arxiv_2512_10085.depressed_cubic_shift`,
  `Papers.arxiv_2512_10085.cardano_tartaglia_depressed`,
  `Papers.arxiv_2512_10085.cardano_tartaglia_cubic`,
  `Papers.arxiv_2512_10085.cardano_real_root`.
- Lemma 8 and Remark 3 (`2021-06-25.tex`, lines 425–436, 1353–1433):
  `Papers.arxiv_2512_10085.homogeneousCubic_min_on_nonneg`,
  `Papers.arxiv_2512_10085.homogeneousCubicMin_bounds`,
  `Papers.arxiv_2512_10085.homogeneousCubic_min_val_bounds`,
  `Papers.arxiv_2512_10085.homogeneousCubic_min_exact`.
-/

public section

namespace Papers.arxiv_2512_10085

open Polynomial Filter Topology

/-! ### Characteristic polynomial API -/

/-- Complex characteristic polynomial `z ^ q - z ^ (q - 1) - d` of a cluster recurrence. -/
@[expose, nolint defsWithUnderscore]
noncomputable def clusterCharPoly (q : ℕ) (d : ℝ) : ℂ[X] :=
  X ^ q - X ^ (q - 1) - C (d : ℂ)
/-- Real characteristic polynomial `x ^ q - x ^ (q - 1) - d` of a cluster recurrence. -/
@[expose, nolint defsWithUnderscore]
noncomputable def clusterCharPolyReal (q : ℕ) (d : ℝ) : ℝ[X] :=
  X ^ q - X ^ (q - 1) - C d

theorem clusterCharPoly_def (q : ℕ) (d : ℝ) :
    clusterCharPoly q d = X ^ q - X ^ (q - 1) - C (d : ℂ) := rfl
theorem clusterCharPolyReal_def (q : ℕ) (d : ℝ) :
    clusterCharPolyReal q d = X ^ q - X ^ (q - 1) - C d := rfl
@[simp] theorem map_clusterCharPolyReal (q : ℕ) (d : ℝ) :
    (clusterCharPolyReal q d).map (algebraMap ℝ ℂ) = clusterCharPoly q d := by
  simp [clusterCharPolyReal, clusterCharPoly]
@[simp] theorem eval_clusterCharPoly (q : ℕ) (d : ℝ) (z : ℂ) :
    (clusterCharPoly q d).eval z = z ^ q - z ^ (q - 1) - (d : ℂ) := by simp [clusterCharPoly]
@[simp] theorem eval_clusterCharPolyReal (q : ℕ) (d : ℝ) (x : ℝ) :
    (clusterCharPolyReal q d).eval x = x ^ q - x ^ (q - 1) - d := by simp [clusterCharPolyReal]
@[simp] theorem aeval_clusterCharPolyReal_complex (q : ℕ) (d : ℝ) (z : ℂ) :
    aeval z (clusterCharPolyReal q d) = (clusterCharPoly q d).eval z := by
  rw [← eval_map_algebraMap, map_clusterCharPolyReal]
theorem isRoot_clusterCharPoly_iff {q : ℕ} {d : ℝ} {z : ℂ} :
    (clusterCharPoly q d).IsRoot z ↔ z ^ q - z ^ (q - 1) = (d : ℂ) := by
  rw [IsRoot.def, eval_clusterCharPoly, sub_eq_zero]
theorem isRoot_clusterCharPolyReal_iff {q : ℕ} {d : ℝ} {x : ℝ} :
    (clusterCharPolyReal q d).IsRoot x ↔ x ^ q - x ^ (q - 1) = d := by
  rw [IsRoot.def, eval_clusterCharPolyReal, sub_eq_zero]
theorem isRoot_clusterCharPoly_ofReal_iff {q : ℕ} {d : ℝ} {x : ℝ} :
    (clusterCharPoly q d).IsRoot (x : ℂ) ↔ (clusterCharPolyReal q d).IsRoot x := by
  rw [isRoot_clusterCharPoly_iff, isRoot_clusterCharPolyReal_iff]; norm_cast
theorem eval_clusterCharPoly_factored {q : ℕ} (hq : 1 ≤ q) (d : ℝ) (z : ℂ) :
    (clusterCharPoly q d).eval z = z ^ (q - 1) * (z - 1) - (d : ℂ) := by
  rw [eval_clusterCharPoly, show z ^ q = z ^ (q - 1) * z by
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]]; ring
theorem eval_clusterCharPolyReal_factored {q : ℕ} (hq : 1 ≤ q) (d : ℝ) (x : ℝ) :
    (clusterCharPolyReal q d).eval x = x ^ (q - 1) * (x - 1) - d := by
  rw [eval_clusterCharPolyReal, show x ^ q = x ^ (q - 1) * x by
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]]; ring
@[simp] theorem derivative_clusterCharPoly {q : ℕ} (hq : 1 ≤ q) (d : ℝ) :
    derivative (clusterCharPoly q d) =
      C (q : ℂ) * X ^ (q - 1) - C ((q - 1 : ℕ) : ℂ) * X ^ (q - 2) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp [clusterCharPoly]
  · simp [clusterCharPoly, derivative_X_pow, show q - 1 - 1 = q - 2 by omega]
@[simp] theorem derivative_clusterCharPolyReal {q : ℕ} (hq : 1 ≤ q) (d : ℝ) :
    derivative (clusterCharPolyReal q d) =
      C (q : ℝ) * X ^ (q - 1) - C ((q - 1 : ℕ) : ℝ) * X ^ (q - 2) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp [clusterCharPolyReal]
  · simp [clusterCharPolyReal, derivative_X_pow, show q - 1 - 1 = q - 2 by omega]
private lemma degree_sub_C_lt {R : Type*} [Ring R] [Nontrivial R] {q : ℕ} (hq : 1 ≤ q) (c : R) :
    (X ^ (q - 1) + C c : R[X]).degree < (X ^ q : R[X]).degree := by
  rw [degree_X_pow]; refine (degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨?_, ?_⟩)
  · rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hq zero_lt_one)
  · exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hq)
@[simp] theorem natDegree_clusterCharPolyReal {q : ℕ} (hq : 1 ≤ q) (d : ℝ) :
    (clusterCharPolyReal q d).natDegree = q := by
  rw [show clusterCharPolyReal q d = X ^ q - (X ^ (q - 1) + C d) by
      rw [clusterCharPolyReal, sub_sub], natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow q
  · rcases eq_or_ne (X ^ (q - 1) + C d : ℝ[X]) 0 with h0 | hne
    · rw [h0, natDegree_zero, natDegree_X_pow]; omega
    · exact natDegree_lt_natDegree hne (degree_sub_C_lt hq d)
/-- For `q ≥ 1`, `clusterCharPolyReal q d` is monic. -/
theorem monic_clusterCharPolyReal {q : ℕ} (hq : 1 ≤ q) (d : ℝ) :
    (clusterCharPolyReal q d).Monic :=
  (show clusterCharPolyReal q d = X ^ q - (X ^ (q - 1) + C d) by
    rw [clusterCharPolyReal, sub_sub]) ▸ (monic_X_pow q).sub_of_left (degree_sub_C_lt hq d)
@[simp] theorem natDegree_clusterCharPoly {q : ℕ} (hq : 1 ≤ q) (d : ℝ) :
    (clusterCharPoly q d).natDegree = q := by
  rw [← map_clusterCharPolyReal, (monic_clusterCharPolyReal hq d).natDegree_map]
  exact natDegree_clusterCharPolyReal hq d
/-- For `q ≥ 1`, `clusterCharPoly q d` is monic. -/
theorem monic_clusterCharPoly {q : ℕ} (hq : 1 ≤ q) (d : ℝ) : (clusterCharPoly q d).Monic := by
  rw [← map_clusterCharPolyReal]; exact (monic_clusterCharPolyReal hq d).map _
/-- For `q ≥ 1`, `clusterCharPoly q d` is nonzero. -/
theorem clusterCharPoly_ne_zero {q : ℕ} (hq : 1 ≤ q) (d : ℝ) : clusterCharPoly q d ≠ 0 :=
  (monic_clusterCharPoly hq d).ne_zero

/-! ### Lemma 3: unique positive real root, bounds, separability, and root enumeration -/

private lemma strictMonoOn_clusterCharPolyReal {q : ℕ} (hq : 1 ≤ q) (d : ℝ) :
    StrictMonoOn (fun x ↦ (clusterCharPolyReal q d).eval x) (Set.Ici 1) := fun x hx y _ hxy ↦ by
  dsimp only; rw [eval_clusterCharPolyReal_factored hq, eval_clusterCharPolyReal_factored hq]
  linarith [(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [Set.mem_Ici.mp hx])
    hxy.le (q - 1)) (sub_nonneg.mpr hx)).trans_lt (mul_lt_mul_of_pos_left
    (sub_lt_sub_right hxy 1) (pow_pos (by linarith [Set.mem_Ici.mp hx]) (q - 1)))]

private lemma existsUnique_pos_root_clusterCharPolyReal {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    ∃! x : ℝ, 0 < x ∧ (clusterCharPolyReal q d).IsRoot x := by
  have heval1 : (clusterCharPolyReal q d).eval 1 = -d := by
    rw [eval_clusterCharPolyReal_factored hq]; ring
  have heval1d : 0 ≤ (clusterCharPolyReal q d).eval (1 + d) := by
    rw [eval_clusterCharPolyReal_factored hq]
    nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + d) (n := q - 1)]
  obtain ⟨x₀, hx₀_mem, hx₀_root⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ 1 + d)
    (clusterCharPolyReal q d).continuous.continuousOn ⟨by linarith, heval1d⟩
  refine ⟨x₀, ⟨by linarith [hx₀_mem.1], hx₀_root⟩, fun y ⟨hy_pos, hy_root⟩ ↦ ?_⟩
  have hy_ge1 : 1 ≤ y := by
    by_contra hlt; push Not at hlt
    exact (by rw [eval_clusterCharPolyReal_factored hq]; nlinarith [pow_pos hy_pos (q - 1)] :
      (clusterCharPolyReal q d).eval y < 0).ne hy_root
  exact (strictMonoOn_clusterCharPolyReal hq d).injOn hy_ge1 hx₀_mem.1 (hy_root.trans hx₀_root.symm)

/-- Leading positive real root `z₀` of `x ^ q - x ^ (q - 1) - d` (`1 + d` otherwise). -/
@[nolint defsWithUnderscore]
noncomputable def clusterLeadingRoot (q : ℕ) (d : ℝ) : ℝ :=
  if h : 1 ≤ q ∧ 0 < d then (existsUnique_pos_root_clusterCharPolyReal h.1 h.2).choose else 1 + d
/-- Specification of `clusterLeadingRoot`: positive real root of `clusterCharPolyReal q d`. -/
theorem clusterLeadingRoot_spec {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    0 < clusterLeadingRoot q d ∧ (clusterCharPolyReal q d).IsRoot (clusterLeadingRoot q d) := by
  have h : 1 ≤ q ∧ 0 < d := ⟨hq, hd⟩
  simpa [clusterLeadingRoot, h] using
    (existsUnique_pos_root_clusterCharPolyReal hq hd).choose_spec.1
/-- Positivity of `clusterLeadingRoot q d` for `q ≥ 1` and `d > 0`. -/
theorem clusterLeadingRoot_pos {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    0 < clusterLeadingRoot q d := (clusterLeadingRoot_spec hq hd).1
/-- `clusterLeadingRoot q d` is a root of `clusterCharPolyReal q d`. -/
theorem isRoot_clusterCharPolyReal_clusterLeadingRoot {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    (clusterCharPolyReal q d).IsRoot (clusterLeadingRoot q d) := (clusterLeadingRoot_spec hq hd).2
/-- `clusterLeadingRoot q d` is a complex root of `clusterCharPoly q d`. -/
theorem isRoot_clusterCharPoly_clusterLeadingRoot {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    (clusterCharPoly q d).IsRoot (clusterLeadingRoot q d : ℂ) :=
  isRoot_clusterCharPoly_ofReal_iff.mpr (isRoot_clusterCharPolyReal_clusterLeadingRoot hq hd)
/-- Uniqueness of `clusterLeadingRoot` among positive real roots of `clusterCharPolyReal q d`. -/
theorem eq_clusterLeadingRoot_of_pos_of_isRoot {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d)
    {x : ℝ} (hx : 0 < x) (hroot : (clusterCharPolyReal q d).IsRoot x) :
    x = clusterLeadingRoot q d := by
  have h : 1 ≤ q ∧ 0 < d := ⟨hq, hd⟩
  simpa [clusterLeadingRoot, h] using
    (existsUnique_pos_root_clusterCharPolyReal hq hd).choose_spec.2 x ⟨hx, hroot⟩

/-- For `q ≥ 1` and `d > 0`, `1 < clusterLeadingRoot q d`. -/
theorem one_lt_clusterLeadingRoot {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    1 < clusterLeadingRoot q d := by
  obtain ⟨hpos, hroot⟩ := clusterLeadingRoot_spec hq hd; by_contra hle; push Not at hle
  exact (by rw [eval_clusterCharPolyReal_factored hq]
            linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hpos.le (q - 1))
              (by linarith : clusterLeadingRoot q d - 1 ≤ 0)] :
    (clusterCharPolyReal q d).eval (clusterLeadingRoot q d) < 0).ne hroot

@[simp] theorem clusterLeadingRoot_one (d : ℝ) : clusterLeadingRoot 1 d = 1 + d := by
  by_cases hd : 0 < d
  · symm; refine eq_clusterLeadingRoot_of_pos_of_isRoot le_rfl hd (by linarith) ?_
    rw [isRoot_clusterCharPolyReal_iff]; ring
  · simp [clusterLeadingRoot, hd]

/-- **Lemma 3 (`2021-06-25.tex`, lines 1174–1182)**: for `q ≥ 2` and `d > 0`,
`1 + d / (1 + d) ^ (q - 1) < clusterLeadingRoot q d < 1 + d`. -/
theorem clusterLeadingRoot_bounds {q : ℕ} (hq : 2 ≤ q) {d : ℝ} (hd : 0 < d) :
    1 + d / (1 + d) ^ (q - 1) < clusterLeadingRoot q d ∧ clusterLeadingRoot q d < 1 + d := by
  have hq1 : 1 ≤ q := by omega
  have hroot : (clusterCharPolyReal q d).eval (clusterLeadingRoot q d) = 0 :=
    isRoot_clusterCharPolyReal_clusterLeadingRoot hq1 hd
  have hz1 : 1 ≤ clusterLeadingRoot q d := (one_lt_clusterLeadingRoot hq1 hd).le
  have hmono := strictMonoOn_clusterCharPolyReal hq1 d
  refine ⟨?_, ?_⟩
  · set x₁ := 1 + d / (1 + d) ^ (q - 1)
    have hpow_pos : 0 < (1 + d) ^ (q - 1) := pow_pos (by linarith) (q - 1)
    have hpow_gt1 : 1 < (1 + d) ^ (q - 1) := one_lt_pow₀ (by linarith) (by omega)
    have hx₁_pow_lt : x₁ ^ (q - 1) < (1 + d) ^ (q - 1) := pow_lt_pow_left₀
      (by dsimp [x₁]; linarith [div_lt_self hd hpow_gt1])
      (by dsimp [x₁]; linarith [div_pos hd hpow_pos]) (by omega)
    have hev_lt : (clusterCharPolyReal q d).eval x₁ < 0 := by
      rw [eval_clusterCharPolyReal_factored hq1, show x₁ - 1 = d / (1 + d) ^ (q - 1) by
        dsimp [x₁]; ring]
      linarith [mul_lt_mul_of_pos_right hx₁_pow_lt (div_pos hd hpow_pos),
        mul_div_cancel₀ d hpow_pos.ne']
    by_contra hge; push Not at hge
    have hge1 : x₁ ∈ Set.Ici 1 := by change 1 ≤ x₁; dsimp [x₁]; linarith [div_pos hd hpow_pos]
    have hle_ev : (clusterCharPolyReal q d).eval (clusterLeadingRoot q d) ≤
        (clusterCharPolyReal q d).eval x₁ := hmono.monotoneOn hz1 hge1 hge
    linarith
  · have hev_gt : 0 < (clusterCharPolyReal q d).eval (1 + d) := by
      rw [eval_clusterCharPolyReal_factored hq1]
      nlinarith [one_lt_pow₀ (by linarith : (1 : ℝ) < 1 + d) (by omega : q - 1 ≠ 0)]
    by_contra hle; push Not at hle
    have hle_ev : (clusterCharPolyReal q d).eval (1 + d) ≤
        (clusterCharPolyReal q d).eval (clusterLeadingRoot q d) :=
      hmono.monotoneOn (by change (1 : ℝ) ≤ 1 + d; linarith) hz1 hle
    linarith

/-- For `q ≥ 1` and `d > 0`, `clusterLeadingRoot q d ≤ 1 + d`. -/
theorem clusterLeadingRoot_le_one_add {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    clusterLeadingRoot q d ≤ 1 + d := by
  rcases eq_or_lt_of_le hq with rfl | hq2; · simp
  exact (clusterLeadingRoot_bounds hq2 hd).2.le

/-- Every complex root `z` of `clusterCharPoly q d` (`q ≥ 1`, `d > 0`) is nonzero. -/
theorem ne_zero_of_isRoot_clusterCharPoly {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d)
    {z : ℂ} (hz : (clusterCharPoly q d).IsRoot z) : z ≠ 0 := by
  rintro rfl; rw [IsRoot.def, eval_clusterCharPoly_factored hq] at hz
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hre := congrArg Complex.re hz
    simp only [Nat.sub_self, pow_zero, zero_sub, mul_neg, mul_one, Complex.sub_re, Complex.neg_re,
      Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre; linarith
  · simp only [zero_pow (by omega : q - 1 ≠ 0), zero_mul, zero_sub, neg_eq_zero,
      Complex.ofReal_eq_zero] at hz; exact hd.ne' hz

/-- Separability of `clusterCharPoly q d`: for `q ≥ 1` and `d > 0`, all complex roots are simple. -/
theorem separable_clusterCharPoly {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    (clusterCharPoly q d).Separable := by
  rw [separable_def]
  refine EuclideanDomain.isCoprime_of_dvd (fun ⟨h0, _⟩ ↦ clusterCharPoly_ne_zero hq d h0) ?_
  intro u hu _ hdu_f hdu_df
  have hu_ne : u ≠ 0 := fun h0 ↦ clusterCharPoly_ne_zero hq d (zero_dvd_iff.mp (h0 ▸ hdu_f))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root u fun hdeg0 ↦ by
    rw [eq_C_of_degree_eq_zero hdeg0] at hu hu_ne
    exact hu (isUnit_C.mpr (IsUnit.mk0 _ (C_ne_zero.mp hu_ne)))
  have hroot_f := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hz).trans hdu_f)
  have hroot_df := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hz).trans hdu_df)
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rw [IsRoot.def, derivative_clusterCharPoly le_rfl] at hroot_df; simp at hroot_df
  · rw [IsRoot.def, derivative_clusterCharPoly hq] at hroot_df
    have hpow_eq : z ^ (q - 1) = z ^ (q - 2) * z := by
      conv_lhs => rw [show q - 1 = (q - 2) + 1 by omega, pow_succ]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hpow_eq] at hroot_df
    rcases mul_eq_zero.mp (by linear_combination hroot_df :
        z ^ (q - 2) * ((q : ℂ) * z - ((q - 1 : ℕ) : ℂ)) = 0) with hzpow | hlin
    · exact pow_ne_zero (q - 2) (ne_zero_of_isRoot_clusterCharPoly hq hd hroot_f) hzpow
    · have hq_ne : (q : ℝ) ≠ 0 := by positivity
      have hz_real : z = (((q - 1 : ℕ) : ℝ) / (q : ℝ) : ℝ) := by
        apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hq_ne)
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hq_ne]; simpa using sub_eq_zero.mp hlin
      rw [hz_real, isRoot_clusterCharPoly_ofReal_iff, IsRoot.def,
        eval_clusterCharPolyReal_factored hq] at hroot_f
      set x := ((q - 1 : ℕ) : ℝ) / (q : ℝ)
      have hx_lt1 : x < 1 := by
        dsimp [x]; rw [div_lt_one (by positivity)]; exact_mod_cast Nat.sub_lt hq zero_lt_one
      linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by positivity : 0 ≤ x) (q - 1))
        (by linarith : x - 1 ≤ 0)]

/-- Separability of `clusterCharPolyReal q d` for `q ≥ 1` and `d > 0`. -/
theorem separable_clusterCharPolyReal {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    (clusterCharPolyReal q d).Separable := by
  rw [← separable_map (algebraMap ℝ ℂ), map_clusterCharPolyReal]
  exact separable_clusterCharPoly hq hd

/-- Modulus equation `‖z‖ ^ (q - 1) * ‖z - 1‖ = d` for any complex root of `clusterCharPoly q d`. -/
theorem norm_pow_mul_norm_sub_one_of_isRoot {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 ≤ d)
    {z : ℂ} (hz : (clusterCharPoly q d).IsRoot z) : ‖z‖ ^ (q - 1) * ‖z - 1‖ = d := by
  rw [IsRoot.def, eval_clusterCharPoly_factored hq, sub_eq_zero] at hz
  simpa [norm_mul, norm_pow, Real.norm_of_nonneg hd] using congrArg norm hz

private lemma norm_sub_one_sq (z : ℂ) :
    ‖z - 1‖ ^ 2 = 1 + ‖z‖ ^ 2 - 2 * ‖z‖ * Real.cos z.arg := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  linear_combination 2 * Complex.norm_mul_cos_arg z

private lemma sq_radius_eq_of_isRoot {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 ≤ d)
    {z : ℂ} (hz : (clusterCharPoly q d).IsRoot z) :
    ‖z‖ ^ (2 * (q - 1)) * (1 + ‖z‖ ^ 2 - 2 * ‖z‖ * Real.cos z.arg) = d ^ 2 := by
  have hm := congrArg (fun t ↦ t ^ 2) (norm_pow_mul_norm_sub_one_of_isRoot hq hd hz)
  simpa [mul_pow, ← pow_mul, mul_comm (q - 1) 2, norm_sub_one_sq] using hm

/-- Every complex root `z` of `clusterCharPoly q d` (`q ≥ 1`, `d > 0`) satisfies
`‖z‖ ≤ clusterLeadingRoot q d`. -/
theorem norm_le_clusterLeadingRoot_of_isRoot {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d)
    {z : ℂ} (hz : (clusterCharPoly q d).IsRoot z) : ‖z‖ ≤ clusterLeadingRoot q d := by
  have hmod := norm_pow_mul_norm_sub_one_of_isRoot hq hd.le hz
  have htri : ‖z‖ - 1 ≤ ‖z - 1‖ := by simpa using norm_sub_norm_le z (1 : ℂ)
  by_contra hgt; push Not at hgt
  have hz0_gt1 := one_lt_clusterLeadingRoot hq hd
  have hle_d := (mul_le_mul_of_nonneg_left htri (pow_nonneg (norm_nonneg z) _)).trans_eq hmod
  have hev_le : (clusterCharPolyReal q d).eval ‖z‖ ≤ 0 := by
    rw [eval_clusterCharPolyReal_factored hq]; linarith
  have hroot : (clusterCharPolyReal q d).eval (clusterLeadingRoot q d) = 0 :=
    isRoot_clusterCharPolyReal_clusterLeadingRoot hq hd
  linarith [strictMonoOn_clusterCharPolyReal hq d hz0_gt1.le (hz0_gt1.trans hgt).le hgt]

/-- Strict dominance of `clusterLeadingRoot q d` over all other complex roots. -/
theorem norm_lt_clusterLeadingRoot_of_isRoot_of_ne {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d)
    {z : ℂ} (hz : (clusterCharPoly q d).IsRoot z) (hne : z ≠ (clusterLeadingRoot q d : ℂ)) :
    ‖z‖ < clusterLeadingRoot q d := by
  refine lt_of_le_of_ne (norm_le_clusterLeadingRoot_of_isRoot hq hd hz) fun heq ↦ hne ?_
  have hr_gt1 : 1 < ‖z‖ := heq ▸ one_lt_clusterLeadingRoot hq hd
  have hmod := norm_pow_mul_norm_sub_one_of_isRoot hq hd.le hz
  have hz0_root := isRoot_clusterCharPolyReal_clusterLeadingRoot hq hd
  rw [IsRoot.def, eval_clusterCharPolyReal_factored hq, sub_eq_zero, ← heq] at hz0_root
  have hsq := norm_sub_one_sq z
  rw [mul_left_cancel₀ (pow_pos (by linarith) _).ne' (hmod.trans hz0_root.symm)] at hsq
  have hcos1 : Real.cos z.arg = 1 := by
    rcases mul_eq_zero.mp (by linear_combination -hsq : 2 * ‖z‖ * (1 - Real.cos z.arg) = 0) with
      h2r | h1c <;> linarith
  have hre : z.re = ‖z‖ := by simpa [hcos1] using (Complex.norm_mul_cos_arg z).symm
  have him : z.im = 0 := by
    have hns := Complex.sq_norm z; rw [Complex.normSq_apply, ← hre] at hns
    exact mul_self_eq_zero.mp (by linear_combination -hns)
  exact Complex.ext (by simp [hre, heq]) (by simp [him])

/-- Global upper bound `‖z‖ ≤ 1 + d` on every complex root of `clusterCharPoly q d`. -/
theorem norm_le_one_add_of_isRoot {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d)
    {z : ℂ} (hz : (clusterCharPoly q d).IsRoot z) : ‖z‖ ≤ 1 + d :=
  (norm_le_clusterLeadingRoot_of_isRoot hq hd hz).trans (clusterLeadingRoot_le_one_add hq hd)

/-- Strict global upper bound `‖z‖ < 1 + d` on every complex root for `q ≥ 2` and `d > 0`. -/
theorem norm_lt_one_add_of_isRoot {q : ℕ} (hq : 2 ≤ q) {d : ℝ} (hd : 0 < d)
    {z : ℂ} (hz : (clusterCharPoly q d).IsRoot z) : ‖z‖ < 1 + d :=
  (norm_le_clusterLeadingRoot_of_isRoot (by omega) hd hz).trans_lt
    (clusterLeadingRoot_bounds hq hd).2

private lemma exists_root_enumeration {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    ∃ r : Fin q → ℂ, r ⟨0, hq⟩ = (clusterLeadingRoot q d : ℂ) ∧ Function.Injective r ∧
      (∀ i, (clusterCharPoly q d).IsRoot (r i)) ∧
      clusterCharPoly q d = ∏ i : Fin q, (X - C (r i)) := by
  classical
  set p := clusterCharPoly q d; have hp_ne := clusterCharPoly_ne_zero hq d
  have hp_splits := IsAlgClosed.splits p
  have hnodup := nodup_roots (separable_clusterCharPoly hq hd)
  have hcard : p.roots.card = q :=
    hp_splits.natDegree_eq_card_roots.symm.trans (natDegree_clusterCharPoly hq d)
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem
    ((mem_roots hp_ne).mpr (isRoot_clusterCharPoly_clusterLeadingRoot hq hd))
  have hm_card : m.card = q - 1 := by
    have hc := (congrArg Multiset.card hm).symm.trans hcard; rw [Multiset.card_cons] at hc; omega
  obtain ⟨l, rfl⟩ := Quotient.exists_rep m
  set L : List ℂ := (clusterLeadingRoot q d : ℂ) :: l
  have hL_coe : (L : Multiset ℂ) = p.roots := hm.symm
  have hL_nodup : L.Nodup := Multiset.coe_nodup.mp (hL_coe ▸ hnodup)
  have hL_len : L.length = q := by
    have hl : l.length = q - 1 := hm_card; simp only [L, List.length_cons, hl]; omega
  let r : Fin q → ℂ := fun i ↦ L.get (i.cast hL_len.symm)
  refine ⟨r, by simp [r, L], fun i j hij ↦
    Fin.cast_injective hL_len.symm ((List.nodup_iff_injective_get.mp hL_nodup) hij),
    fun i ↦ (mem_roots hp_ne).mp (hL_coe ▸ Multiset.mem_coe.mpr (List.get_mem L _)), ?_⟩
  have hmap_len : (L.map fun a ↦ X - C a).length = q := by simp [hL_len]
  have hfin_prod : ∀ {n : ℕ} (M : List ℂ[X]) (hM : M.length = n),
      M.prod = ∏ i : Fin n, M.get (i.cast hM.symm) := by
    intro n M hM; subst hM; conv_lhs => rw [← List.ofFn_get M]
    rw [List.prod_ofFn]; rfl
  calc
    p = (p.roots.map fun a ↦ X - C a).prod :=
      hp_splits.eq_prod_roots_of_monic (monic_clusterCharPoly hq d)
    _ = (L.map fun a ↦ X - C a).prod := by rw [← hL_coe, Multiset.map_coe, Multiset.prod_coe]
    _ = ∏ i : Fin q, (L.map fun a ↦ X - C a).get (i.cast hmap_len.symm) := hfin_prod _ hmap_len
    _ = ∏ i : Fin q, (X - C (r i)) := Finset.prod_congr rfl fun i _ ↦ by simp [r]

/-- Injective enumeration `Fin q → ℂ` of the `q` complex roots of `clusterCharPoly q d` for
`q ≥ 1` and `d > 0`, sending `0` to `clusterLeadingRoot q d` (`0` when `d ≤ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def clusterRoots (q : ℕ) (d : ℝ) : Fin q → ℂ :=
  if h : 1 ≤ q ∧ 0 < d then (exists_root_enumeration h.1 h.2).choose else fun _ ↦ 0
@[simp] theorem clusterRoots_zero {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    clusterRoots q d ⟨0, hq⟩ = (clusterLeadingRoot q d : ℂ) := by
  have h : 1 ≤ q ∧ 0 < d := ⟨hq, hd⟩
  simpa [clusterRoots, h] using (exists_root_enumeration hq hd).choose_spec.1
/-- `clusterRoots q d` is injective for `q ≥ 1` and `d > 0`. -/
theorem clusterRoots_injective {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    Function.Injective (clusterRoots q d) := by
  have h : 1 ≤ q ∧ 0 < d := ⟨hq, hd⟩
  simpa [clusterRoots, h] using (exists_root_enumeration hq hd).choose_spec.2.1
/-- Every entry `clusterRoots q d i` is a root of `clusterCharPoly q d`. -/
theorem isRoot_clusterRoots {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) (i : Fin q) :
    (clusterCharPoly q d).IsRoot (clusterRoots q d i) := by
  have h : 1 ≤ q ∧ 0 < d := ⟨hq, hd⟩
  simpa [clusterRoots, h] using (exists_root_enumeration hq hd).choose_spec.2.2.1 i
/-- Complete linear factorization of `clusterCharPoly q d` over `clusterRoots q d`. -/
theorem clusterCharPoly_eq_prod {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    clusterCharPoly q d = ∏ i : Fin q, (X - C (clusterRoots q d i)) := by
  have h : 1 ≤ q ∧ 0 < d := ⟨hq, hd⟩
  simpa [clusterRoots, h] using (exists_root_enumeration hq hd).choose_spec.2.2.2
theorem mem_range_clusterRoots_iff {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) {z : ℂ} :
    z ∈ Set.range (clusterRoots q d) ↔ (clusterCharPoly q d).IsRoot z := by
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ isRoot_clusterRoots hq hd i, fun hz ↦ ?_⟩
  rw [IsRoot.def, clusterCharPoly_eq_prod hq hd, eval_prod] at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi; exact ⟨i, hi.symm⟩

/-! ### Lemma 4: argument-free sector, secondary root angle, and sharp radius bound -/

/-- Auxiliary radius function `f(r) = r ^ (q - 1) * √(1 + r ^ 2 - 2 * r * cos (π / (q - 1)))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sharpRadiusFn (q : ℕ) (r : ℝ) : ℝ :=
  r ^ (q - 1) * Real.sqrt (1 + r ^ 2 - 2 * r * Real.cos (Real.pi / (q - 1 : ℝ)))
theorem sharpRadiusFn_def (q : ℕ) (r : ℝ) :
    sharpRadiusFn q r =
      r ^ (q - 1) * Real.sqrt (1 + r ^ 2 - 2 * r * Real.cos (Real.pi / (q - 1 : ℝ))) := rfl
@[simp] theorem sharpRadiusFn_zero {q : ℕ} (hq : 2 ≤ q) : sharpRadiusFn q 0 = 0 := by
  rw [sharpRadiusFn_def, zero_pow (by omega : q - 1 ≠ 0), zero_mul]

private lemma radicand_sharpRadiusFn_pos {q : ℕ} (r : ℝ) :
    Real.sin (Real.pi / (q - 1 : ℝ)) ^ 2 ≤
      1 + r ^ 2 - 2 * r * Real.cos (Real.pi / (q - 1 : ℝ)) := by
  linarith [Real.sin_sq_add_cos_sq (Real.pi / (q - 1 : ℝ)),
    sq_nonneg (r - Real.cos (Real.pi / (q - 1 : ℝ)))]

private lemma sin_pi_div_q_sub_one_pos {q : ℕ} (hq : 3 ≤ q) :
    0 < Real.sin (Real.pi / (q - 1 : ℝ)) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith)) ?_
  exact (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 2)
    (by linarith)).trans_lt (by linarith [Real.pi_pos])

/-- Lower bound `sharpRadiusFn q r ≥ r ^ (q - 1) * sin (π / (q - 1))` for `q ≥ 3` and `r ≥ 0`. -/
theorem pow_mul_sin_le_sharpRadiusFn {q : ℕ} (hq : 3 ≤ q) {r : ℝ} (hr : 0 ≤ r) :
    r ^ (q - 1) * Real.sin (Real.pi / (q - 1 : ℝ)) ≤ sharpRadiusFn q r := by
  rw [sharpRadiusFn_def]; apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
  rw [← Real.sqrt_sq (sin_pi_div_q_sub_one_pos hq).le]
  exact Real.sqrt_le_sqrt (radicand_sharpRadiusFn_pos r)

/-- Continuity of `sharpRadiusFn q` on `ℝ`. -/
theorem continuous_sharpRadiusFn (q : ℕ) : Continuous (sharpRadiusFn q) := by
  unfold sharpRadiusFn; fun_prop

private lemma strictMonoOn_sq_radius_fn {q : ℕ} (hq : 3 ≤ q) {c : ℝ}
    (hc : c ≤ Real.cos (Real.pi / (q - 1 : ℝ))) :
    StrictMonoOn (fun r : ℝ ↦ r ^ (2 * (q - 1)) * (1 + r ^ 2 - 2 * r * c)) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun r hr ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hr; set m : ℕ := q - 1; have hm : 2 ≤ m := by omega
  have hdf : HasDerivAt (fun x : ℝ ↦ x ^ (2 * m) * (1 + x ^ 2 - 2 * x * c))
      (((2 * m : ℕ) : ℝ) * r ^ (2 * m - 1) * (1 + r ^ 2 - 2 * r * c) +
        r ^ (2 * m) * (0 + 2 * r ^ 1 - 2 * 1 * c)) r :=
    (hasDerivAt_pow (2 * m) r).mul (((hasDerivAt_const r 1).add (hasDerivAt_pow 2 r)).sub
      (((hasDerivAt_id r).const_mul 2).mul_const c))
  change 0 < deriv (fun x : ℝ ↦ x ^ (2 * m) * (1 + x ^ 2 - 2 * x * c)) r
  rw [hdf.deriv, show r ^ (2 * m) = r ^ (2 * m - 1) * r by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ],
    show ((2 * m : ℕ) : ℝ) * r ^ (2 * m - 1) * (1 + r ^ 2 - 2 * r * c) +
      r ^ (2 * m - 1) * r * (0 + 2 * r ^ 1 - 2 * 1 * c) =
      2 * r ^ (2 * m - 1) * ((m : ℝ) + ((m : ℝ) + 1) * r ^ 2 - (2 * (m : ℝ) + 1) * r * c) by
      push_cast; ring]
  apply mul_pos (mul_pos zero_lt_two (pow_pos hr _))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rcases le_or_gt c 0 with hc_nonpos | hc_pos
  · have hr2_pos : 0 ≤ ((m : ℝ) + 1) * r ^ 2 := by positivity
    linarith [mul_nonneg_of_nonpos_of_nonpos (by nlinarith : -(2 * (m : ℝ) + 1) * r ≤ 0) hc_nonpos]
  · have hjordan := Real.mul_le_sin (div_nonneg Real.pi_pos.le (Nat.cast_nonneg m))
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hm))
    have hsin_ge : 2 / (m : ℝ) ≤ Real.sin (Real.pi / (m : ℝ)) := by
      rwa [show 2 / Real.pi * (Real.pi / (m : ℝ)) = 2 / (m : ℝ) by field_simp [Real.pi_ne_zero]]
        at hjordan
    have hc_le_m : c ≤ Real.cos (Real.pi / (m : ℝ)) := by
      dsimp [m]; rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hsin_sq : (2 / (m : ℝ)) ^ 2 ≤ 1 - c ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / (m : ℝ)),
        pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 / (m : ℝ)) hsin_ge 2,
        pow_le_pow_left₀ hc_pos.le hc_le_m 2]
    have hm2_c2 : (m : ℝ) ^ 2 * c ^ 2 ≤ (m : ℝ) ^ 2 - 4 := by
      have h4 : (m : ℝ) ^ 2 * (2 / (m : ℝ)) ^ 2 = 4 := by field_simp [hm_pos.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hsin_sq (sq_nonneg (m : ℝ))]
    have hquad : 0 < 4 * ((m : ℝ) + 1) * (m : ℝ) ^ 2 *
        ((m : ℝ) + ((m : ℝ) + 1) * r ^ 2 - (2 * (m : ℝ) + 1) * r * c) := by
      rw [show 4 * ((m : ℝ) + 1) * (m : ℝ) ^ 2 *
          ((m : ℝ) + ((m : ℝ) + 1) * r ^ 2 - (2 * (m : ℝ) + 1) * r * c) =
          (m : ℝ) ^ 2 * (2 * ((m : ℝ) + 1) * r - (2 * (m : ℝ) + 1) * c) ^ 2 +
          (4 * (m : ℝ) ^ 3 * ((m : ℝ) + 1) - (2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) ^ 2 * c ^ 2)) by
          ring]
      have hsq1 : 0 ≤ (m : ℝ) ^ 2 * (2 * ((m : ℝ) + 1) * r - (2 * (m : ℝ) + 1) * c) ^ 2 := by
        positivity
      have hdiff : 4 * (m : ℝ) ^ 3 * ((m : ℝ) + 1) -
          (2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) ^ 2 - 4) = 15 * (m : ℝ) ^ 2 + 16 * (m : ℝ) + 4 := by
        ring
      linarith [mul_le_mul_of_nonneg_left hm2_c2 (sq_nonneg (2 * (m : ℝ) + 1)), sq_nonneg (m : ℝ)]
    exact pos_of_mul_pos_right hquad (by positivity)

/-- **Strict monotonicity of `sharpRadiusFn q` on `[0, ∞)`** for `q ≥ 3`. -/
theorem strictMonoOn_sharpRadiusFn {q : ℕ} (hq : 3 ≤ q) :
    StrictMonoOn (sharpRadiusFn q) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hsq : ∀ r : ℝ, (sharpRadiusFn q r) ^ 2 =
      r ^ (2 * (q - 1)) * (1 + r ^ 2 - 2 * r * Real.cos (Real.pi / (q - 1 : ℝ))) := fun r ↦ by
    rw [sharpRadiusFn_def, mul_pow, ← pow_mul, mul_comm (q - 1) 2, Real.sq_sqrt
      ((pow_pos (sin_pi_div_q_sub_one_pos hq) 2).trans_le (radicand_sharpRadiusFn_pos r)).le]
  have hlt_sq : (sharpRadiusFn q x) ^ 2 < (sharpRadiusFn q y) ^ 2 := by
    rw [hsq x, hsq y]; exact strictMonoOn_sq_radius_fn hq le_rfl hx hy hxy
  have hfy_nonneg : 0 ≤ sharpRadiusFn q y := by
    rw [sharpRadiusFn_def]; exact mul_nonneg (pow_nonneg hy _) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (sharpRadiusFn q x)]

/-- Divergence `Tendsto (sharpRadiusFn q) atTop atTop` as `r → ∞` for `q ≥ 3`. -/
theorem tendsto_sharpRadiusFn_atTop {q : ℕ} (hq : 3 ≤ q) :
    Tendsto (sharpRadiusFn q) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_pow_atTop (by omega : q - 1 ≠ 0)).atTop_mul_const (sin_pi_div_q_sub_one_pos hq))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr; exact pow_mul_sin_le_sharpRadiusFn hq hr

private lemma existsUnique_sharpRadiusBound {q : ℕ} (hq : 3 ≤ q) {d : ℝ} (hd : 0 < d) :
    ∃! r : ℝ, 0 < r ∧ sharpRadiusFn q r = d := by
  obtain ⟨r, hr_pos, hr_eq⟩ := intermediate_value_Ioi
    (continuous_sharpRadiusFn q).continuousOn (tendsto_sharpRadiusFn_atTop hq)
    (by rw [sharpRadiusFn_zero (by omega), Set.mem_Ioi]; exact hd)
  exact ⟨r, ⟨hr_pos, hr_eq⟩, fun r' ⟨hr'_pos, hr'_eq⟩ ↦
    (strictMonoOn_sharpRadiusFn hq).injOn hr'_pos.le hr_pos.le (hr'_eq.trans hr_eq.symm)⟩

/-- Positive inverse `f⁻¹(d)` solving `sharpRadiusFn q r = d` (`0` outside `q ≥ 3, d > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def sharpRadiusBound (q : ℕ) (d : ℝ) : ℝ :=
  if h : 3 ≤ q ∧ 0 < d then (existsUnique_sharpRadiusBound h.1 h.2).choose else 0
/-- Specification of `sharpRadiusBound`: positivity and inverse identity `f(f⁻¹(d)) = d`. -/
theorem sharpRadiusBound_spec {q : ℕ} (hq : 3 ≤ q) {d : ℝ} (hd : 0 < d) :
    0 < sharpRadiusBound q d ∧ sharpRadiusFn q (sharpRadiusBound q d) = d := by
  have h : 3 ≤ q ∧ 0 < d := ⟨hq, hd⟩
  simpa [sharpRadiusBound, h] using (existsUnique_sharpRadiusBound hq hd).choose_spec.1
/-- Positivity of `sharpRadiusBound q d` for `q ≥ 3` and `d > 0`. -/
theorem sharpRadiusBound_pos {q : ℕ} (hq : 3 ≤ q) {d : ℝ} (hd : 0 < d) :
    0 < sharpRadiusBound q d := (sharpRadiusBound_spec hq hd).1
@[simp] theorem sharpRadiusFn_sharpRadiusBound {q : ℕ} (hq : 3 ≤ q) {d : ℝ} (hd : 0 < d) :
    sharpRadiusFn q (sharpRadiusBound q d) = d := (sharpRadiusBound_spec hq hd).2

/-- Explicit upper bound `sharpRadiusBound q d ≤ (d / sin (π / (q - 1))) ^ (1 / (q - 1))`. -/
theorem sharpRadiusBound_le_rpow {q : ℕ} (hq : 3 ≤ q) {d : ℝ} (hd : 0 < d) :
    sharpRadiusBound q d ≤ (d / Real.sin (Real.pi / (q - 1 : ℝ))) ^ (1 / (q - 1 : ℝ)) := by
  obtain ⟨hr_pos, hr_eq⟩ := sharpRadiusBound_spec hq hd
  have hpow_le : (sharpRadiusBound q d) ^ (q - 1) ≤ d / Real.sin (Real.pi / (q - 1 : ℝ)) :=
    (le_div_iff₀ (sin_pi_div_q_sub_one_pos hq)).mpr
      ((pow_mul_sin_le_sharpRadiusFn hq hr_pos.le).trans_eq hr_eq)
  have hq1_pos : (0 : ℝ) < (q - 1 : ℝ) := by
    have : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq; linarith
  have hrpow := Real.rpow_le_rpow (pow_nonneg hr_pos.le _) hpow_le
    (div_nonneg zero_le_one hq1_pos.le)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_one, mul_one_div_cancel hq1_pos.ne', Real.rpow_one] at hrpow

/-- **Lemma 4 (argument-free sector)**: for `q ≥ 3` and `d > 0`, no complex root `z` of
`clusterCharPoly q d` satisfies `0 < z.arg ≤ π / (q - 1)`. -/
theorem not_isRoot_of_arg_le_pi_div {q : ℕ} (hq : 3 ≤ q) {d : ℝ} (hd : 0 < d)
    {z : ℂ} (harg_pos : 0 < z.arg) (harg_le : z.arg ≤ Real.pi / (q - 1 : ℝ)) :
    ¬ (clusterCharPoly q d).IsRoot z := by
  intro hz; have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hz_im : 0 < z.im := by
    by_contra him; push Not at him
    rcases him.lt_or_eq with hneg | hzero
    · linarith [Complex.arg_neg_iff.mpr hneg]
    · rcases lt_or_ge z.re 0 with hre_neg | hre_nonneg
      · have hlt_pi : Real.pi / (q - 1 : ℝ) < Real.pi :=
          (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 2)
            (by linarith)).trans_lt (by linarith [Real.pi_pos])
        linarith [Complex.arg_eq_pi_iff.mpr ⟨hre_neg, hzero⟩]
      · linarith [Complex.arg_eq_zero_iff.mpr ⟨hre_nonneg, hzero⟩]
  have hw_im : 0 < (z - 1).im := by simp [hz_im]
  have hw_ne0 : z - 1 ≠ 0 := fun h0 ↦ by rw [h0] at hw_im; simp at hw_im
  have hw_arg_pos : 0 < (z - 1).arg := by
    rw [Complex.arg_of_im_pos hw_im, Real.arccos_pos, div_lt_one (norm_pos_iff.mpr hw_ne0)]
    have hsq : (z - 1).re ^ 2 < ‖z - 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_pos_of_pos hw_im]
    by_contra hge; push Not at hge; nlinarith [norm_nonneg (z - 1)]
  set θ := ((q - 1 : ℕ) : ℝ) * z.arg + (z - 1).arg
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith [mul_nonneg (Nat.cast_nonneg (q - 1)) harg_pos.le]
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp [θ]; have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
    have hmul : ((q - 1 : ℕ) : ℝ) * z.arg ≤ Real.pi := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      exact (mul_le_mul_of_nonneg_left harg_le hq1_pos.le).trans_eq
        (mul_div_cancel₀ Real.pi hq1_pos.ne')
    linarith [Complex.arg_lt_pi_iff.mpr (Or.inr hw_im.ne')]
  have hprod : z ^ (q - 1) * (z - 1) = (d : ℂ) := by
    rwa [IsRoot.def, eval_clusterCharPoly_factored (by omega), sub_eq_zero] at hz
  have hang : ((z ^ (q - 1) * (z - 1)).arg : Real.Angle) = ((d : ℂ).arg : Real.Angle) := by
    rw [hprod]
  rw [Complex.arg_mul_coe_angle (pow_ne_zero _ (ne_zero_of_isRoot_clusterCharPoly (by omega) hd hz))
    hw_ne0, Complex.arg_pow_coe_angle, Complex.arg_ofReal_of_nonneg hd.le,
    Real.Angle.coe_zero] at hang
  have hang' : (θ : Real.Angle) = 0 := by
    rw [show θ = (q - 1) • z.arg + (z - 1).arg by dsimp [θ]; rw [nsmul_eq_mul],
      Real.Angle.coe_add, Real.Angle.coe_nsmul]; exact hang
  obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hang'; rw [zsmul_eq_mul] at hk
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
    nlinarith [Real.pi_pos]
  · simp at hk; linarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk_pos
    nlinarith [Real.pi_pos]

private lemma isRoot_polar_ratio {q : ℕ} (hq : 3 ≤ q) {d β : ℝ}
    (hsin_q : Real.sin ((q : ℝ) * β) ≠ 0)
    (hΦ : (-Real.sin (((q - 1 : ℕ) : ℝ) * β)) ^ (q - 1) * Real.sin β -
      d * (-Real.sin ((q : ℝ) * β)) ^ q = 0) :
    (clusterCharPoly q d).IsRoot
      (((Real.sin (((q - 1 : ℕ) : ℝ) * β) / Real.sin ((q : ℝ) * β) : ℝ) : ℂ) *
        Complex.exp ((β : ℂ) * Complex.I)) := by
  rw [isRoot_clusterCharPoly_iff]
  set u := -Real.sin (((q - 1 : ℕ) : ℝ) * β); set v := -Real.sin ((q : ℝ) * β)
  have hv_ne : v ≠ 0 := neg_ne_zero.mpr hsin_q; set r := u / v
  rw [show Real.sin (((q - 1 : ℕ) : ℝ) * β) / Real.sin ((q : ℝ) * β) = r by
    dsimp [r, u, v]; rw [neg_div_neg_eq]]
  set z₁ : ℂ := (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)
  have hpow : ∀ n : ℕ, z₁ ^ n = (r ^ n : ℝ) *
      ((Real.cos ((n : ℝ) * β) : ℂ) + (Real.sin ((n : ℝ) * β) : ℂ) * Complex.I) := fun n ↦ by
    dsimp [z₁]; rw [mul_pow, ← Complex.exp_nat_mul,
      show ((n : ℂ) * ((β : ℂ) * Complex.I)) = (((n : ℝ) * β : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]; push_cast; rfl
  rw [hpow q, hpow (q - 1)]
  have htrig_sub : Real.sin (((q - 1 : ℕ) : ℝ) * β) * Real.cos ((q : ℝ) * β) -
      Real.cos (((q - 1 : ℕ) : ℝ) * β) * Real.sin ((q : ℝ) * β) = -Real.sin β := by
    rw [← Real.sin_sub, show ((q - 1 : ℕ) : ℝ) * β - (q : ℝ) * β = -β by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring, Real.sin_neg]
  have hre_eq : r ^ q * Real.cos ((q : ℝ) * β) -
      r ^ (q - 1) * Real.cos (((q - 1 : ℕ) : ℝ) * β) = d := by
    have hv_pow_q : v ^ q = v ^ (q - 1) * v := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), pow_succ]
    rw [show r ^ q = u ^ (q - 1) * u / v ^ q by
      dsimp [r]; rw [div_pow]; congr 1
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), pow_succ], div_pow u v (q - 1)]
    have hvq_ne : v ^ q ≠ 0 := pow_ne_zero q hv_ne
    have hvq1_ne : v ^ (q - 1) ≠ 0 := pow_ne_zero _ hv_ne
    apply mul_right_cancel₀ hvq_ne
    have halg : (u ^ (q - 1) * u / v ^ q * Real.cos ((q : ℝ) * β) -
        u ^ (q - 1) / v ^ (q - 1) * Real.cos (((q - 1 : ℕ) : ℝ) * β)) * v ^ q =
        u ^ (q - 1) * (u * Real.cos ((q : ℝ) * β) - v * Real.cos (((q - 1 : ℕ) : ℝ) * β)) := by
      rw [hv_pow_q] at hvq_ne ⊢; field_simp [hvq1_ne, hv_ne]
    rw [halg, show u * Real.cos ((q : ℝ) * β) - v * Real.cos (((q - 1 : ℕ) : ℝ) * β) =
      Real.sin β by dsimp [u, v]; linarith [htrig_sub], sub_eq_zero.mp hΦ]
  have him_eq : r ^ q * Real.sin ((q : ℝ) * β) -
      r ^ (q - 1) * Real.sin (((q - 1 : ℕ) : ℝ) * β) = 0 := by
    rw [show r ^ q = r ^ (q - 1) * r by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), pow_succ]]
    have hrv : r * Real.sin ((q : ℝ) * β) = Real.sin (((q - 1 : ℕ) : ℝ) * β) := by
      rw [show Real.sin ((q : ℝ) * β) = -v by dsimp [v]; ring,
        show Real.sin (((q - 1 : ℕ) : ℝ) * β) = -u by dsimp [u]; ring]
      dsimp [r]; field_simp [hv_ne]
    linear_combination r ^ (q - 1) * hrv
  exact Complex.ext
    (by simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.I_re, Complex.I_im]; linarith [hre_eq])
    (by simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.I_re, Complex.I_im]; linarith [him_eq])

/-- **Lemma 4 (`2021-06-25.tex`, lines 1190–1236)**: for `q ≥ 3` and `d > 0`, there
exists a complex root `z₁` of `clusterCharPoly q d` with `π / (q - 1) < z₁.arg ≤ 2 * π / q` and
`‖z₁‖ ≤ sharpRadiusBound q d ≤ (d / sin (π / (q - 1))) ^ (1 / (q - 1))`. -/
theorem exists_secondary_root_sharproots {q : ℕ} (hq : 3 ≤ q) {d : ℝ} (hd : 0 < d) :
    ∃ z₁ : ℂ, (clusterCharPoly q d).IsRoot z₁ ∧ Real.pi / (q - 1 : ℝ) < z₁.arg ∧
      z₁.arg ≤ 2 * Real.pi / (q : ℝ) ∧ ‖z₁‖ ≤ sharpRadiusBound q d ∧
      sharpRadiusBound q d ≤ (d / Real.sin (Real.pi / (q - 1 : ℝ))) ^ (1 / (q - 1 : ℝ)) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq_cast_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  set β₀ := Real.pi / ((q : ℝ) - 1); set β₁ := 2 * Real.pi / (q : ℝ)
  have hβ₀_lt_β₁ : β₀ < β₁ := by
    dsimp [β₀, β₁]; rw [div_lt_div_iff₀ hq1_pos hq_pos]; nlinarith [Real.pi_pos]
  have hβ₁_lt_pi : β₁ < Real.pi := by dsimp [β₁]; rw [div_lt_iff₀ hq_pos]; nlinarith [Real.pi_pos]
  let Φ : ℝ → ℝ := fun β ↦ (-Real.sin (((q - 1 : ℕ) : ℝ) * β)) ^ (q - 1) * Real.sin β -
    d * (-Real.sin ((q : ℝ) * β)) ^ q
  have hΦ_left : Φ β₀ < 0 := by
    dsimp [Φ, β₀]; rw [hq_cast_sub, mul_div_cancel₀ Real.pi hq1_pos.ne', Real.sin_pi, neg_zero,
      zero_pow (by omega : q - 1 ≠ 0), zero_mul, zero_sub,
      show (q : ℝ) * (Real.pi / ((q : ℝ) - 1)) = Real.pi / ((q : ℝ) - 1) + Real.pi by
        field_simp [hq1_pos.ne']; ring, Real.sin_add_pi, neg_neg]
    linarith [mul_pos hd (pow_pos (sin_pi_div_q_sub_one_pos hq) q)]
  have hΦ_right : 0 < Φ β₁ := by
    dsimp [Φ, β₁]; rw [mul_div_cancel₀ (2 * Real.pi) hq_pos.ne', Real.sin_two_pi, neg_zero,
      zero_pow (by omega : q ≠ 0), mul_zero, sub_zero,
      show ((q - 1 : ℕ) : ℝ) * (2 * Real.pi / (q : ℝ)) = 2 * Real.pi - 2 * Real.pi / (q : ℝ) by
        rw [hq_cast_sub]; field_simp [hq_pos.ne'], Real.sin_two_pi_sub, neg_neg]
    have hsin_β₁ := Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) hq_pos) hβ₁_lt_pi
    exact mul_pos (pow_pos hsin_β₁ _) hsin_β₁
  obtain ⟨β, ⟨hβ_ge, hβ_le⟩, hΦ_eq⟩ := intermediate_value_Icc hβ₀_lt_β₁.le
    (by dsimp [Φ]; fun_prop) ⟨hΦ_left.le, hΦ_right.le⟩
  have hβ_gt : β₀ < β := lt_of_le_of_ne hβ_ge (fun heq ↦ by subst heq; linarith)
  have hβ_lt : β < β₁ := lt_of_le_of_ne hβ_le (fun heq ↦ by subst heq; linarith)
  have hβ_pos : 0 < β := (div_pos Real.pi_pos hq1_pos).trans hβ_gt
  have hβ_lt_pi : β < Real.pi := hβ_lt.trans hβ₁_lt_pi
  have hq1β_gt_pi : Real.pi < ((q - 1 : ℕ) : ℝ) * β := by
    rw [hq_cast_sub, show Real.pi = ((q : ℝ) - 1) * β₀ by
      dsimp [β₀]; rw [mul_div_cancel₀ _ hq1_pos.ne']]
    exact mul_lt_mul_of_pos_left hβ_gt hq1_pos
  have hqβ_lt_2pi : (q : ℝ) * β < 2 * Real.pi := by
    refine (mul_lt_mul_of_pos_left hβ_lt hq_pos).trans_eq ?_
    dsimp [β₁]; exact mul_div_cancel₀ _ hq_pos.ne'
  have hu_neg : Real.sin (((q - 1 : ℕ) : ℝ) * β) < 0 := by
    have hq1_lt : ((q - 1 : ℕ) : ℝ) * β < 2 * Real.pi := by rw [hq_cast_sub]; nlinarith
    have h := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < ((q - 1 : ℕ) : ℝ) * β - Real.pi)
      (by linarith); rw [Real.sin_sub_pi] at h; linarith
  have hv_neg : Real.sin ((q : ℝ) * β) < 0 := by
    have hqβ_gt : Real.pi < (q : ℝ) * β := hq1β_gt_pi.trans_le (by rw [hq_cast_sub]; nlinarith)
    have h := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (q : ℝ) * β - Real.pi) (by linarith)
    rw [Real.sin_sub_pi] at h; linarith
  set r := Real.sin (((q - 1 : ℕ) : ℝ) * β) / Real.sin ((q : ℝ) * β)
  set z₁ : ℂ := (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)
  have hz₁_arg : z₁.arg = β := by
    rw [show z₁ = (r : ℂ) * (Complex.cos (β : ℂ) + Complex.sin (β : ℂ) * Complex.I) by
      simp [z₁, Complex.exp_mul_I]]
    exact Complex.arg_mul_cos_add_sin_mul_I (div_pos_of_neg_of_neg hu_neg hv_neg)
      ⟨by linarith [Real.pi_pos], hβ_lt_pi.le⟩
  have hz₁_root : (clusterCharPoly q d).IsRoot z₁ := isRoot_polar_ratio hq hv_neg.ne hΦ_eq
  refine ⟨z₁, hz₁_root, hz₁_arg ▸ hβ_gt, hz₁_arg ▸ hβ_le, ?_, sharpRadiusBound_le_rpow hq hd⟩
  have hmod := norm_pow_mul_norm_sub_one_of_isRoot (by omega) hd.le hz₁_root
  rw [← Real.sqrt_sq (norm_nonneg (z₁ - 1)), norm_sub_one_sq, hz₁_arg] at hmod
  have hcos_le := Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, hβ₀_lt_β₁.le.trans hβ₁_lt_pi.le⟩ ⟨hβ_pos.le, hβ_lt_pi.le⟩ hβ_gt.le
  have hfn_le_d : sharpRadiusFn q ‖z₁‖ ≤ d := by
    rw [sharpRadiusFn_def, ← hmod]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg z₁) _)
    apply Real.sqrt_le_sqrt; dsimp [β₀] at hcos_le; nlinarith [norm_nonneg z₁]
  rw [← sharpRadiusFn_sharpRadiusBound hq hd] at hfn_le_d
  by_contra hgt; push Not at hgt
  linarith [strictMonoOn_sharpRadiusFn hq (sharpRadiusBound_pos hq hd).le (norm_nonneg z₁) hgt]

/-! ### Lemma 5: modulus strictly decreases with argument in `[0, π]` -/

private lemma quadratic_root_im_zero {d : ℝ} (hd : 0 < d) {u : ℂ}
    (hu : (clusterCharPoly 2 d).IsRoot u) : u.im = 0 := by
  have hu_eq := isRoot_clusterCharPoly_iff.mp hu
  rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, pow_two] at hu_eq
  have him := congrArg Complex.im hu_eq; have hre := congrArg Complex.re hu_eq
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im] at him
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re] at hre
  by_contra him_ne
  have hre_half : u.re = 1 / 2 := by
    linarith [(mul_eq_zero.mp (by linarith : (2 * u.re - 1) * u.im = 0)).resolve_right him_ne]
  nlinarith [sq_nonneg u.im]

private lemma ne_leading_of_arg {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) {u : ℂ}
    (hu : (clusterCharPoly q d).IsRoot u) (hne : u ≠ (clusterLeadingRoot q d : ℂ)) : u.arg ≠ 0 := by
  intro h0; have hu0 := Complex.arg_eq_zero_iff.mp h0
  have hu_pos : 0 < u.re := lt_of_le_of_ne hu0.1 fun hre0 ↦
    ne_zero_of_isRoot_clusterCharPoly hq hd hu (Complex.ext hre0.symm hu0.2)
  have hu_coe : u = (u.re : ℂ) := Complex.ext rfl hu0.2
  exact hne (hu_coe.trans (congrArg Complex.ofReal (eq_clusterLeadingRoot_of_pos_of_isRoot hq hd
    hu_pos (isRoot_clusterCharPoly_ofReal_iff.mp (hu_coe ▸ hu)))))

/-- **Lemma `secondary` (`2021-06-25.tex`, lines 1255–1264)**: if `z'` and `z''` are roots of
`clusterCharPoly q d` (`q ≥ 2`, `d > 0`) with `0 ≤ z'.arg < z''.arg ≤ π`, then `‖z''‖ < ‖z'‖`. -/
theorem norm_lt_of_arg_lt_of_isRoot {q : ℕ} (hq : 2 ≤ q) {d : ℝ} (hd : 0 < d)
    {z' z'' : ℂ} (hz' : (clusterCharPoly q d).IsRoot z')
    (hz'' : (clusterCharPoly q d).IsRoot z'')
    (harg0 : 0 ≤ z'.arg) (harg_lt : z'.arg < z''.arg) (harg_pi : z''.arg ≤ Real.pi) :
    ‖z''‖ < ‖z'‖ := by
  have hq1 : 1 ≤ q := by omega
  rcases harg0.eq_or_lt with harg0_eq | harg0_pos
  · by_cases heq : z' = (clusterLeadingRoot q d : ℂ)
    · have hz''_ne : z'' ≠ (clusterLeadingRoot q d : ℂ) := fun h2 ↦ by
        rw [h2, Complex.arg_ofReal_of_nonneg (clusterLeadingRoot_pos hq1 hd).le] at harg_lt
        linarith
      simpa [heq, abs_of_pos (clusterLeadingRoot_pos hq1 hd)] using
        norm_lt_clusterLeadingRoot_of_isRoot_of_ne hq1 hd hz'' hz''_ne
    · exact absurd harg0_eq.symm (ne_leading_of_arg hq1 hd hz' heq)
  · rcases eq_or_lt_of_le hq with rfl | hq3
    · exfalso; have him0 := quadratic_root_im_zero hd hz'
      rcases lt_or_ge z'.re 0 with hre_n | hre_nn
      · linarith [Complex.arg_eq_pi_iff.mpr ⟨hre_n, him0⟩]
      · linarith [Complex.arg_eq_zero_iff.mpr ⟨hre_nn, him0⟩]
    · have harg'_gt : Real.pi / (q - 1 : ℝ) < z'.arg := by
        by_contra hle; push Not at hle; exact not_isRoot_of_arg_le_pi_div hq3 hd harg0_pos hle hz'
      have hcos_lt := Real.strictAntiOn_cos ⟨harg0, harg_lt.le.trans harg_pi⟩
        ⟨(harg0.trans_lt harg_lt).le, harg_pi⟩ harg_lt
      have hcos'_le : Real.cos z'.arg ≤ Real.cos (Real.pi / (q - 1 : ℝ)) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨(div_pos Real.pi_pos (by
            have : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq3; linarith)).le,
            (harg'_gt.trans harg_lt).le.trans harg_pi⟩
          ⟨harg0, harg_lt.le.trans harg_pi⟩ harg'_gt.le
      have hmod' := sq_radius_eq_of_isRoot hq1 hd.le hz'
      have hmod'' := sq_radius_eq_of_isRoot hq1 hd.le hz''
      have hz''_pos : 0 < ‖z''‖ := norm_pos_iff.mpr (ne_zero_of_isRoot_clusterCharPoly hq1 hd hz'')
      by_contra hge; push Not at hge
      have hmono := (strictMonoOn_sq_radius_fn hq3 hcos'_le).monotoneOn
        (norm_nonneg z') (norm_nonneg z'') hge
      linarith [show ‖z''‖ ^ (2 * (q - 1)) * (1 + ‖z''‖ ^ 2 - 2 * ‖z''‖ * Real.cos z'.arg) <
        ‖z''‖ ^ (2 * (q - 1)) * (1 + ‖z''‖ ^ 2 - 2 * ‖z''‖ * Real.cos z''.arg) from
        mul_lt_mul_of_pos_left (by nlinarith) (pow_pos hz''_pos _)]

/-- Conjugate invariance of `clusterCharPoly q d`: if `z` is a root, so is `starRingEnd ℂ z`. -/
theorem isRoot_conj_of_isRoot {q : ℕ} {d : ℝ} {z : ℂ} (hz : (clusterCharPoly q d).IsRoot z) :
    (clusterCharPoly q d).IsRoot (starRingEnd ℂ z) := by
  rw [isRoot_clusterCharPoly_iff] at hz ⊢
  simpa [map_sub, map_pow] using congrArg (starRingEnd ℂ) hz

/-- Corollary of Lemma 5 (`2021-06-25.tex`, line 1266): for `q ≥ 2` and `d > 0`, there
exists a root `z₁` of `clusterCharPoly q d` with smallest positive argument in `(0, π]`, and every
non-leading root `z ≠ clusterLeadingRoot q d` satisfies `‖z‖ ≤ ‖z₁‖`. -/
theorem exists_min_pos_arg_root_bound {q : ℕ} (hq : 2 ≤ q) {d : ℝ} (hd : 0 < d) :
    ∃ z₁ : ℂ, (clusterCharPoly q d).IsRoot z₁ ∧ 0 < z₁.arg ∧ z₁.arg ≤ Real.pi ∧
      (∀ w : ℂ, (clusterCharPoly q d).IsRoot w → 0 < w.arg → z₁.arg ≤ w.arg) ∧
      (∀ z : ℂ, (clusterCharPoly q d).IsRoot z → z ≠ (clusterLeadingRoot q d : ℂ) →
        ‖z‖ ≤ ‖z₁‖) := by
  classical
  have hq1 : 1 ≤ q := by omega
  let S : Finset ℂ := (Finset.univ.image (clusterRoots q d)).filter (fun w ↦ 0 < w.arg)
  have hS_nonempty : S.Nonempty := by
    let i₁ : Fin q := ⟨1, hq⟩; let w := clusterRoots q d i₁
    have hw_root := isRoot_clusterRoots hq1 hd i₁
    have hw_ne : w ≠ (clusterLeadingRoot q d : ℂ) := by
      rw [← clusterRoots_zero hq1 hd]; exact (clusterRoots_injective hq1 hd).ne (by simp [i₁])
    rcases lt_or_gt_of_ne (ne_leading_of_arg hq1 hd hw_root hw_ne) with hneg | hpos
    · obtain ⟨j, hj⟩ := (mem_range_clusterRoots_iff hq1 hd).mpr (isRoot_conj_of_isRoot hw_root)
      refine ⟨starRingEnd ℂ w, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩, ?_⟩⟩
      rw [Complex.arg_conj]; split_ifs <;> linarith [Real.pi_pos]
    · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i₁), hpos⟩⟩
  obtain ⟨z₁, hz₁_mem, hz₁_min⟩ := S.exists_min_image Complex.arg hS_nonempty
  obtain ⟨hz₁_img, hz₁_arg_pos⟩ := Finset.mem_filter.mp hz₁_mem
  obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hz₁_img
  have hz₁_root := isRoot_clusterRoots hq1 hd k₁
  have hz₁_min_all : ∀ w : ℂ, (clusterCharPoly q d).IsRoot w → 0 < w.arg →
      (clusterRoots q d k₁).arg ≤ w.arg := fun w hw hw_pos ↦ by
    obtain ⟨j, rfl⟩ := (mem_range_clusterRoots_iff hq1 hd).mpr hw
    exact hz₁_min _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hw_pos⟩)
  refine ⟨clusterRoots q d k₁, hz₁_root, hz₁_arg_pos, Complex.arg_le_pi _, hz₁_min_all, ?_⟩
  suffices haux : ∀ w : ℂ, (clusterCharPoly q d).IsRoot w → 0 < w.arg →
      ‖w‖ ≤ ‖clusterRoots q d k₁‖ by
    intro z hz hne
    rcases lt_or_gt_of_ne (ne_leading_of_arg hq1 hd hz hne) with hneg | hpos
    · have hw_pos : 0 < (starRingEnd ℂ z).arg := by
        rw [Complex.arg_conj]; split_ifs <;> linarith [Real.pi_pos]
      simpa [Complex.norm_conj] using haux (starRingEnd ℂ z) (isRoot_conj_of_isRoot hz) hw_pos
    · exact haux z hz hpos
  intro w hw hw_pos
  rcases (hz₁_min_all w hw hw_pos).eq_or_lt with heq_arg | hlt_arg
  · rcases eq_or_lt_of_le hq with rfl | hq3
    · have hreal_neg : ∀ u : ℂ, (clusterCharPoly 2 d).IsRoot u → 0 < u.arg →
          ‖u‖ ^ 2 + ‖u‖ = d := fun u hu hu_pos ↦ by
        have him0 := quadratic_root_im_zero hd hu
        have hre_neg : u.re < 0 := by
          by_contra hre_nn; push Not at hre_nn
          linarith [Complex.arg_eq_zero_iff.mpr ⟨hre_nn, him0⟩]
        have hu_coe : u = (u.re : ℂ) := Complex.ext rfl him0
        have hnorm : ‖u‖ = -u.re := by
          conv_lhs => rw [hu_coe]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre_neg]
        have hu_eq := isRoot_clusterCharPoly_iff.mp hu
        rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, pow_two] at hu_eq
        have hre := congrArg Complex.re hu_eq
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, him0] at hre; nlinarith
      nlinarith [hreal_neg w hw hw_pos, hreal_neg _ hz₁_root hz₁_arg_pos,
        norm_nonneg w, norm_nonneg (clusterRoots 2 d k₁)]
    · have harg_gt : Real.pi / (q - 1 : ℝ) < (clusterRoots q d k₁).arg := by
        by_contra hle; push Not at hle
        exact not_isRoot_of_arg_le_pi_div hq3 hd hz₁_arg_pos hle hz₁_root
      have hcos_le : Real.cos (clusterRoots q d k₁).arg ≤ Real.cos (Real.pi / (q - 1 : ℝ)) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨(div_pos Real.pi_pos (by
            have : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq3; linarith)).le,
            harg_gt.le.trans (Complex.arg_le_pi _)⟩
          ⟨hz₁_arg_pos.le, Complex.arg_le_pi _⟩ harg_gt.le
      have hm1 := sq_radius_eq_of_isRoot hq1 hd.le hw
      have hm2 := sq_radius_eq_of_isRoot hq1 hd.le hz₁_root
      rw [← heq_arg] at hm1
      exact ((strictMonoOn_sq_radius_fn hq3 hcos_le).injOn
        (norm_nonneg w) (norm_nonneg _) (hm1.trans hm2.symm)).le
  · exact (norm_lt_of_arg_lt_of_isRoot hq hd hz₁_root hw hz₁_arg_pos.le hlt_arg
      (Complex.arg_le_pi w)).le

/-! ### Lemma 6: counterexample at `d = 3 / 2` and sharp repaired modulus lower bounds -/

/-- **Counterexample to the `d ≥ 1` branch of Lemma 6 (`2021-06-25.tex`, line 1278)**:
for `q = 2` and `d = 3 / 2 > 1`, `z = ((1 - √7) / 2 : ℝ)` is a root of `clusterCharPoly 2 (3 / 2)`
with `‖z‖ < ((3 / 2) / 2) ^ (1 / 2)`. -/
theorem lower_counterexample_q_two :
    let z : ℂ := (((1 - Real.sqrt 7) / 2 : ℝ) : ℂ)
    (clusterCharPoly 2 (3 / 2)).IsRoot z ∧ ‖z‖ < ((3 / 2 : ℝ) / 2) ^ (1 / (2 : ℝ)) := by
  intro z; have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7_gt1 : 1 < Real.sqrt 7 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by dsimp [z]; rw [isRoot_clusterCharPoly_ofReal_iff, isRoot_clusterCharPolyReal_iff]
             linear_combination (1 / 4 : ℝ) * hsq7, ?_⟩
  rw [show ‖z‖ = (Real.sqrt 7 - 1) / 2 by
    dsimp [z]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring,
    show ((3 / 2 : ℝ) / 2) ^ (1 / (2 : ℝ)) = Real.sqrt 3 / 2 by
      rw [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgt3 : (3 : ℝ) < 2 * Real.sqrt 3 := by
    have : (3 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by nlinarith [hsq3]
    nlinarith [Real.sqrt_nonneg 3]
  have : Real.sqrt 7 ^ 2 < (Real.sqrt 3 + 1) ^ 2 := by nlinarith [hsq7, hsq3, hgt3]
  nlinarith [Real.sqrt_nonneg 7, Real.sqrt_nonneg 3]

/-- **Lemma 6 (repaired `d ≤ 2` regime)**: for `q ≥ 2`, `0 < d ≤ 2`, and any complex root `z`
of `clusterCharPoly q d`, `(d / 2) ^ (1 / (q - 1)) ≤ ‖z‖`. -/
theorem norm_lower_bound_le_two {q : ℕ} (hq : 2 ≤ q) {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 2)
    {z : ℂ} (hz : (clusterCharPoly q d).IsRoot z) : (d / 2) ^ (1 / (q - 1 : ℝ)) ≤ ‖z‖ := by
  have hq1_pos : (0 : ℝ) < (q - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq; linarith
  rcases le_or_gt 1 ‖z‖ with hr1 | hr1
  · exact (Real.rpow_le_rpow (by positivity) (by linarith : d / 2 ≤ 1) (by positivity)).trans
      ((Real.one_rpow _).trans_le hr1)
  · have hmod := norm_pow_mul_norm_sub_one_of_isRoot (by omega) hd.le hz
    have htri : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z (1 : ℂ)
    have hd_le := hmod.symm.trans_le
      (mul_le_mul_of_nonneg_left (by linarith : ‖z - 1‖ ≤ 2) (pow_nonneg (norm_nonneg z) _))
    have hrpow := Real.rpow_le_rpow (by positivity) (by linarith : d / 2 ≤ ‖z‖ ^ (q - 1))
      (div_nonneg zero_le_one hq1_pos.le)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z),
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, mul_one_div_cancel hq1_pos.ne',
      Real.rpow_one] at hrpow

/-- **Lemma 6 (repaired `2 ≤ d` regime)**: for `q ≥ 2`, `2 ≤ d`, and any complex root `z`
of `clusterCharPoly q d`, `(d / 2) ^ (1 / q) ≤ ‖z‖`. -/
theorem norm_lower_bound_ge_two {q : ℕ} (hq : 2 ≤ q) {d : ℝ} (hd2 : 2 ≤ d)
    {z : ℂ} (hz : (clusterCharPoly q d).IsRoot z) : (d / 2) ^ (1 / (q : ℝ)) ≤ ‖z‖ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hmod := norm_pow_mul_norm_sub_one_of_isRoot (by omega) (by linarith) hz
  have htri : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z (1 : ℂ)
  have hr1 : 1 ≤ ‖z‖ := by
    by_contra hlt; push Not at hlt
    have hpow_lt1 : ‖z‖ ^ (q - 1) < 1 := pow_lt_one₀ (norm_nonneg z) hlt (by omega)
    have hd_lt2 : d < 2 := hmod.symm.trans_lt
      ((mul_le_mul_of_nonneg_left (by linarith : ‖z - 1‖ ≤ 2)
        (pow_nonneg (norm_nonneg z) _)).trans_lt (by linarith))
    linarith
  have hd_le : d ≤ 2 * ‖z‖ ^ q := by
    rw [show ‖z‖ ^ q = ‖z‖ ^ (q - 1) * ‖z‖ by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), pow_succ], ← hmod]
    exact (mul_le_mul_of_nonneg_left (by linarith : ‖z - 1‖ ≤ 2 * ‖z‖)
      (pow_nonneg (norm_nonneg z) _)).trans_eq (by ring)
  have hrpow := Real.rpow_le_rpow (by positivity) (by linarith : d / 2 ≤ ‖z‖ ^ q)
    (div_nonneg zero_le_one hq_pos.le)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel hq_pos.ne',
    Real.rpow_one] at hrpow

/-- **Lemma 6 (unconditional minimum form)**: for all `q ≥ 2`, `d > 0`, and any complex root
`z` of `clusterCharPoly q d`, `min ((d / 2) ^ (1 / (q - 1))) ((d / 2) ^ (1 / q)) ≤ ‖z‖`. -/
theorem norm_lower_bound_min {q : ℕ} (hq : 2 ≤ q) {d : ℝ} (hd : 0 < d)
    {z : ℂ} (hz : (clusterCharPoly q d).IsRoot z) :
    min ((d / 2) ^ (1 / (q - 1 : ℝ))) ((d / 2) ^ (1 / (q : ℝ))) ≤ ‖z‖ := by
  rcases le_or_gt d 2 with hd2 | hd2
  · exact (min_le_left _ _).trans (norm_lower_bound_le_two hq hd hd2 hz)
  · exact (min_le_right _ _).trans (norm_lower_bound_ge_two hq hd2.le hz)

/-! ### Lemma `cardano`: depressed cubic reduction and Cardano-Tartaglia root formulas -/

/-- **Lemma `cardano` (depressed cubic shift, `2021-06-25.tex`, lines 1325–1330)**. -/
theorem depressed_cubic_shift (a b c y : ℂ) :
    let p := b - a ^ 2 / 3; let q := 2 * (a / 3) ^ 3 - a * b / 3 + c
    (y - a / 3) ^ 3 + a * (y - a / 3) ^ 2 + b * (y - a / 3) + c = y ^ 3 + p * y + q := by
  intro p q; dsimp [p, q]; ring

/-- **Cardano–Tartaglia depressed cubic root theorem (`2021-06-25.tex`, lines 1331–1335)**. -/
theorem cardano_tartaglia_depressed {p q u v s : ℂ}
    (hu : u ^ 3 = -q / 2 - s) (hv : v ^ 3 = -q / 2 + s) (huv : u * v = -p / 3) :
    (u + v) ^ 3 + p * (u + v) + q = 0 := by linear_combination hu + hv + 3 * (u + v) * huv

/-- **Cardano–Tartaglia general cubic root theorem (`2021-06-25.tex`, lines 1324–1336)**. -/
theorem cardano_tartaglia_cubic {a b c u v s : ℂ}
    (hu : u ^ 3 = -(2 * (a / 3) ^ 3 - a * b / 3 + c) / 2 - s)
    (hv : v ^ 3 = -(2 * (a / 3) ^ 3 - a * b / 3 + c) / 2 + s)
    (huv : u * v = -(b - a ^ 2 / 3) / 3) :
    (u + v - a / 3) ^ 3 + a * (u + v - a / 3) ^ 2 + b * (u + v - a / 3) + c = 0 := by
  rw [depressed_cubic_shift a b c (u + v)]; exact cardano_tartaglia_depressed hu hv huv

/-- Odd, order-preserving signed real cube root `t ↦ sign(t) * |t| ^ (1 / 3)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def signedCbrt (t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ (1 / 3 : ℝ) else -((-t) ^ (1 / 3 : ℝ))
theorem signedCbrt_def (t : ℝ) :
    signedCbrt t = if 0 ≤ t then t ^ (1 / 3 : ℝ) else -((-t) ^ (1 / 3 : ℝ)) := rfl
@[simp] theorem signedCbrt_pow_three (t : ℝ) : (signedCbrt t) ^ 3 = t :=
  Real.signedCbrt_pow_three t
@[simp] theorem signedCbrt_cube (t : ℝ) : signedCbrt (t ^ 3) = t := Real.signedCbrt_cube t
/-- Multiplicativity of `signedCbrt` on `ℝ`. -/
theorem signedCbrt_mul (x y : ℝ) : signedCbrt (x * y) = signedCbrt x * signedCbrt y :=
  Real.signedCbrt_mul x y

/-- **Real Cardano root formula (`2021-06-25.tex`, lines 1324–1336)** via `signedCbrt`. -/
theorem cardano_real_root (a b c : ℝ)
    (hΔ : 0 ≤ ((2 * (a / 3) ^ 3 - a * b / 3 + c) / 2) ^ 2 + ((b - a ^ 2 / 3) / 3) ^ 3) :
    let p := b - a ^ 2 / 3; let q := 2 * (a / 3) ^ 3 - a * b / 3 + c
    let s := Real.sqrt ((q / 2) ^ 2 + (p / 3) ^ 3)
    let y := signedCbrt (-q / 2 - s) + signedCbrt (-q / 2 + s); let x := y - a / 3
    y ^ 3 + p * y + q = 0 ∧ x ^ 3 + a * x ^ 2 + b * x + c = 0 := by
  intro p q s y x
  set u := signedCbrt (-q / 2 - s); set v := signedCbrt (-q / 2 + s)
  have huv : u * v = -p / 3 := by
    dsimp [u, v]; rw [← signedCbrt_mul, show (-q / 2 - s) * (-q / 2 + s) = (-p / 3) ^ 3 by
      linear_combination -Real.sq_sqrt hΔ, signedCbrt_cube]
  have hy_eq : y ^ 3 + p * y + q = 0 := by
    change (u + v) ^ 3 + p * (u + v) + q = 0
    linear_combination signedCbrt_pow_three (-q / 2 - s) +
      signedCbrt_pow_three (-q / 2 + s) + 3 * (u + v) * huv
  exact ⟨hy_eq, (show x ^ 3 + a * x ^ 2 + b * x + c = y ^ 3 + p * y + q by
    dsimp [x, p, q]; ring).trans hy_eq⟩

/-! ### Lemma `cubgen`: minimization and two-sided bounds for homogeneous cubics -/

/-- Homogeneous cubic polynomial `e(x) = a * x ^ 3 + b * x ^ 2 - δ * x`. -/
@[expose, nolint defsWithUnderscore]
def homogeneousCubic (a b δ x : ℝ) : ℝ := a * x ^ 3 + b * x ^ 2 - δ * x
theorem homogeneousCubic_def (a b δ x : ℝ) :
    homogeneousCubic a b δ x = a * x ^ 3 + b * x ^ 2 - δ * x := rfl
@[simp] theorem homogeneousCubic_zero (a b δ : ℝ) : homogeneousCubic a b δ 0 = 0 := by
  simp [homogeneousCubic]
/-- Positive critical point `x_min = (√(b ^ 2 + 3 * a * δ) - b) / (3 * a)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def homogeneousCubicMin (a b δ : ℝ) : ℝ :=
  (Real.sqrt (b ^ 2 + 3 * a * δ) - b) / (3 * a)
theorem homogeneousCubicMin_def (a b δ : ℝ) :
    homogeneousCubicMin a b δ = (Real.sqrt (b ^ 2 + 3 * a * δ) - b) / (3 * a) := rfl

/-- Rationalized form `homogeneousCubicMin a b δ = δ / (√(b ^ 2 + 3 * a * δ) + b)`. -/
theorem homogeneousCubicMin_eq_div {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    homogeneousCubicMin a b δ = δ / (Real.sqrt (b ^ 2 + 3 * a * δ) + b) := by
  rw [homogeneousCubicMin_def]
  have hden2 : Real.sqrt (b ^ 2 + 3 * a * δ) + b ≠ 0 := by
    linarith [Real.sqrt_nonneg (b ^ 2 + 3 * a * δ)]
  rw [div_eq_div_iff (by positivity : 3 * a ≠ 0) hden2]
  linear_combination Real.sq_sqrt (by positivity : 0 ≤ b ^ 2 + 3 * a * δ)

/-- Positivity `0 < homogeneousCubicMin a b δ` for `a, b, δ > 0`. -/
theorem homogeneousCubicMin_pos {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    0 < homogeneousCubicMin a b δ := by
  rw [homogeneousCubicMin_eq_div ha hb hδ]
  exact div_pos hδ (by linarith [Real.sqrt_nonneg (b ^ 2 + 3 * a * δ)])

private lemma homogeneousCubicMin_crit {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    3 * a * (homogeneousCubicMin a b δ) ^ 2 + 2 * b * homogeneousCubicMin a b δ - δ = 0 := by
  set xm := homogeneousCubicMin a b δ
  have hxm : 3 * a * xm + b = Real.sqrt (b ^ 2 + 3 * a * δ) := by
    have : 3 * a * xm = Real.sqrt (b ^ 2 + 3 * a * δ) - b := by
      dsimp [xm, homogeneousCubicMin]; field_simp [ha.ne']
    linarith
  have hsq : (3 * a * xm + b) ^ 2 = b ^ 2 + 3 * a * δ := hxm ▸ Real.sq_sqrt (by positivity)
  exact (mul_eq_zero.mp (by linear_combination hsq :
    3 * a * (3 * a * xm ^ 2 + 2 * b * xm - δ) = 0)).resolve_left (by positivity)

/-- Algebraic decomposition `e(x) - e(x_min) = (x - x_min) ^ 2 * (a * (x + 2 * x_min) + b)`. -/
theorem homogeneousCubic_sub_min_eq {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (x : ℝ) :
    homogeneousCubic a b δ x - homogeneousCubic a b δ (homogeneousCubicMin a b δ) =
      (x - homogeneousCubicMin a b δ) ^ 2 * (a * (x + 2 * homogeneousCubicMin a b δ) + b) := by
  rw [homogeneousCubic_def, homogeneousCubic_def]
  linear_combination (x - homogeneousCubicMin a b δ) * homogeneousCubicMin_crit ha hb hδ

/-- Global minimization of `homogeneousCubic a b δ` on `[0, ∞)` at `homogeneousCubicMin a b δ`. -/
theorem homogeneousCubic_min_on_nonneg {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    {x : ℝ} (hx : 0 ≤ x) :
    homogeneousCubic a b δ (homogeneousCubicMin a b δ) ≤ homogeneousCubic a b δ x := by
  have hxm_pos := homogeneousCubicMin_pos ha hb hδ
  linarith [homogeneousCubic_sub_min_eq ha hb hδ x, mul_nonneg
    (sq_nonneg (x - homogeneousCubicMin a b δ))
    (show 0 ≤ a * (x + 2 * homogeneousCubicMin a b δ) + b by positivity)]

/-- Strict global minimization of `homogeneousCubic a b δ` on `[0, ∞)` for `x ≠ x_min`. -/
theorem homogeneousCubic_lt_on_nonneg_of_ne {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ homogeneousCubicMin a b δ) :
    homogeneousCubic a b δ (homogeneousCubicMin a b δ) < homogeneousCubic a b δ x := by
  have hxm_pos := homogeneousCubicMin_pos ha hb hδ
  have hpos := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (show 0 < a * (x + 2 * homogeneousCubicMin a b δ) + b by positivity)
  linarith [homogeneousCubic_sub_min_eq ha hb hδ x]

/-- **Lemma 8(a) (`2021-06-25.tex`, line 1358)**: two-sided bounds on `x_min`. -/
theorem homogeneousCubicMin_bounds {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    δ / (2 * Real.sqrt (b ^ 2 + 3 * a * δ)) ≤ homogeneousCubicMin a b δ ∧
      homogeneousCubicMin a b δ ≤ δ / (2 * b) := by
  rw [homogeneousCubicMin_eq_div ha hb hδ]
  have had : 0 < 3 * a * δ := by positivity
  have hb_lt_S : b < Real.sqrt (b ^ 2 + 3 * a * δ) := by
    simpa [Real.sqrt_sq hb.le] using Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
  exact ⟨div_le_div_of_nonneg_left hδ.le (by linarith) (by linarith),
    div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)⟩

/-- **Lemma 8(b) (`2021-06-25.tex`, lines 1359–1360)**: two-sided bounds on `e(x_min)`. -/
theorem homogeneousCubic_min_val_bounds {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    -(δ ^ 2 / (Real.sqrt (b ^ 2 + 3 * a * δ) + b)) ≤
        homogeneousCubic a b δ (homogeneousCubicMin a b δ) ∧
      homogeneousCubic a b δ (homogeneousCubicMin a b δ) ≤
        -(δ ^ 2 / (2 * (Real.sqrt (b ^ 2 + 3 * a * δ) + b))) := by
  set S := Real.sqrt (b ^ 2 + 3 * a * δ); set xm := homogeneousCubicMin a b δ
  have had : 0 < 3 * a * δ := by positivity
  have hb_lt_S : b < S := by
    simpa [S, Real.sqrt_sq hb.le] using Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
  have heval : homogeneousCubic a b δ xm = -xm ^ 2 * (2 * a * xm + b) := by
    rw [homogeneousCubic_def]; linear_combination xm * homogeneousCubicMin_crit ha hb hδ
  have hxm_div : xm = δ / (S + b) := homogeneousCubicMin_eq_div ha hb hδ
  rw [heval, show 2 * a * xm + b = (2 * S + b) / 3 by
    dsimp [xm, homogeneousCubicMin, S]; field_simp [ha.ne']; ring, hxm_div]
  have hSb_ne : S + b ≠ 0 := by linarith
  constructor
  · have hmul : (δ / (S + b)) ^ 2 * ((2 * S + b) / 3) ≤ (δ / (S + b)) ^ 2 * (S + b) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have hrhs : (δ / (S + b)) ^ 2 * (S + b) = δ ^ 2 / (S + b) := by field_simp [hSb_ne]
    linarith
  · have hmul : (δ / (S + b)) ^ 2 * ((S + b) / 2) ≤ (δ / (S + b)) ^ 2 * ((2 * S + b) / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have hlhs : (δ / (S + b)) ^ 2 * ((S + b) / 2) = δ ^ 2 / (2 * (S + b)) := by field_simp [hSb_ne]
    linarith

/-- **Exact closed form for the cubic minimum (`2021-06-25.tex`, Remark 3 at lines 425–436,
with corrected denominator `27 * a ^ 2`)**. -/
theorem homogeneousCubic_min_exact {a b δ : ℝ} (ha : 0 < a) (hrad : 0 ≤ b ^ 2 + 3 * a * δ) :
    homogeneousCubic a b δ (homogeneousCubicMin a b δ) =
      (2 * b ^ 3 + 9 * a * b * δ - 2 * (Real.sqrt (b ^ 2 + 3 * a * δ)) ^ 3) / (27 * a ^ 2) := by
  rw [homogeneousCubic_def, homogeneousCubicMin_def]
  set S := Real.sqrt (b ^ 2 + 3 * a * δ)
  apply mul_right_cancel₀ (show (27 * a ^ 2 : ℝ) ≠ 0 by positivity)
  have hlhs : (a * ((S - b) / (3 * a)) ^ 3 + b * ((S - b) / (3 * a)) ^ 2 -
      δ * ((S - b) / (3 * a))) * (27 * a ^ 2) =
      (S - b) ^ 3 + 3 * b * (S - b) ^ 2 - 9 * a * δ * (S - b) := by field_simp [ha.ne']; ring
  rw [hlhs, div_mul_cancel₀ _ (by positivity)]
  linear_combination 3 * S * Real.sq_sqrt hrad

end Papers.arxiv_2512_10085
