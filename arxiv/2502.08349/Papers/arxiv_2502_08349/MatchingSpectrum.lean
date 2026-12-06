module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Pascal Sedlmeier,
   "Stability of N-front and N-back solutions in the Barkley model", arXiv:2502.08349,
   https://arxiv.org/abs/2502.08349. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08349.ModelEquilibria

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Topology.Order.IntermediateValue

/-!
# Singular Matching Curves and Equilibria Hyperbolicity / Spectrum for the Barkley Model

This module formalizes in Lean with standard axioms Sections 3.1 (`(R9)`), 3.2 (`H_0`), and 3.3
(`H_1`) of Christian Kuehn and Pascal Sedlmeier, *"Stability of $N$-front and $N$-back solutions
in the Barkley model"*, `arXiv:2502.08349`:

1. **Singular matching curves**: `barkleyD0` and `barkleyMu0`, positivity, range bounds in
   $(-8/5, (3\sqrt{115} - 65)/66)$, front/back matching identities, $C^\infty$ smoothness on
   $(2/3, +\infty)$, and endpoint limits at $r \to (2/3)^+$ and $r \to +\infty$.
2. **Hypotheses $H_0$ and $H_1$**: Fréchet derivatives at points of $H_0$ (including `barkleyX1` and
   `barkleyX2`), stretched-coordinate eigenvalue rescaling, uniform hyperbolicity of `barkleyX1`
   and `barkleyX2` for small $\varepsilon > 0$, slow-eigenvalue limit $\lambda_2^\varepsilon \to 0$,
   simple real ordered spectrum $\lambda_1^\varepsilon < \lambda_2^\varepsilon < 0 <
   \lambda_3^\varepsilon$ with $-\lambda_2^\varepsilon < \lambda_3^\varepsilon$, and $(2, 1)$
   stable/unstable generalized eigenspace dimensions.

## Main declarations

* `Papers.arxiv_2502_08349.barkleyD0`, `Papers.arxiv_2502_08349.barkleyMu0`,
  `Papers.arxiv_2502_08349.barkleyD0_pos`, `Papers.arxiv_2502_08349.barkleyMu0_mem_Ioo`,
  `Papers.arxiv_2502_08349.contDiffOn_barkleyD0_and_barkleyMu0`,
  `Papers.arxiv_2502_08349.tendsto_barkleyD0_and_barkleyMu0`.
* `Papers.arxiv_2502_08349.barkleyODEJac`,
  `Papers.arxiv_2502_08349.hasFDerivAt_barkleyODEVecField_of_mem_barkleyH0`,
  `Papers.arxiv_2502_08349.fderiv_barkleyRescaledVecField`,
  `Papers.arxiv_2502_08349.mem_complexifiedSpectrum_barkleyRescaledVecField_iff`.
* `Papers.arxiv_2502_08349.barkleyLambda1`, `Papers.arxiv_2502_08349.barkleyLambda2`,
  `Papers.arxiv_2502_08349.barkleyLambda3`,
  `Papers.arxiv_2502_08349.barkley_equilibria_hyperbolic`,
  `Papers.arxiv_2502_08349.tendsto_barkleyLambda2_nhdsGT_zero`,
  `Papers.arxiv_2502_08349.barkley_equilibria_spectrum`.

## Source correspondence

* Section 3.1 (`\label{summary results EKR22}`), `(R9)`: `barkleyD0`, `barkleyMu0`,
  `barkleyD0_pos`, `barkleyMu0_matching_identities`, `barkleyMu0_mem_Ioo`,
  `contDiffOn_barkleyD0_and_barkleyMu0`, `tendsto_barkleyD0_and_barkleyMu0`.
* Section 3.2 (`\label{Section2.1}`), Theorem 3.1 (`\label{hyperbolicity}`), Eqs.
  `\eqref{rescaled}`, `\eqref{rescaling relation}`: `fderiv_barkleyRescaledVecField`,
  `mem_complexifiedSpectrum_barkleyRescaledVecField_iff`, `barkley_equilibria_hyperbolic`,
  `tendsto_barkleyLambda2_nhdsGT_zero`.
* Section 3.3 (`\label{Hypothesis1}`), Corollary 3.2 (`\label{Corcondspec}`):
  `barkley_equilibria_spectrum`.

## Formalization notes

None for the matching curves and spectral hyperbolicity results formalized in this file.
-/

@[expose] public section

namespace Papers.arxiv_2502_08349

open Filter Matrix Polynomial Set
open scoped Topology

/-! ### 3. Singular Heteroclinic Matching Curves $D_0(r)$ and $\mu_0(r)$ -/

/-- Singular diffusion matching curve
$D_0(r) = \frac{2 (2 - u_b(r))^2}{(r + 1/10) ((q_{f,+} - 2 q_{f,-}) + (q_{b,+} - 2 q_{b,-}))^2}$. -/
noncomputable def barkleyD0 (r : ℝ) : ℝ :=
  2 * (2 - barkleyUb r) ^ 2 /
    ((r + 1 / 10) *
      ((barkleyQfPlus r - 2 * barkleyQfMinus r) +
        (barkleyQbPlus r - 2 * barkleyQbMinus r)) ^ 2)

theorem barkleyD0_def (r : ℝ) :
    barkleyD0 r =
      2 * (2 - barkleyUb r) ^ 2 /
        ((r + 1 / 10) *
          ((barkleyQfPlus r - 2 * barkleyQfMinus r) +
            (barkleyQbPlus r - 2 * barkleyQbMinus r)) ^ 2) := rfl

/-- Singular wave-speed matching curve
$\mu_0(r) = -2 + \frac{1}{2} \sqrt{2 D_0(r) (r + 1/10)} (q_{f,+}(r) - 2 q_{f,-}(r))$. -/
noncomputable def barkleyMu0 (r : ℝ) : ℝ :=
  -2 + (1 / 2) * Real.sqrt (2 * barkleyD0 r * (r + 1 / 10)) *
    (barkleyQfPlus r - 2 * barkleyQfMinus r)

theorem barkleyMu0_def (r : ℝ) :
    barkleyMu0 r =
      -2 + (1 / 2) * Real.sqrt (2 * barkleyD0 r * (r + 1 / 10)) *
        (barkleyQfPlus r - 2 * barkleyQfMinus r) := rfl

private noncomputable def qfDiff (r : ℝ) : ℝ := barkleyQfPlus r - 2 * barkleyQfMinus r
private noncomputable def qbDiff (r : ℝ) : ℝ := barkleyQbPlus r - 2 * barkleyQbMinus r

private lemma qfDiff_eq (r : ℝ) : qfDiff r = 3 * Real.sqrt (r / (r + 1 / 10)) - 1 := by
  rw [qfDiff, barkleyQfPlus_def, barkleyQfMinus_def]; ring

private lemma qbDiff_eq {r : ℝ} (hr : 2 / 3 < r) :
    qbDiff r = (14 - 11 * barkleyUb r) / (2 * (barkleyUb r - 1)) := by
  have hu := barkleyUb_mem_Ioo hr
  have hsub := barkleyQbPlus_sub_one_eq hr
  have hs : Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10)) = barkleyQbPlus r - 1 := by
    rw [barkleyQbPlus_def]; ring
  have h3 : qbDiff r = 3 * (barkleyQbPlus r - 1) - 1 := by
    rw [qbDiff, barkleyQbPlus_def, barkleyQbMinus_def, hs]; ring
  rw [h3, hsub]
  have hu1 : barkleyUb r - 1 ≠ 0 := by linarith [hu.1]
  field_simp [hu1]; ring

/-- For $r > 2/3$, $(q_{f,+}(r) - 2 q_{f,-}(r)) + (q_{b,+}(r) - 2 q_{b,-}(r)) > 0$ and
$D_0(r) > 0$. -/
theorem barkleyD0_pos {r : ℝ} (hr : 2 / 3 < r) :
    0 < (barkleyQfPlus r - 2 * barkleyQfMinus r) + (barkleyQbPlus r - 2 * barkleyQbMinus r) ∧
      0 < barkleyD0 r := by
  have hu := barkleyUb_mem_Ioo hr
  have hgt : (4 / 9 : ℝ) < r / (r + 1 / 10) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hsf : 2 / 3 < Real.sqrt (r / (r + 1 / 10)) := by
    have := Real.sqrt_lt_sqrt (by norm_num) hgt
    have h49 : Real.sqrt (4 / 9 : ℝ) = 2 / 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num
    linarith
  have hqf_gt : 1 < qfDiff r := by rw [qfDiff_eq]; linarith
  have hqb_gt : -1 < qbDiff r := by
    have : 0 < Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10)) :=
      Real.sqrt_pos.mpr (div_pos (barkleyUb_shift_pos hr) (by linarith))
    have h3 : qbDiff r = 3 * Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10)) - 1 := by
      rw [qbDiff, barkleyQbPlus_def, barkleyQbMinus_def]; ring
    linarith
  have hsum : 0 < qfDiff r + qbDiff r := by linarith
  refine ⟨hsum, ?_⟩
  rw [barkleyD0_def]
  change 0 < 2 * (2 - barkleyUb r) ^ 2 / ((r + 1 / 10) * (qfDiff r + qbDiff r) ^ 2)
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith [hu.2])))
    (mul_pos (by linarith) (sq_pos_of_pos hsum))

private lemma sqrt_two_mul_barkleyD0 {r : ℝ} (hr : 2 / 3 < r) :
    Real.sqrt (2 * barkleyD0 r * (r + 1 / 10)) =
      2 * (2 - barkleyUb r) / (qfDiff r + qbDiff r) := by
  have hu := barkleyUb_mem_Ioo hr
  have hsum := (barkleyD0_pos hr).1
  have hsq : 2 * barkleyD0 r * (r + 1 / 10) =
      (2 * (2 - barkleyUb r) / (qfDiff r + qbDiff r)) ^ 2 := by
    rw [barkleyD0_def]
    change 2 * (2 * (2 - barkleyUb r) ^ 2 / ((r + 1 / 10) * (qfDiff r + qbDiff r) ^ 2)) *
      (r + 1 / 10) = _
    have hr10 : r + 1 / 10 ≠ 0 := by linarith
    field_simp [hr10, hsum.ne']
  rw [hsq]
  exact Real.sqrt_sq (div_nonneg (by linarith [hu.2]) hsum.le)

private lemma barkleyMu0_eq_ratio {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMu0 r = (-2 * qbDiff r - barkleyUb r * qfDiff r) / (qfDiff r + qbDiff r) := by
  have hsum := (barkleyD0_pos hr).1
  rw [barkleyMu0_def, sqrt_two_mul_barkleyD0 hr]
  change -2 + 1 / 2 * (2 * (2 - barkleyUb r) / (qfDiff r + qbDiff r)) * qfDiff r = _
  have hne : qfDiff r + qbDiff r ≠ 0 := hsum.ne'
  field_simp [hne]; ring

/-- Singular front/back matching identities for $2 + \mu_0(r)$ and $u_b(r) + \mu_0(r)$ at
$r > 2/3$. -/
theorem barkleyMu0_matching_identities {r : ℝ} (hr : 2 / 3 < r) :
    2 + barkleyMu0 r =
      (1 / 2) * Real.sqrt (2 * barkleyD0 r * (r + 1 / 10)) *
        (barkleyQfPlus r - 2 * barkleyQfMinus r) ∧
    barkleyUb r + barkleyMu0 r =
      -(1 / 2) * Real.sqrt (2 * barkleyD0 r * (r + 1 / 10)) *
        (barkleyQbPlus r - 2 * barkleyQbMinus r) := by
  refine ⟨by rw [barkleyMu0_def]; ring, ?_⟩
  have hsum := (barkleyD0_pos hr).1
  rw [barkleyMu0_eq_ratio hr, sqrt_two_mul_barkleyD0 hr]
  change barkleyUb r + (-2 * qbDiff r - barkleyUb r * qfDiff r) / (qfDiff r + qbDiff r) =
    -(1 / 2) * (2 * (2 - barkleyUb r) / (qfDiff r + qbDiff r)) * qbDiff r
  have hne : qfDiff r + qbDiff r ≠ 0 := hsum.ne'
  field_simp [hne]; ring

/-- **Range bounds on $\mu_0(r)$.** For every $r > 2/3$,
$\mu_0(r) \in \big(-\frac{8}{5}, \frac{3\sqrt{115} - 65}{66}\big)$. -/
theorem barkleyMu0_mem_Ioo {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMu0 r ∈ Ioo (-8 / 5) ((3 * Real.sqrt 115 - 65) / 66) := by
  set u := barkleyUb r
  have hu := barkleyUb_mem_Ioo hr
  have hsum : 0 < qfDiff r + qbDiff r := (barkleyD0_pos hr).1
  rw [mem_Ioo, barkleyMu0_eq_ratio hr]
  constructor
  · rw [lt_div_iff₀ hsum]
    have hsf_sq : (Real.sqrt (r / (r + 1 / 10))) ^ 2 =
        (4 * (u - 1) ^ 2 * (21 - 10 * u) - (5 * u - 6) * (2 - u)) /
          (4 * (u - 1) ^ 2 * (21 - 10 * u)) := by
      rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
      have hru := barkleyRFromU_barkleyUb hr
      rw [barkleyRFromU_def, div_eq_iff (by nlinarith [hu.1, hu.2])] at hru
      have hr10_eq : (r + 1 / 10) * ((5 * u - 6) * (2 - u)) =
          (2 / 5) * (u - 1) ^ 2 * (21 - 10 * u) := by linear_combination -hru
      have hr_eq : r * ((5 * u - 6) * (2 - u)) =
          (2 / 5) * (u - 1) ^ 2 * (21 - 10 * u) - (1 / 10) * ((5 * u - 6) * (2 - u)) := by
        linarith [hr10_eq]
      rw [div_eq_div_iff (by linarith) (by nlinarith [hu.1, hu.2])]
      have hmul : (r * (4 * (u - 1) ^ 2 * (21 - 10 * u)) -
          (4 * (u - 1) ^ 2 * (21 - 10 * u) - (5 * u - 6) * (2 - u)) * (r + 1 / 10)) *
          ((5 * u - 6) * (2 - u)) = 0 := by
        linear_combination (4 * (u - 1) ^ 2 * (21 - 10 * u)) * hr_eq -
          (4 * (u - 1) ^ 2 * (21 - 10 * u) - (5 * u - 6) * (2 - u)) * hr10_eq
      have hsub := mul_right_cancel₀ (by nlinarith [hu.1, hu.2] : (5 * u - 6) * (2 - u) ≠ 0)
        (hmul.trans (zero_mul ((5 * u - 6) * (2 - u))).symm)
      linarith
    set t := 5 * u - 6
    have ht0 : 0 < t := by dsimp [t]; linarith [hu.1]
    have ht23 : t < 2 / 3 := by dsimp [t]; linarith [hu.2]
    have hpoly : 0 < 4 * (u - 1) ^ 2 * (21 - 10 * u) *
        ((3 * (8 - 5 * u) * (u - 1) * Real.sqrt (r / (r + 1 / 10))) ^ 2 -
          (-5 * u ^ 2 + 2 * u + 6) ^ 2) := by
      have hden : 4 * (u - 1) ^ 2 * (21 - 10 * u) ≠ 0 := by nlinarith [hu.1, hu.2]
      have hid : 4 * (u - 1) ^ 2 * (21 - 10 * u) *
          (9 * (8 - 5 * u) ^ 2 * (u - 1) ^ 2 *
              ((4 * (u - 1) ^ 2 * (21 - 10 * u) - (5 * u - 6) * (2 - u)) /
                (4 * (u - 1) ^ 2 * (21 - 10 * u))) -
            (-5 * u ^ 2 + 2 * u + 6) ^ 2) =
          (u - 1) ^ 2 *
            (9 * (8 - 5 * u) ^ 2 * (4 * (u - 1) ^ 2 * (21 - 10 * u) - (5 * u - 6) * (2 - u)) -
              4 * (21 - 10 * u) * (5 * u ^ 2 - 2 * u - 6) ^ 2) := by
        set D_u := 4 * (u - 1) ^ 2 * (21 - 10 * u)
        set N_u := D_u - (5 * u - 6) * (2 - u)
        calc D_u * (9 * (8 - 5 * u) ^ 2 * (u - 1) ^ 2 * (N_u / D_u) - (-5 * u ^ 2 + 2 * u + 6) ^ 2)
            = 9 * (8 - 5 * u) ^ 2 * (u - 1) ^ 2 * (D_u * (N_u / D_u)) -
                D_u * (-5 * u ^ 2 + 2 * u + 6) ^ 2 := by ring
          _ = 9 * (8 - 5 * u) ^ 2 * (u - 1) ^ 2 * N_u -
                D_u * (-5 * u ^ 2 + 2 * u + 6) ^ 2 := by rw [mul_div_cancel₀ _ hden]
          _ = _ := by dsimp [D_u, N_u]; ring
      have hid2 : 9 * (8 - 5 * u) ^ 2 * (4 * (u - 1) ^ 2 * (21 - 10 * u) - (5 * u - 6) * (2 - u)) -
          4 * (21 - 10 * u) * (5 * u ^ 2 - 2 * u - 6) ^ 2 =
          (t / 25) * (4896 - 4488 * t - 808 * t ^ 2 + t ^ 3 * (637 - 64 * t)) := by
        dsimp [t]; ring
      have hexp : (3 * (8 - 5 * u) * (u - 1) * Real.sqrt (r / (r + 1 / 10))) ^ 2 =
          9 * (8 - 5 * u) ^ 2 * (u - 1) ^ 2 * (Real.sqrt (r / (r + 1 / 10))) ^ 2 := by ring
      rw [hexp, hsf_sq, hid, hid2]
      have ht_sq : t ^ 2 < 4 / 9 := by nlinarith
      have ht_cub : 0 ≤ t ^ 3 * (637 - 64 * t) :=
        mul_nonneg (pow_nonneg ht0.le 3) (by linarith)
      have hfac : 0 < 4896 - 4488 * t - 808 * t ^ 2 + t ^ 3 * (637 - 64 * t) := by linarith
      have hu1_sq : 0 < (u - 1) ^ 2 := sq_pos_of_pos (by linarith [hu.1])
      positivity
    have hdiff_sq : (-5 * u ^ 2 + 2 * u + 6) ^ 2 <
        (3 * (8 - 5 * u) * (u - 1) * Real.sqrt (r / (r + 1 / 10))) ^ 2 := by
      have : 0 < 4 * (u - 1) ^ 2 * (21 - 10 * u) := by nlinarith [hu.1, hu.2]
      nlinarith
    have hpos_rhs : 0 < 3 * (8 - 5 * u) * (u - 1) * Real.sqrt (r / (r + 1 / 10)) :=
      mul_pos (by nlinarith [hu.1, hu.2]) (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)))
    have hlt_lin : -5 * u ^ 2 + 2 * u + 6 <
        3 * (8 - 5 * u) * (u - 1) * Real.sqrt (r / (r + 1 / 10)) := by nlinarith
    rw [qfDiff_eq, qbDiff_eq hr]
    have hu1 : 0 < 2 * (u - 1) := by linarith [hu.1]
    have : 0 < ((-2 * ((14 - 11 * u) / (2 * (u - 1))) -
        u * (3 * Real.sqrt (r / (r + 1 / 10)) - 1)) -
        (-8 / 5) * ((3 * Real.sqrt (r / (r + 1 / 10)) - 1) +
          (14 - 11 * u) / (2 * (u - 1)))) * (5 * (u - 1)) := by
      have hid2 : ((-2 * ((14 - 11 * u) / (2 * (u - 1))) -
          u * (3 * Real.sqrt (r / (r + 1 / 10)) - 1)) -
          (-8 / 5) * ((3 * Real.sqrt (r / (r + 1 / 10)) - 1) +
            (14 - 11 * u) / (2 * (u - 1)))) * (5 * (u - 1)) =
          3 * (8 - 5 * u) * (u - 1) * Real.sqrt (r / (r + 1 / 10)) -
            (-5 * u ^ 2 + 2 * u + 6) := by
        have hne : u - 1 ≠ 0 := by linarith [hu.1]
        field_simp [hne]; ring
      linarith
    nlinarith [hu.1]
  · rw [div_lt_iff₀ hsum]
    set μt := (3 * Real.sqrt 115 - 65) / 66
    set A₀ := 6 * Real.sqrt 115 / 23 - 1
    have hs115 : (Real.sqrt 115) ^ 2 = 115 := Real.sq_sqrt (by norm_num)
    have hs_gt10 : (10 : ℝ) < Real.sqrt 115 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs_lt11 : Real.sqrt 115 < 11 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hid_top : (μt + 4 / 3) * A₀ = μt + 2 := by
      dsimp [μt, A₀]; linear_combination (3 / 253 : ℝ) * hs115
    have hsf_gt : 2 * Real.sqrt 115 / 23 < Real.sqrt (r / (r + 1 / 10)) := by
      have hsq23 : (2 * Real.sqrt 115 / 23) ^ 2 = 20 / 23 := by
        linear_combination (4 / 529 : ℝ) * hs115
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt 115 / 23), hsq23]
      exact Real.sqrt_lt_sqrt (by norm_num) (by rw [lt_div_iff₀ (by linarith)]; linarith)
    have hA_gt : A₀ < qfDiff r := by rw [qfDiff_eq]; dsimp [A₀]; linarith
    have hB_gt : (9 / 2) * (4 - 3 * u) - 1 < qbDiff r := by
      rw [qbDiff_eq hr]
      have hu1_pos : 0 < 2 * (u - 1) := by linarith [hu.1]
      have hdiff : (14 - 11 * u) / (2 * (u - 1)) - ((9 / 2) * (4 - 3 * u) - 1) =
          3 * (4 - 3 * u) * (4 - 3 * u) / (2 * (u - 1)) := by
        have hne : u - 1 ≠ 0 := by linarith [hu.1]
        field_simp [hne]; ring
      linarith [div_pos (by nlinarith [hu.2] : 0 < 3 * (4 - 3 * u) * (4 - 3 * u)) hu1_pos]
    have hμu_pos : 0 < μt + u := by dsimp [μt]; linarith [hu.1, hs_gt10]
    have hμ2_pos : 0 < μt + 2 := by dsimp [μt]; linarith [hs_gt10]
    have h1 : (μt + u) * A₀ < (μt + u) * qfDiff r := mul_lt_mul_of_pos_left hA_gt hμu_pos
    have h2 : (μt + 2) * ((9 / 2) * (4 - 3 * u) - 1) < (μt + 2) * qbDiff r :=
      mul_lt_mul_of_pos_left hB_gt hμ2_pos
    have hbase : 0 < (μt + u) * A₀ + (μt + 2) * ((9 / 2) * (4 - 3 * u) - 1) := by
      have hrew : (μt + u) * A₀ + (μt + 2) * ((9 / 2) * (4 - 3 * u) - 1) =
          (4 - 3 * u) * ((9 / 2) * (μt + 2) - A₀ / 3) := by linear_combination hid_top
      rw [hrew]
      exact mul_pos (by linarith [hu.2]) (by dsimp [μt, A₀]; linarith [hs_gt10, hs_lt11])
    linarith

/-- Both `barkleyD0` and `barkleyMu0` are $C^\infty$-smooth on $(2/3, +\infty)$. -/
theorem contDiffOn_barkleyD0_and_barkleyMu0 :
    ContDiffOn ℝ ⊤ barkleyD0 (Ioi (2 / 3)) ∧ ContDiffOn ℝ ⊤ barkleyMu0 (Ioi (2 / 3)) := by
  have hD0_at : ∀ r > 2 / 3, ContDiffAt ℝ ⊤ barkleyD0 r := fun r hr ↦ by
    have hub := contDiffAt_barkleyUb hr
    have hpos := barkleyUb_shift_pos hr
    have hsum := (barkleyD0_pos hr).1
    have hr_pos : 0 < r := by linarith
    have hr10_ne : r + 1 / 10 ≠ 0 := by linarith
    have hqf_arg : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ x / (x + 1 / 10)) r :=
      contDiffAt_id.div (contDiffAt_id.add contDiffAt_const) hr10_ne
    have hsf : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ Real.sqrt (x / (x + 1 / 10))) r :=
      hqf_arg.sqrt (div_pos hr_pos (by linarith)).ne'
    have hqb_arg : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ (x + barkleyUb x - 2) / (x + 1 / 10)) r :=
      ((contDiffAt_id.add hub).sub contDiffAt_const).div
        (contDiffAt_id.add contDiffAt_const) hr10_ne
    have hsb : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ Real.sqrt ((x + barkleyUb x - 2) / (x + 1 / 10))) r :=
      hqb_arg.sqrt (div_pos hpos (by linarith)).ne'
    have hqfP : ContDiffAt ℝ ⊤ barkleyQfPlus r := contDiffAt_const.add hsf
    have hqfM : ContDiffAt ℝ ⊤ barkleyQfMinus r := contDiffAt_const.sub hsf
    have hqbP : ContDiffAt ℝ ⊤ barkleyQbPlus r := contDiffAt_const.add hsb
    have hqbM : ContDiffAt ℝ ⊤ barkleyQbMinus r := contDiffAt_const.sub hsb
    have hnum : ContDiffAt ℝ ⊤ (fun x ↦ 2 * (2 - barkleyUb x) ^ 2) r :=
      contDiffAt_const.mul ((contDiffAt_const.sub hub).pow 2)
    have hden : ContDiffAt ℝ ⊤ (fun x ↦ (x + 1 / 10) *
        ((barkleyQfPlus x - 2 * barkleyQfMinus x) +
          (barkleyQbPlus x - 2 * barkleyQbMinus x)) ^ 2) r :=
      (contDiffAt_id.add contDiffAt_const).mul
        (((hqfP.sub (contDiffAt_const.mul hqfM)).add
          (hqbP.sub (contDiffAt_const.mul hqbM))).pow 2)
    exact hnum.div hden (mul_pos (by linarith) (sq_pos_of_pos hsum)).ne'
  refine ⟨fun r hr ↦ (hD0_at r hr).contDiffWithinAt, fun r hr ↦ ?_⟩
  have hD := hD0_at r hr
  have hD_pos := (barkleyD0_pos hr).2
  have hmem : (2 / 3 : ℝ) < r := hr
  have hr_pos : 0 < r := by linarith
  have hr10_pos : 0 < r + 1 / 10 := by linarith
  have hsf : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ Real.sqrt (x / (x + 1 / 10))) r :=
    (contDiffAt_id.div (contDiffAt_id.add contDiffAt_const) hr10_pos.ne').sqrt
      (div_pos hr_pos hr10_pos).ne'
  have hrad : ContDiffAt ℝ ⊤ (fun x ↦ Real.sqrt (2 * barkleyD0 x * (x + 1 / 10))) r :=
    ((contDiffAt_const.mul hD).mul (contDiffAt_id.add contDiffAt_const)).sqrt
      (mul_pos (mul_pos two_pos hD_pos) hr10_pos).ne'
  have hqf_diff : ContDiffAt ℝ ⊤ (fun x ↦ barkleyQfPlus x - 2 * barkleyQfMinus x) r :=
    (contDiffAt_const.add hsf).sub (contDiffAt_const.mul (contDiffAt_const.sub hsf))
  exact (contDiffAt_const.add ((contDiffAt_const.mul hrad).mul hqf_diff)).contDiffWithinAt

/-- **Endpoint asymptotics of $\mu_0(r)$ and $D_0(r)$.**
$\lim_{r \to (2/3)^+} \mu_0(r) = \frac{3\sqrt{115} - 65}{66}$,
$\lim_{r \to +\infty} \mu_0(r) = -\frac{8}{5}$,
$\lim_{r \to (2/3)^+} D_0(r) = \frac{10}{363}(34 + 3\sqrt{115})$, and
$\lim_{r \to +\infty} D_0(r) = 0$. -/
theorem tendsto_barkleyD0_and_barkleyMu0 :
    Tendsto barkleyMu0 (𝓝[>] (2 / 3)) (𝓝 ((3 * Real.sqrt 115 - 65) / 66)) ∧
    Tendsto barkleyMu0 atTop (𝓝 (-8 / 5)) ∧
    Tendsto barkleyD0 (𝓝[>] (2 / 3)) (𝓝 ((10 / 363) * (34 + 3 * Real.sqrt 115))) ∧
    Tendsto barkleyD0 atTop (𝓝 0) := by
  have hs115 : (Real.sqrt 115) ^ 2 = 115 := Real.sq_sqrt (by norm_num)
  have hs_gt10 : (10 : ℝ) < Real.sqrt 115 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hqf_gt : Tendsto qfDiff (𝓝[>] (2 / 3)) (𝓝 (6 * Real.sqrt 115 / 23 - 1)) := by
    have harg : Tendsto (fun r : ℝ ↦ r / (r + 1 / 10)) (𝓝[>] (2 / 3)) (𝓝 (20 / 23)) := by
      have hc : ContinuousAt (fun r : ℝ ↦ r / (r + 1 / 10)) (2 / 3) := by
        fun_prop (disch := norm_num)
      have hval : (2 / 3 : ℝ) / (2 / 3 + 1 / 10) = 20 / 23 := by norm_num
      simpa only [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsq : Real.sqrt (20 / 23 : ℝ) = 2 * Real.sqrt 115 / 23 := by
      have : (20 / 23 : ℝ) = (2 * Real.sqrt 115 / 23) ^ 2 := by
        linear_combination -(4 / 529 : ℝ) * hs115
      rw [this, Real.sqrt_sq (by positivity)]
    have ht := (((Real.continuous_sqrt.tendsto _).comp harg).const_mul 3).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [hsq, show 3 * (2 * Real.sqrt 115 / 23) - 1 = 6 * Real.sqrt 115 / 23 - 1 by ring] at ht
    refine ht.congr' (Eventually.of_forall fun r ↦ ?_)
    dsimp; rw [← qfDiff_eq]
  have hqb_gt : Tendsto qbDiff (𝓝[>] (2 / 3)) (𝓝 (-1)) := by
    have harg : Tendsto (fun r : ℝ ↦ (r + barkleyUb r - 2) / (r + 1 / 10))
        (𝓝[>] (2 / 3)) (𝓝 0) := by
      have hnum : Tendsto (fun r : ℝ ↦ r + barkleyUb r - 2) (𝓝[>] (2 / 3))
          (𝓝 (2 / 3 + 4 / 3 - 2)) :=
        ((continuous_id.tendsto _ |>.mono_left nhdsWithin_le_nhds).add
          tendsto_barkleyUb_nhdsGT).sub tendsto_const_nhds
      have hden : Tendsto (fun r : ℝ ↦ r + 1 / 10) (𝓝[>] (2 / 3)) (𝓝 (2 / 3 + 1 / 10)) :=
        (continuous_id.add continuous_const).tendsto _ |>.mono_left nhdsWithin_le_nhds
      have hdiv := hnum.div hden (by norm_num)
      have hz : (2 / 3 + 4 / 3 - 2) / ((2 / 3 : ℝ) + 1 / 10) = 0 := by norm_num
      rwa [hz] at hdiv
    have ht := (((Real.continuous_sqrt.tendsto 0).comp harg).const_mul 3).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [Real.sqrt_zero, mul_zero, zero_sub] at ht
    refine ht.congr' (Eventually.of_forall fun r ↦ ?_)
    dsimp; rw [qbDiff, barkleyQbPlus_def, barkleyQbMinus_def]; ring
  have hsum_ne : (6 * Real.sqrt 115 / 23 - 1) + (-1) ≠ 0 := by linarith [hs_gt10]
  have hMu_gt : Tendsto barkleyMu0 (𝓝[>] (2 / 3)) (𝓝 ((3 * Real.sqrt 115 - 65) / 66)) := by
    have hrat : Tendsto (fun r ↦ (-2 * qbDiff r - barkleyUb r * qfDiff r) /
        (qfDiff r + qbDiff r)) (𝓝[>] (2 / 3))
        (𝓝 ((-2 * (-1) - (4 / 3) * (6 * Real.sqrt 115 / 23 - 1)) /
          ((6 * Real.sqrt 115 / 23 - 1) + (-1)))) :=
      (((tendsto_const_nhds.mul hqb_gt).sub
        (tendsto_barkleyUb_nhdsGT.mul hqf_gt)).div (hqf_gt.add hqb_gt) hsum_ne)
    have hval : (-2 * (-1) - (4 / 3) * (6 * Real.sqrt 115 / 23 - 1)) /
        ((6 * Real.sqrt 115 / 23 - 1) + (-1)) = (3 * Real.sqrt 115 - 65) / 66 := by
      rw [div_eq_div_iff hsum_ne (by norm_num)]
      have hlin : (-2 * (-1) - (4 / 3) * (6 * Real.sqrt 115 / 23 - 1)) * 66 -
          (3 * Real.sqrt 115 - 65) * ((6 * Real.sqrt 115 / 23 - 1) + (-1)) =
          -(18 / 23) * ((Real.sqrt 115) ^ 2 - 115) := by ring
      rw [hs115] at hlin; linarith
    rw [hval] at hrat
    refine hrat.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using (barkleyMu0_eq_ratio hr).symm
  have hD0_gt : Tendsto barkleyD0 (𝓝[>] (2 / 3))
      (𝓝 ((10 / 363) * (34 + 3 * Real.sqrt 115))) := by
    have hden_ne : ((2 / 3 : ℝ) + 1 / 10) * ((6 * Real.sqrt 115 / 23 - 1) + (-1)) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hsum_ne)
    have ht : Tendsto barkleyD0 (𝓝[>] (2 / 3))
        (𝓝 (2 * (2 - (4 / 3 : ℝ)) ^ 2 /
          (((2 / 3 : ℝ) + 1 / 10) * ((6 * Real.sqrt 115 / 23 - 1) + (-1)) ^ 2))) := by
      have hn : Tendsto (fun r ↦ 2 * (2 - barkleyUb r) ^ 2) (𝓝[>] (2 / 3))
          (𝓝 (2 * (2 - (4 / 3 : ℝ)) ^ 2)) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.sub tendsto_barkleyUb_nhdsGT).pow 2)
      have hd : Tendsto (fun r ↦ (r + 1 / 10) * (qfDiff r + qbDiff r) ^ 2) (𝓝[>] (2 / 3))
          (𝓝 (((2 / 3 : ℝ) + 1 / 10) * ((6 * Real.sqrt 115 / 23 - 1) + (-1)) ^ 2)) :=
        ((continuous_id.add continuous_const).tendsto _ |>.mono_left nhdsWithin_le_nhds).mul
          ((hqf_gt.add hqb_gt).pow 2)
      refine (hn.div hd hden_ne).congr' (Eventually.of_forall fun r ↦ ?_)
      rw [barkleyD0_def]
      change 2 * (2 - barkleyUb r) ^ 2 / ((r + 1 / 10) * (qfDiff r + qbDiff r) ^ 2) =
        2 * (2 - barkleyUb r) ^ 2 / ((r + 1 / 10) * (qfDiff r + qbDiff r) ^ 2)
      rfl
    have hval : 2 * (2 - (4 / 3 : ℝ)) ^ 2 /
        (((2 / 3 : ℝ) + 1 / 10) * ((6 * Real.sqrt 115 / 23 - 1) + (-1)) ^ 2) =
        (10 / 363) * (34 + 3 * Real.sqrt 115) := by
      rw [div_eq_iff hden_ne]
      have hden_val : ((2 / 3 : ℝ) + 1 / 10) * ((6 * Real.sqrt 115 / 23 - 1) + (-1)) ^ 2 =
          4 / 15 * (34 - 3 * Real.sqrt 115) := by
        have : (6 / 5 : ℝ) * ((Real.sqrt 115) ^ 2 - 115) = 0 := by rw [hs115]; ring
        linarith
      rw [hden_val]
      have hsq : (10 / 363 : ℝ) * (34 + 3 * Real.sqrt 115) * (4 / 15 * (34 - 3 * Real.sqrt 115)) =
          (8 / 1089 : ℝ) * (1156 - 9 * (Real.sqrt 115) ^ 2) := by ring
      rw [hsq, hs115]
      norm_num
    rwa [hval] at ht
  have hqf_top : Tendsto qfDiff atTop (𝓝 2) := by
    have hinv : Tendsto (fun r : ℝ ↦ 1 - (1 / 10) * (r + 1 / 10)⁻¹) atTop (𝓝 (1 - (1 / 10) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)))
    have harg : Tendsto (fun r : ℝ ↦ r / (r + 1 / 10)) atTop (𝓝 1) := by
      simp only [mul_zero, sub_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hr10 : r + 1 / 10 ≠ 0 := by linarith
      field_simp [hr10]; ring
    have ht := (((Real.continuous_sqrt.tendsto 1).comp harg).const_mul 3).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [Real.sqrt_one, mul_one] at ht
    norm_num at ht
    exact ht.congr' (Eventually.of_forall fun r ↦ (qfDiff_eq r).symm)
  have hqb_top : Tendsto qbDiff atTop (𝓝 2) := by
    have hrat : Tendsto (fun r ↦ (14 - 11 * barkleyUb r) / (2 * (barkleyUb r - 1))) atTop
        (𝓝 ((14 - 11 * (6 / 5 : ℝ)) / (2 * (6 / 5 - 1)))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_barkleyUb_atTop)).div
        (tendsto_const_nhds.mul (tendsto_barkleyUb_atTop.sub tendsto_const_nhds)) (by norm_num)
    norm_num at hrat
    refine hrat.congr' ?_
    filter_upwards [eventually_gt_atTop (2 / 3 : ℝ)] with r hr using (qbDiff_eq hr).symm
  have hMu_top : Tendsto barkleyMu0 atTop (𝓝 (-8 / 5)) := by
    have hrat : Tendsto (fun r ↦ (-2 * qbDiff r - barkleyUb r * qfDiff r) /
        (qfDiff r + qbDiff r)) atTop (𝓝 ((-2 * 2 - (6 / 5 : ℝ) * 2) / (2 + 2))) :=
      ((tendsto_const_nhds.mul hqb_top).sub (tendsto_barkleyUb_atTop.mul hqf_top)).div
        (hqf_top.add hqb_top) (by norm_num)
    have hval : (-2 * 2 - (6 / 5 : ℝ) * 2) / (2 + 2) = -8 / 5 := by norm_num
    rw [hval] at hrat
    refine hrat.congr' ?_
    filter_upwards [eventually_gt_atTop (2 / 3 : ℝ)] with r hr using (barkleyMu0_eq_ratio hr).symm
  have hD0_top : Tendsto barkleyD0 atTop (𝓝 0) := by
    have hfac : Tendsto (fun r : ℝ ↦ (2 * (2 - barkleyUb r) ^ 2 / (qfDiff r + qbDiff r) ^ 2) *
        (r + 1 / 10)⁻¹) atTop (𝓝 ((2 * (2 - (6 / 5 : ℝ)) ^ 2 / (2 + 2) ^ 2) * 0)) :=
      ((tendsto_const_nhds.mul ((tendsto_const_nhds.sub tendsto_barkleyUb_atTop).pow 2)).div
        ((hqf_top.add hqb_top).pow 2) (by norm_num)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds))
    rw [mul_zero] at hfac
    refine hfac.congr' (Eventually.of_forall fun r ↦ ?_)
    rw [barkleyD0_def]
    change (2 * (2 - barkleyUb r) ^ 2 / (qfDiff r + qbDiff r) ^ 2) * (r + 1 / 10)⁻¹ =
      2 * (2 - barkleyUb r) ^ 2 / ((r + 1 / 10) * (qfDiff r + qbDiff r) ^ 2)
    field_simp
  exact ⟨hMu_gt, hMu_top, hD0_gt, hD0_top⟩

/-! ### 4. Hypotheses $H_0$ and $H_1$: Hyperbolicity and Simple Ordered Real Spectrum -/

/-- `3 × 3` Jacobian matrix of `barkleyODEVecField` at any point $(q, 0, u) \in H_0$ away from
$u = c$. -/
noncomputable def barkleyODEJac (D μ r ε c q u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => -(r + u - 2 - (r + 1 / 10) * (q - 1) ^ 2 - 2 * (r + 1 / 10) * q * (q - 1)) / D
    | 1, 1 => (u + μ) / D
    | 1, 2 => -q / D
    | 2, 0 => 2 * ε * (1 - u) / (u - c)
    | 2, 1 => 0
    | 2, 2 => -ε * (1 + 2 * q) / (u - c)

theorem barkleyODEJac_def (D μ r ε c q u : ℝ) :
    barkleyODEJac D μ r ε c q u =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 0, 2 => 0
        | 1, 0 => -(r + u - 2 - (r + 1 / 10) * (q - 1) ^ 2 - 2 * (r + 1 / 10) * q * (q - 1)) / D
        | 1, 1 => (u + μ) / D
        | 1, 2 => -q / D
        | 2, 0 => 2 * ε * (1 - u) / (u - c)
        | 2, 1 => 0
        | 2, 2 => -ε * (1 + 2 * q) / (u - c) := rfl

/-- Fréchet derivative of `barkleyODEVecField` at any point $X \in H_0$ with $X_2 \neq c$. -/
theorem hasFDerivAt_barkleyODEVecField_of_mem_barkleyH0 (D μ r ε c : ℝ)
    {X : EuclideanSpace ℝ (Fin 3)} (hX : X ∈ barkleyH0) (hc : X 2 ≠ c) :
    HasFDerivAt (barkleyODEVecField D μ r ε c)
      (Matrix.toEuclideanLin (barkleyODEJac D μ r ε c (X 0) (X 2))).toContinuousLinearMap X := by
  apply hasFDerivAt_euclideanSpace; intro i
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hX1 : X 1 = 0 := hX.1
  have hG0 : barkleyG (X 0) (X 2) = 0 := hX.2
  have huc : X 2 - c ≠ 0 := sub_ne_zero.mpr hc
  fin_cases i
  · exact (p1.hasFDerivAt (x := X)).congr_fderiv (by
      ext v; simp only [Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul]
      dsimp [barkleyODEJac, p0, p1, p2]; ring)
  · have hF := hasFDerivAt_barkleyF_gen r (p0.hasFDerivAt (x := X)) (p2.hasFDerivAt (x := X))
    have hmul := ((p2.hasFDerivAt (x := X)).add_const μ).fun_mul (p1.hasFDerivAt (x := X))
    exact (hasFDerivAt_div_const (hmul.fun_sub hF) D).congr_fderiv (by
      ext v
      simp only [Fin.sum_univ_three, add_apply, sub_apply, smul_apply, smul_eq_mul]
      dsimp [barkleyODEJac, p0, p1, p2]; rw [hX1]; ring)
  · have hinv : HasFDerivAt (fun Y ↦ ε / (Y 2 - c)) (-(ε / (X 2 - c) ^ 2) • p2) X := by
      have hi := ((hasDerivAt_inv huc).comp_hasFDerivAt X
        ((p2.hasFDerivAt (x := X)).sub_const c)).const_mul ε
      exact (hi.congr_of_eventuallyEq
        (EventuallyEq.of_eq (funext fun Y ↦ (div_eq_mul_inv ε (Y 2 - c)).symm))).congr_fderiv (by
        ext v; simp only [smul_apply, smul_eq_mul]
        dsimp [p2]; field_simp [huc])
    have hG := hasFDerivAt_barkleyG_gen (p0.hasFDerivAt (x := X)) (p2.hasFDerivAt (x := X))
    exact (hinv.fun_mul hG).congr_fderiv (by
      ext v
      simp only [Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul]
      dsimp [barkleyODEJac, p0, p1, p2]; rw [hG0]; field_simp [huc]; ring)

/-- Rescaled Fréchet derivative identity
$D(\mathrm{rescaled})(X) = \varepsilon^{-1} D(\mathrm{ODE})(X)$ for $\varepsilon \neq 0$ at
$X \in H_0$ with $X_2 \neq c$. -/
theorem fderiv_barkleyRescaledVecField (D μ r : ℝ) {ε : ℝ} (hε : ε ≠ 0) {c : ℝ}
    {X : EuclideanSpace ℝ (Fin 3)} (hX : X ∈ barkleyH0) (hc : X 2 ≠ c) :
    fderiv ℝ (barkleyRescaledVecField D μ r ε c) X =
      ε⁻¹ • fderiv ℝ (barkleyODEVecField D μ r ε c) X := by
  have hfd := hasFDerivAt_barkleyODEVecField_of_mem_barkleyH0 D μ r ε c hX hc
  have hres : HasFDerivAt (barkleyRescaledVecField D μ r ε c)
      (ε⁻¹ • (Matrix.toEuclideanLin (barkleyODEJac D μ r ε c (X 0) (X 2))).toContinuousLinearMap)
      X := by
    rw [barkleyRescaledVecField_eq_inv_smul D μ r hε c]; exact hfd.const_smul ε⁻¹
  rw [hres.fderiv, hfd.fderiv]

/-- Rescaled spectral relation: for $\varepsilon \neq 0$ and $X \in H_0$ with $X_2 \neq c$,
$z \in \sigma_{\mathbb{C}}(D(\mathrm{rescaled})(X)) \iff \varepsilon z \in
\sigma_{\mathbb{C}}(D(\mathrm{ODE})(X))$. -/
theorem mem_complexifiedSpectrum_barkleyRescaledVecField_iff (D μ r : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    {c : ℝ} {X : EuclideanSpace ℝ (Fin 3)} (hX : X ∈ barkleyH0) (hc : X 2 ≠ c) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum
      (fderiv ℝ (barkleyRescaledVecField D μ r ε c) X).toLinearMap ↔
      (ε : ℂ) * z ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (barkleyODEVecField D μ r ε c) X).toLinearMap := by
  rw [fderiv_barkleyRescaledVecField D μ r hε hX hc]
  set L := (fderiv ℝ (barkleyODEVecField D μ r ε c) X).toLinearMap
  change z ∈ Dynamics.complexifiedSpectrum (ε⁻¹ • L) ↔
    (ε : ℂ) * z ∈ Dynamics.complexifiedSpectrum L
  rw [Dynamics.mem_complexifiedSpectrum_iff, Dynamics.mem_complexifiedSpectrum_iff]
  have hbc : (ε⁻¹ • L).baseChange ℂ = ((ε : ℂ)⁻¹) • L.baseChange ℂ := by
    have hsm : (ε⁻¹ : ℝ) • L.baseChange ℂ = ((ε : ℂ)⁻¹) • L.baseChange ℂ := by
      apply LinearMap.ext; intro w
      change ε⁻¹ • (L.baseChange ℂ w) = (ε : ℂ)⁻¹ • (L.baseChange ℂ w)
      rw [← algebraMap_smul ℂ (ε⁻¹) (L.baseChange ℂ w)]
      simp
    rw [LinearMap.baseChange_smul, hsm]
  rw [hbc]
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  let u : ℂˣ := Units.mk0 ((ε : ℂ)⁻¹) (inv_ne_zero hεC)
  have hz : u • ((ε : ℂ) * z) = z := by simp [u, Units.smul_def, inv_mul_cancel_left₀ hεC]
  have hT : u • L.baseChange ℂ = (ε : ℂ)⁻¹ • L.baseChange ℂ := rfl
  conv_lhs => rw [← hz, ← hT]
  exact spectrum.smul_mem_smul_iff

/-- Smallest real eigenvalue $\lambda_1^\varepsilon(X)$ of the linearization of
`barkleyODEVecField` at $X$. -/
noncomputable def barkleyLambda1 (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf {x : ℝ | (x : ℂ) ∈
    Dynamics.complexifiedSpectrum (fderiv ℝ (barkleyODEVecField D μ r ε c) X).toLinearMap}

theorem barkleyLambda1_def (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    barkleyLambda1 D μ r ε c X =
      sInf {x : ℝ | (x : ℂ) ∈
        Dynamics.complexifiedSpectrum
          (fderiv ℝ (barkleyODEVecField D μ r ε c) X).toLinearMap} := rfl

/-- Largest real eigenvalue $\lambda_3^\varepsilon(X)$ of the linearization of
`barkleyODEVecField` at $X$. -/
noncomputable def barkleyLambda3 (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sSup {x : ℝ | (x : ℂ) ∈
    Dynamics.complexifiedSpectrum (fderiv ℝ (barkleyODEVecField D μ r ε c) X).toLinearMap}

theorem barkleyLambda3_def (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    barkleyLambda3 D μ r ε c X =
      sSup {x : ℝ | (x : ℂ) ∈
        Dynamics.complexifiedSpectrum
          (fderiv ℝ (barkleyODEVecField D μ r ε c) X).toLinearMap} := rfl

/-- Middle real eigenvalue $\lambda_2^\varepsilon(X)$ of the linearization of `barkleyODEVecField`
at $X$, defined via trace minus the outer eigenvalues. -/
noncomputable def barkleyLambda2 (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  LinearMap.trace ℝ _ (fderiv ℝ (barkleyODEVecField D μ r ε c) X).toLinearMap -
    barkleyLambda1 D μ r ε c X - barkleyLambda3 D μ r ε c X

theorem barkleyLambda2_def (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    barkleyLambda2 D μ r ε c X =
      LinearMap.trace ℝ _ (fderiv ℝ (barkleyODEVecField D μ r ε c) X).toLinearMap -
        barkleyLambda1 D μ r ε c X - barkleyLambda3 D μ r ε c X := rfl

private def fastSlowMat (a b c12 d20 d22 ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => a | 1, 1 => b | 1, 2 => c12
    | 2, 0 => ε * d20 | 2, 1 => 0 | 2, 2 => ε * d22

private lemma eval_charpoly_fastSlowMat (a b c12 d20 d22 ε x : ℝ) :
    (fastSlowMat a b c12 d20 d22 ε).charpoly.eval x =
      x * (x ^ 2 - b * x - a) - ε * (d22 * x ^ 2 - b * d22 * x + (c12 * d20 - a * d22)) := by
  rw [Matrix.eval_charpoly_fin_three, Matrix.trace_fin_three,
    Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
  dsimp [fastSlowMat]; ring

private lemma monic_cubic_eq_prod_of_roots {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = 3)
    {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : p.eval r₁ = 0) (hr₂ : p.eval r₂ = 0) (hr₃ : p.eval r₃ = 0) :
    p = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr hr₁
  have hq₁_r₂ : q₁.IsRoot r₂ := by
    rw [hq₁, eval_mul, eval_sub, eval_X, eval_C] at hr₂
    exact (mul_eq_zero.mp hr₂).resolve_left (by linarith)
  obtain ⟨q₂, hq₂⟩ := dvd_iff_isRoot.mpr hq₁_r₂
  have hq₂_r₃ : q₂.IsRoot r₃ := by
    rw [hq₁, hq₂, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C] at hr₃
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hr₃).resolve_left (by linarith))).resolve_left
      (by linarith)
  obtain ⟨q₃, hq₃⟩ := dvd_iff_isRoot.mpr hq₂_r₃
  have hp_fac : p = (X - C r₁) * (X - C r₂) * (X - C r₃) * q₃ := by
    rw [hq₁, hq₂, hq₃]; ring
  have hprod_monic : ((X - C r₁) * (X - C r₂) * (X - C r₃)).Monic :=
    ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).mul (monic_X_sub_C r₃)
  have hprod_deg : ((X - C r₁) * (X - C r₂) * (X - C r₃)).natDegree = 3 := by
    rw [((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).natDegree_mul (monic_X_sub_C r₃),
      (monic_X_sub_C r₁).natDegree_mul (monic_X_sub_C r₂),
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hq₃_ne : q₃ ≠ 0 := fun h0 ↦ hm.ne_zero (by rw [hp_fac, h0, mul_zero])
  have hdeg3 : q₃.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hp_fac
    rw [hd, natDegree_mul hprod_monic.ne_zero hq₃_ne, hprod_deg] at this; omega
  rw [eq_C_of_natDegree_eq_zero hdeg3] at hp_fac
  have hlc := congrArg Polynomial.leadingCoeff hp_fac
  rw [hm.leadingCoeff, leadingCoeff_mul, hprod_monic.leadingCoeff, leadingCoeff_C, one_mul] at hlc
  rw [hp_fac, ← hlc, map_one, mul_one]

private lemma cubic_outer_bounds {a b d22 κ ε C : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hC : 0 < C)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R > C,
      (-R) * ((-R) ^ 2 - b * (-R) - a) - ε * (d22 * (-R) ^ 2 - b * d22 * (-R) + κ) < 0 ∧
      0 < R * (R ^ 2 - b * R - a) - ε * (d22 * R ^ 2 - b * d22 * R + κ) := by
  let R := C + |b| + a + |d22| + |b * d22| + κ + 2
  have h0b := abs_nonneg b
  have h0d := abs_nonneg d22
  have h0bd := abs_nonneg (b * d22)
  have hR_gt_C : C < R := by dsimp [R]; linarith
  have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith
  have hR_nonneg : 0 ≤ R := by linarith
  have hR_sq_pos : 0 < R ^ 2 := sq_pos_of_pos (by linarith)
  have hR_le_sq : R ≤ R ^ 2 := by
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * R := mul_le_mul_of_nonneg_left hR_ge1 hR_nonneg
      _ = R ^ 2 := (sq R).symm
  have hR_sum : |b| + a + |d22| + |b * d22| + κ + 1 < R := by dsimp [R]; linarith
  have hcub : (|b| + a + |d22| + |b * d22| + κ + 1) * R ^ 2 < R ^ 3 := by
    calc (|b| + a + |d22| + |b * d22| + κ + 1) * R ^ 2 < R * R ^ 2 :=
          mul_lt_mul_of_pos_right hR_sum hR_sq_pos
      _ = R ^ 3 := by ring
  have haR : a * R ≤ a * R ^ 2 := mul_le_mul_of_nonneg_left hR_le_sq ha.le
  have hbd_neg : -(ε * (b * d22) * R) ≤ |b * d22| * R ^ 2 := by
    have h1 : ε * (-(b * d22)) ≤ |b * d22| := by
      calc ε * (-(b * d22)) ≤ ε * |b * d22| :=
            mul_le_mul_of_nonneg_left (neg_le_abs (b * d22)) hε0.le
        _ ≤ 1 * |b * d22| := mul_le_mul_of_nonneg_right hε1.le h0bd
        _ = |b * d22| := one_mul _
    calc -(ε * (b * d22) * R) = (ε * (-(b * d22))) * R := by ring
      _ ≤ |b * d22| * R := mul_le_mul_of_nonneg_right h1 hR_nonneg
      _ ≤ |b * d22| * R ^ 2 := mul_le_mul_of_nonneg_left hR_le_sq h0bd
  refine ⟨R, hR_gt_C, ?_, ?_⟩
  · have hbR : -b * R ^ 2 ≤ |b| * R ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_le_abs b) hR_sq_pos.le
    have hdR : -ε * d22 * R ^ 2 ≤ |d22| * R ^ 2 := by
      have h1 : ε * (-d22) ≤ |d22| := by
        calc ε * (-d22) ≤ ε * |d22| := mul_le_mul_of_nonneg_left (neg_le_abs d22) hε0.le
          _ ≤ 1 * |d22| := mul_le_mul_of_nonneg_right hε1.le h0d
          _ = |d22| := one_mul _
      calc -ε * d22 * R ^ 2 = (ε * (-d22)) * R ^ 2 := by ring
        _ ≤ |d22| * R ^ 2 := mul_le_mul_of_nonneg_right h1 hR_sq_pos.le
    have hκR : 0 < ε * κ := mul_pos hε0 hκ
    have hκ_sq : 0 ≤ κ * R ^ 2 := mul_nonneg hκ.le hR_sq_pos.le
    have hexp : (-R) * ((-R) ^ 2 - b * (-R) - a) - ε * (d22 * (-R) ^ 2 - b * d22 * (-R) + κ) =
        -R ^ 3 + (-b * R ^ 2) + a * R + (-ε * d22 * R ^ 2) + (-(ε * (b * d22) * R)) - ε * κ := by
      ring
    rw [hexp]
    linarith [show (|b| + a + |d22| + |b * d22| + κ + 1) * R ^ 2 =
      |b| * R ^ 2 + a * R ^ 2 + |d22| * R ^ 2 + |b * d22| * R ^ 2 + κ * R ^ 2 + R ^ 2 by ring]
  · have hbR : b * R ^ 2 ≤ |b| * R ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self b) hR_sq_pos.le
    have hdR : ε * d22 * R ^ 2 ≤ |d22| * R ^ 2 := by
      have h1 : ε * d22 ≤ |d22| := by
        calc ε * d22 ≤ ε * |d22| := mul_le_mul_of_nonneg_left (le_abs_self d22) hε0.le
          _ ≤ 1 * |d22| := mul_le_mul_of_nonneg_right hε1.le h0d
          _ = |d22| := one_mul _
      exact mul_le_mul_of_nonneg_right h1 hR_sq_pos.le
    have hκR : ε * κ ≤ κ * R ^ 2 := by
      calc ε * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right hε1.le hκ.le
        _ = κ * 1 := by ring
        _ ≤ κ * R := mul_le_mul_of_nonneg_left hR_ge1 hκ.le
        _ ≤ κ * R ^ 2 := mul_le_mul_of_nonneg_left hR_le_sq hκ.le
    have hexp : R * (R ^ 2 - b * R - a) - ε * (d22 * R ^ 2 - b * d22 * R + κ) =
        R ^ 3 - (b * R ^ 2 + a * R + ε * d22 * R ^ 2 + (-(ε * (b * d22) * R)) + ε * κ) := by
      ring
    rw [hexp]
    linarith [show (|b| + a + |d22| + |b * d22| + κ + 1) * R ^ 2 =
      |b| * R ^ 2 + a * R ^ 2 + |d22| * R ^ 2 + |b * d22| * R ^ 2 + κ * R ^ 2 + R ^ 2 by ring]

private lemma fastSlowMat_spectral_props {a b c12 d20 d22 : ℝ} (ha : 0 < a)
    (hκ : 0 < c12 * d20 - a * d22) :
    ∃ ε₀ > 0, ∃ C > 0, ∃ K > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∃ r₁ r₂ r₃ : ℝ,
        r₁ < -C ∧ -C < r₂ ∧ r₂ < 0 ∧ C < r₃ ∧ |r₂| ≤ K * ε ∧
        (fastSlowMat a b c12 d20 d22 ε).charpoly =
          (X - Polynomial.C r₁) * (X - Polynomial.C r₂) * (X - Polynomial.C r₃) := by
  set κ := c12 * d20 - a * d22
  set s := Real.sqrt (b ^ 2 + 4 * a)
  have hs_sq : s ^ 2 = b ^ 2 + 4 * a := Real.sq_sqrt (by positivity)
  have hs_gt : |b| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
  set l_neg := (b - s) / 2
  set l_pos := (b + s) / 2
  have hl_neg : l_neg < 0 := by dsimp [l_neg]; linarith [le_abs_self b]
  have hl_pos : 0 < l_pos := by dsimp [l_pos]; linarith [neg_le_abs b]
  set C := min (-l_neg) l_pos / 2
  have hC : 0 < C := div_pos (lt_min (neg_pos.mpr hl_neg) hl_pos) two_pos
  have hC_lt_neg : C < -l_neg := by dsimp [C]; linarith [min_le_left (-l_neg) l_pos]
  have hC_lt_pos : C < l_pos := by dsimp [C]; linarith [min_le_right (-l_neg) l_pos]
  set M_err := |d22| * C ^ 2 + |b * d22| * C + κ
  have hM_err_pos : 0 < M_err := by positivity
  set K := 2 * κ / a
  have hK_pos : 0 < K := by positivity
  have hq_neg : (-C) ^ 2 - b * (-C) - a < 0 := by
    have hfac : (-C) ^ 2 - b * (-C) - a = (-C - l_neg) * (-C - l_pos) := by
      have ha_eq : a = -(l_neg * l_pos) := by
        dsimp [l_neg, l_pos]; linear_combination -(1 / 4 : ℝ) * hs_sq
      rw [ha_eq]; ring
    rw [hfac]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hq_pos : C ^ 2 - b * C - a < 0 := by
    have hfac : C ^ 2 - b * C - a = (C - l_neg) * (C - l_pos) := by
      have ha_eq : a = -(l_neg * l_pos) := by
        dsimp [l_neg, l_pos]; linear_combination -(1 / 4 : ℝ) * hs_sq
      rw [ha_eq]; ring
    rw [hfac]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  set V_neg := (-C) * ((-C) ^ 2 - b * (-C) - a)
  set V_pos := C * (C ^ 2 - b * C - a)
  have hV_neg_pos : 0 < V_neg := mul_pos_of_neg_of_neg (by linarith) hq_neg
  have hV_pos_neg : V_pos < 0 := mul_neg_of_pos_of_neg hC hq_pos
  set B_err := |b| * K + K ^ 2 + |d22| * C + |b * d22| + 1
  have hB_err_pos : 0 < B_err := by positivity
  set ε₀ := min (min (V_neg / M_err) ((-V_pos) / M_err))
    (min (min (C / (2 * K)) 1) (a / (2 * B_err)))
  have hε₀ : 0 < ε₀ := lt_min (lt_min (div_pos hV_neg_pos hM_err_pos)
    (div_pos (neg_pos.mpr hV_pos_neg) hM_err_pos))
    (lt_min (lt_min (div_pos hC (mul_pos two_pos hK_pos)) one_pos)
      (div_pos ha (mul_pos two_pos hB_err_pos)))
  refine ⟨ε₀, hε₀, C, hC, K, hK_pos, fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_⟩
  let f : ℝ → ℝ := fun x ↦ x * (x ^ 2 - b * x - a) - ε * (d22 * x ^ 2 - b * d22 * x + κ)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hε_Vneg : ε * M_err < V_neg := (lt_div_iff₀ hM_err_pos).mp
    (lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hε_Vpos : ε * M_err < -V_pos := (lt_div_iff₀ hM_err_pos).mp
    (lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hε_C : K * ε < C := by
    have h1 := lt_of_lt_of_le hε_lt
      (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have : ε * (2 * K) < C := (lt_div_iff₀ (by positivity)).mp h1
    linarith [mul_pos hK_pos hε_pos]
  have hε_lt1 : ε < 1 := lt_of_lt_of_le hε_lt
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hε_K : ε * B_err < a / 2 := by
    have h1 := lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    have := (lt_div_iff₀ (by positivity : 0 < 2 * B_err)).mp h1
    linarith
  have herr_bd : ∀ x : ℝ, |x| ≤ C →
      |d22 * x ^ 2 - b * d22 * x + κ| ≤ M_err := fun x hx ↦ by
    have hx_sq : x ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs x, ← sq_abs C, abs_of_pos hC]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have h1 : |d22 * x ^ 2 - b * d22 * x + κ| ≤
        |d22 * x ^ 2| + |b * d22 * x| + |κ| := by
      have ha1 := abs_add_le (d22 * x ^ 2 - b * d22 * x) κ
      have ha2 := abs_sub (d22 * x ^ 2) (b * d22 * x)
      linarith
    calc |d22 * x ^ 2 - b * d22 * x + κ|
        ≤ |d22 * x ^ 2| + |b * d22 * x| + |κ| := h1
      _ ≤ |d22| * C ^ 2 + |b * d22| * C + κ := by
          rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_nonneg (sq_nonneg x)]; gcongr
  have hf0 : f 0 < 0 := by
    dsimp [f]
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      mul_zero, zero_add, zero_sub]
    exact neg_lt_zero.mpr (mul_pos hε_pos hκ)
  have hf_negC : 0 < f (-C) := by
    dsimp [f]
    have hbd_C := (abs_le.mp (herr_bd (-C) (by simp [abs_of_pos hC]))).2
    have hmul_C := mul_le_mul_of_nonneg_left hbd_C hε_pos.le
    linarith [hε_Vneg]
  have hf_posC : f C < 0 := by
    dsimp [f]
    have hbd_C := (abs_le.mp (herr_bd C (by simp [abs_of_pos hC]))).1
    have hmul_C : -ε * M_err ≤ ε * (d22 * C ^ 2 - b * d22 * C + κ) := by
      have := mul_le_mul_of_nonneg_left hbd_C hε_pos.le
      linarith
    linarith [hε_Vpos]
  have hf_K : 0 < f (-K * ε) := by
    dsimp [f]
    have hKε_abs : |-K * ε| = K * ε := by
      rw [show -K * ε = -(K * ε) by ring, abs_neg, abs_of_pos (mul_pos hK_pos hε_pos)]
    have hlin_err : |d22 * (-K * ε) ^ 2 - b * d22 * (-K * ε)| ≤
        (|d22| * C + |b * d22|) * (K * ε) := by
      have h1 : |d22 * (-K * ε) ^ 2| ≤ |d22| * C * (K * ε) := by
        rw [abs_mul, abs_sq]
        have hsq_le : (-K * ε) ^ 2 ≤ C * (K * ε) := by
          have : (K * ε) ^ 2 ≤ C * (K * ε) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hε_C.le (mul_pos hK_pos hε_pos).le
          linarith [show (-K * ε) ^ 2 = (K * ε) ^ 2 by ring]
        calc |d22| * (-K * ε) ^ 2 ≤ |d22| * (C * (K * ε)) :=
              mul_le_mul_of_nonneg_left hsq_le (abs_nonneg d22)
          _ = |d22| * C * (K * ε) := by ring
      have h2 : |b * d22 * (-K * ε)| = |b * d22| * (K * ε) := by rw [abs_mul, hKε_abs]
      calc |d22 * (-K * ε) ^ 2 - b * d22 * (-K * ε)|
          ≤ |d22 * (-K * ε) ^ 2| + |b * d22 * (-K * ε)| := abs_sub _ _
        _ ≤ (|d22| * C + |b * d22|) * (K * ε) := by linarith
    have hK_a : (K * ε) * (a / 2) = κ * ε := by
      dsimp [K]
      calc (2 * κ / a * ε) * (a / 2) = (2 * κ / a * a) * (ε / 2) := by ring
        _ = (2 * κ) * (ε / 2) := by rw [div_mul_cancel₀ _ ha.ne']
        _ = κ * ε := by ring
    have hdiff_id : (-K * ε) * ((-K * ε) ^ 2 - b * (-K * ε) - a) -
        ε * (d22 * (-K * ε) ^ 2 - b * d22 * (-K * ε) + κ) =
        (K * ε) * (a / 2 + b * (-K * ε) - (-K * ε) ^ 2) -
          ε * (d22 * (-K * ε) ^ 2 - b * d22 * (-K * ε)) := by
      calc (-K * ε) * ((-K * ε) ^ 2 - b * (-K * ε) - a) -
            ε * (d22 * (-K * ε) ^ 2 - b * d22 * (-K * ε) + κ)
          = (K * ε) * (a + b * (-K * ε) - (-K * ε) ^ 2) - κ * ε -
              ε * (d22 * (-K * ε) ^ 2 - b * d22 * (-K * ε)) := by ring
        _ = (K * ε) * (a + b * (-K * ε) - (-K * ε) ^ 2) - (K * ε) * (a / 2) -
              ε * (d22 * (-K * ε) ^ 2 - b * d22 * (-K * ε)) := by rw [hK_a]
        _ = (K * ε) * (a / 2 + b * (-K * ε) - (-K * ε) ^ 2) -
              ε * (d22 * (-K * ε) ^ 2 - b * d22 * (-K * ε)) := by ring
    rw [hdiff_id]
    have hlin_ub : d22 * (-K * ε) ^ 2 - b * d22 * (-K * ε) ≤
        (|d22| * C + |b * d22|) * (K * ε) := (abs_le.mp hlin_err).2
    have hbd : (|b| * K + K ^ 2 + |d22| * C + |b * d22|) * ε < a / 2 := by
      dsimp [B_err] at hε_K; linarith [hε_pos]
    have hquad_lb : a / 2 - (|b| * K + K ^ 2) * ε ≤ a / 2 + b * (-K * ε) - (-K * ε) ^ 2 := by
      have hb_abs : -b * (-K * ε) ≤ |b| * (K * ε) := by
        calc -b * (-K * ε) = b * (K * ε) := by ring
          _ ≤ |b * (K * ε)| := le_abs_self _
          _ = |b| * (K * ε) := by rw [abs_mul, abs_of_pos (mul_pos hK_pos hε_pos)]
      have hsq_le : (-K * ε) ^ 2 ≤ K ^ 2 * ε := by
        rw [show (-K * ε) ^ 2 = (K ^ 2 * ε) * ε by ring]
        simpa [mul_one] using mul_le_mul_of_nonneg_left hε_lt1.le (by positivity : 0 ≤ K ^ 2 * ε)
      linarith [show (|b| * K + K ^ 2) * ε = |b| * (K * ε) + K ^ 2 * ε by ring,
        show b * (-K * ε) = -(-b * (-K * ε)) by ring]
    have hterm1 : (K * ε) * (a / 2 - (|b| * K + K ^ 2) * ε) ≤
        (K * ε) * (a / 2 + b * (-K * ε) - (-K * ε) ^ 2) :=
      mul_le_mul_of_nonneg_left hquad_lb (mul_pos hK_pos hε_pos).le
    have hterm2 : ε * (d22 * (-K * ε) ^ 2 - b * d22 * (-K * ε)) ≤
        (K * ε) * ((|d22| * C + |b * d22|) * ε) := by
      have := mul_le_mul_of_nonneg_left hlin_ub hε_pos.le
      linarith [show ε * ((|d22| * C + |b * d22|) * (K * ε)) =
        (K * ε) * ((|d22| * C + |b * d22|) * ε) by ring]
    have hgap : 0 < (K * ε) * (a / 2 - (|b| * K + K ^ 2 + |d22| * C + |b * d22|) * ε) :=
      mul_pos (mul_pos hK_pos hε_pos) (by linarith)
    linarith [show (K * ε) * (a / 2 - (|b| * K + K ^ 2) * ε) -
        (K * ε) * ((|d22| * C + |b * d22|) * ε) =
        (K * ε) * (a / 2 - (|b| * K + K ^ 2 + |d22| * C + |b * d22|) * ε) by ring]
  obtain ⟨R, hR_gt_C, hf_negR, hf_posR⟩ := cubic_outer_bounds ha hκ hC hε_pos hε_lt1
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc (by linarith : -R ≤ -C)
    hf_cont.continuousOn ⟨hf_negR.le, hf_negC.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ :=
    intermediate_value_Icc' (by
      have := mul_pos hK_pos hε_pos; linarith : -K * ε ≤ 0)
      hf_cont.continuousOn ⟨hf0.le, hf_K.le⟩
  obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ := intermediate_value_Icc hR_gt_C.le hf_cont.continuousOn
    ⟨hf_posC.le, hf_posR.le⟩
  have hr₁_lt : r₁ < -C := lt_of_le_of_ne hr₁_mem.2 (fun h ↦ by subst h; linarith)
  have hr₂_gt : -K * ε < r₂ := lt_of_le_of_ne hr₂_mem.1 (fun h ↦ by subst h; linarith)
  have hr₂_lt : r₂ < 0 := lt_of_le_of_ne hr₂_mem.2 (fun h ↦ by subst h; linarith)
  have hr₃_gt : C < r₃ := lt_of_le_of_ne hr₃_mem.1 (fun h ↦ by subst h; linarith)
  have hr₂_abs : |r₂| ≤ K * ε := by rw [abs_of_neg hr₂_lt]; linarith
  have hp₁ : (fastSlowMat a b c12 d20 d22 ε).charpoly.eval r₁ = 0 :=
    (eval_charpoly_fastSlowMat a b c12 d20 d22 ε r₁).trans hr₁_eq
  have hp₂ : (fastSlowMat a b c12 d20 d22 ε).charpoly.eval r₂ = 0 :=
    (eval_charpoly_fastSlowMat a b c12 d20 d22 ε r₂).trans hr₂_eq
  have hp₃ : (fastSlowMat a b c12 d20 d22 ε).charpoly.eval r₃ = 0 :=
    (eval_charpoly_fastSlowMat a b c12 d20 d22 ε r₃).trans hr₃_eq
  have hfac := monic_cubic_eq_prod_of_roots (Matrix.charpoly_monic _)
    (by rw [Matrix.charpoly_natDegree_eq_dim]; simp) (by linarith) (by linarith) hp₁ hp₂ hp₃
  exact ⟨r₁, r₂, r₃, hr₁_lt, by linarith, hr₂_lt, hr₃_gt, hr₂_abs, hfac⟩

private lemma real_root_iff_mem_spectrum_of_charpoly_prod {M : Matrix (Fin 3) (Fin 3) ℝ}
    {r₁ r₂ r₃ : ℝ} (hfac : M.charpoly = (X - C r₁) * (X - C r₂) * (X - C r₃)) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum (Matrix.toEuclideanLin M) ↔
      z = (r₁ : ℂ) ∨ z = (r₂ : ℂ) ∨ z = (r₃ : ℂ) := by
  rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin, hfac]
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero, or_assoc]
  rfl

private lemma fastSlow_params_barkleyX1 {D μ r c : ℝ} (hD : 0 < D) (hc : c < 2) :
    let J := fun ε ↦ barkleyODEJac D μ r ε c 0 2
    (∀ ε, J ε = fastSlowMat (1 / (10 * D)) ((2 + μ) / D) 0 (2 * (-1) / (2 - c)) (-1 / (2 - c)) ε) ∧
    0 < 1 / (10 * D) ∧
    0 < (0 : ℝ) * (2 * (-1) / (2 - c)) - (1 / (10 * D)) * (-1 / (2 - c)) := by
  intro J
  refine ⟨fun ε ↦ ?_, by positivity, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      dsimp [J, barkleyODEJac, fastSlowMat] <;> ring
  · have h2c : 0 < 2 - c := sub_pos.mpr hc
    have : (0 : ℝ) * (2 * (-1) / (2 - c)) - (1 / (10 * D)) * (-1 / (2 - c)) =
        1 / (10 * D * (2 - c)) := by field_simp [hD.ne', h2c.ne']; ring
    rw [this]; positivity

private lemma fastSlow_params_barkleyX2 {D μ r c : ℝ} (hD : 0 < D) (hr : 2 / 3 < r)
    (hc : c < barkleyUb r) :
    let u := barkleyUb r
    let q := barkleyQbPlus r
    let a := 2 * (r + 1 / 10) * q * (q - 1) / D
    let b := (u + μ) / D
    let c12 := -q / D
    let d20 := 2 * (1 - u) / (u - c)
    let d22 := -(1 + 2 * q) / (u - c)
    (∀ ε, barkleyODEJac D μ r ε c q u = fastSlowMat a b c12 d20 d22 ε) ∧
    0 < a ∧ 0 < c12 * d20 - a * d22 := by
  intro u q a b c12 d20 d22
  have hu := barkleyUb_mem_Ioo hr
  have hqb := (barkleyQbPlus_bounds hr).1
  obtain ⟨hM2, _⟩ := barkleyX2_mem_barkleyM2_inter_barkleyH0 hr
  have hM2_eq : u = 2 - r + (r + 1 / 10) * (q - 1) ^ 2 := hM2.2
  have hpar : r + u - 2 - (r + 1 / 10) * (q - 1) ^ 2 = 0 := by linarith
  have ha_pos : 0 < a := by
    have : 0 < q * (q - 1) := mul_pos (by linarith) (by linarith)
    dsimp [a]; exact div_pos (by nlinarith) hD
  have huc : 0 < u - c := sub_pos.mpr hc
  have hκ_pos : 0 < c12 * d20 - a * d22 := by
    have h1 : c12 * d20 = 2 * q * (u - 1) / (D * (u - c)) := by
      dsimp [c12, d20]; field_simp [hD.ne', huc.ne']; ring
    have h2 : -(a * d22) = 2 * (r + 1 / 10) * q * (q - 1) * (1 + 2 * q) / (D * (u - c)) := by
      dsimp [a, d22]; field_simp [hD.ne', huc.ne']
    have hden : 0 < D * (u - c) := mul_pos hD huc
    have ht1 : 0 < 2 * q * (u - 1) := mul_pos (by linarith) (by linarith [hu.1])
    have ht2 : 0 < 2 * (r + 1 / 10) * q * (q - 1) * (1 + 2 * q) := by
      have : 0 < (r + 1 / 10) * q * (q - 1) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      nlinarith
    rw [sub_eq_add_neg, h1, h2, ← add_div]
    exact div_pos (add_pos ht1 ht2) hden
  refine ⟨fun ε ↦ ?_, ha_pos, hκ_pos⟩
  ext i j; fin_cases i <;> fin_cases j <;> dsimp [barkleyODEJac, fastSlowMat, a, b, c12, d20, d22]
  · rw [hpar]; ring
  · ring
  · ring

/-- **Uniform hyperbolicity of $X_1$ and $X_2$ (Hypothesis $H_0$).**
For $r > 2/3$, $D > 0$, $\mu \in \mathbb{R}$, and $c < u_b(r)$, there exist $\varepsilon_0 > 0$,
$C > 0$, and $K > 0$ such that for every $\varepsilon \in (0, \varepsilon_0)$:
1. $X_1$ and $X_2(r)$ are hyperbolic equilibria of `barkleyODEVecField`,
2. at each $X \in \{X_1, X_2(r)\}$, $\lambda_1^\varepsilon(X) < -C < \lambda_2^\varepsilon(X) < 0 <
   C < \lambda_3^\varepsilon(X)$,
3. $|\lambda_2^\varepsilon(X)| \le K \varepsilon$, and
4. the complexified spectrum of the linearization at $X$ equals
   $\{\lambda_1^\varepsilon(X), \lambda_2^\varepsilon(X), \lambda_3^\varepsilon(X)\}$. -/
theorem barkley_equilibria_hyperbolic {D μ r c : ℝ} (hD : 0 < D) (hr : 2 / 3 < r)
    (hc : c < barkleyUb r) :
    ∃ ε₀ > 0, ∃ C > 0, ∃ K > 0, ∀ ε ∈ Ioo 0 ε₀,
      Dynamics.IsHyperbolicSingularity (barkleyODEVecField D μ r ε c) barkleyX1 ∧
      Dynamics.IsHyperbolicSingularity (barkleyODEVecField D μ r ε c) (barkleyX2 r) ∧
      (∀ X ∈ ({barkleyX1, barkleyX2 r} : Set (EuclideanSpace ℝ (Fin 3))),
        barkleyLambda1 D μ r ε c X < -C ∧
        -C < barkleyLambda2 D μ r ε c X ∧
        barkleyLambda2 D μ r ε c X < 0 ∧
        C < barkleyLambda3 D μ r ε c X ∧
        |barkleyLambda2 D μ r ε c X| ≤ K * ε ∧
        Dynamics.complexifiedSpectrum (fderiv ℝ (barkleyODEVecField D μ r ε c) X).toLinearMap =
          {(barkleyLambda1 D μ r ε c X : ℂ), (barkleyLambda2 D μ r ε c X : ℂ),
            (barkleyLambda3 D μ r ε c X : ℂ)}) := by
  have hu := barkleyUb_mem_Ioo hr
  have hc2 : c < 2 := by linarith [hu.2]
  have ⟨hJ1, ha1, hκ1⟩ := fastSlow_params_barkleyX1 (μ := μ) (r := r) hD hc2
  have ⟨hJ2, ha2, hκ2⟩ := fastSlow_params_barkleyX2 (μ := μ) hD hr hc
  obtain ⟨ε₁, hε₁, C₁, hC₁, K₁, hK₁, hsp1⟩ := fastSlowMat_spectral_props ha1 hκ1
  obtain ⟨ε₂, hε₂, C₂, hC₂, K₂, hK₂, hsp2⟩ := fastSlowMat_spectral_props ha2 hκ2
  refine ⟨min (min ε₁ ε₂) (min C₁ C₂ / (2 * max K₁ K₂)),
    lt_min (lt_min hε₁ hε₂) (by positivity), min C₁ C₂, lt_min hC₁ hC₂, max K₁ K₂,
    lt_max_of_lt_left hK₁, fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_⟩
  have hε_12 : ε < min ε₁ ε₂ := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_C12 : ε < min C₁ C₂ / (2 * max K₁ K₂) := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hε_1 : ε ∈ Ioo 0 ε₁ := ⟨hε_pos, lt_of_lt_of_le hε_12 (min_le_left _ _)⟩
  have hε_2 : ε ∈ Ioo 0 ε₂ := ⟨hε_pos, lt_of_lt_of_le hε_12 (min_le_right _ _)⟩
  obtain ⟨r₁₁, r₁₂, r₁₃, hr₁₁, hr₁₂C, hr₁₂0, hr₁₃, hr₁₂_bd, hfac₁⟩ := hsp1 ε hε_1
  obtain ⟨r₂₁, r₂₂, r₂₃, hr₂₁, hr₂₂C, hr₂₂0, hr₂₃, hr₂₂_bd, hfac₂⟩ := hsp2 ε hε_2
  have hX1_H0 := barkleyX1_mem_barkleyM1_inter_barkleyH0.2
  have hX2_H0 := (barkleyX2_mem_barkleyM2_inter_barkleyH0 hr).2
  have hfd1 := hasFDerivAt_barkleyODEVecField_of_mem_barkleyH0 D μ r ε c hX1_H0 hc2.ne'
  have hfd2 := hasFDerivAt_barkleyODEVecField_of_mem_barkleyH0 D μ r ε c hX2_H0 hc.ne'
  have extract_spec : ∀ {Y : EuclideanSpace ℝ (Fin 3)} {M : Matrix (Fin 3) (Fin 3) ℝ}
      {r₁ r₂ r₃ : ℝ},
      HasFDerivAt (barkleyODEVecField D μ r ε c) (Matrix.toEuclideanLin M).toContinuousLinearMap Y →
      M.charpoly = (X - C r₁) * (X - C r₂) * (X - C r₃) →
      r₁ < r₂ → r₂ < r₃ →
      barkleyLambda1 D μ r ε c Y = r₁ ∧
      barkleyLambda2 D μ r ε c Y = r₂ ∧
      barkleyLambda3 D μ r ε c Y = r₃ ∧
      Dynamics.complexifiedSpectrum
        (fderiv ℝ (barkleyODEVecField D μ r ε c) Y).toLinearMap =
          {(r₁ : ℂ), (r₂ : ℂ), (r₃ : ℂ)} := by
    intro Y M r₁ r₂ r₃ hfd hfac h12 h23
    have hsp : Dynamics.complexifiedSpectrum
        (fderiv ℝ (barkleyODEVecField D μ r ε c) Y).toLinearMap =
          {(r₁ : ℂ), (r₂ : ℂ), (r₃ : ℂ)} := by
      ext z; rw [hfd.fderiv]; exact real_root_iff_mem_spectrum_of_charpoly_prod hfac z
    have hreal_set : {x : ℝ | (x : ℂ) ∈
        Dynamics.complexifiedSpectrum (fderiv ℝ (barkleyODEVecField D μ r ε c) Y).toLinearMap} =
        {r₁, r₂, r₃} := by
      ext x; rw [hsp]; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Complex.ofReal_inj]
    have hL1 : barkleyLambda1 D μ r ε c Y = r₁ := by
      rw [barkleyLambda1, hreal_set, csInf_insert (by simp)]
      · have : sInf ({r₂, r₃} : Set ℝ) = r₂ := by
          rw [csInf_pair]; exact min_eq_left h23.le
        rw [this]; exact min_eq_left h12.le
      · exact ⟨r₂, by simp⟩
    have hL3 : barkleyLambda3 D μ r ε c Y = r₃ := by
      rw [barkleyLambda3, hreal_set, csSup_insert (by simp)]
      · have : sSup ({r₂, r₃} : Set ℝ) = r₃ := by
          rw [csSup_pair]; exact max_eq_right h23.le
        rw [this]; exact max_eq_right (le_trans h12.le h23.le)
      · exact ⟨r₂, by simp⟩
    have htr : LinearMap.trace ℝ _ (fderiv ℝ (barkleyODEVecField D μ r ε c) Y).toLinearMap =
        r₁ + r₂ + r₃ := by
      rw [hfd.fderiv]
      change LinearMap.trace ℝ _ (Matrix.toEuclideanLin M) = _
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      have hcoeff : M.charpoly.coeff 2 = -M.trace := by
        rw [Matrix.charpoly_fin_three]; simp [coeff_X_pow]
      have hcoeff_prod :
          ((X - C r₁) * (X - C r₂) * (X - C r₃)).coeff 2 = -(r₁ + r₂ + r₃) := by
        have hexp : (X - C r₁) * (X - C r₂) * (X - C r₃) =
            X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 +
              C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X - C (r₁ * r₂ * r₃) := by
          simp only [mul_sub, sub_mul, C_add, C_mul]; ring
        rw [hexp]
        simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C, mul_ite, mul_one,
          mul_zero]
        norm_num
        simp [coeff_X]
      rw [hfac, hcoeff_prod] at hcoeff; linarith
    have hL2 : barkleyLambda2 D μ r ε c Y = r₂ := by
      rw [barkleyLambda2, htr, hL1, hL3]; ring
    exact ⟨hL1, hL2, hL3, hsp⟩
  have ⟨h1L1, h1L2, h1L3, h1sp⟩ := extract_spec hfd1 (hJ1 ε ▸ hfac₁) (by linarith) (by linarith)
  have ⟨h2L1, h2L2, h2L3, h2sp⟩ := extract_spec hfd2 (hJ2 ε ▸ hfac₂) (by linarith) (by linarith)
  have hHyp1 : Dynamics.IsHyperbolicSingularity (barkleyODEVecField D μ r ε c) barkleyX1 :=
    ⟨hfd1.differentiableAt, barkleyODEVecField_barkleyX1 D μ r ε c, fun z hz ↦ by
      rw [h1sp] at hz; rcases hz with rfl | rfl | rfl <;> simp <;> linarith⟩
  have hHyp2 : Dynamics.IsHyperbolicSingularity (barkleyODEVecField D μ r ε c) (barkleyX2 r) :=
    ⟨hfd2.differentiableAt, barkleyODEVecField_barkleyX2 hr D μ ε c, fun z hz ↦ by
      rw [h2sp] at hz; rcases hz with rfl | rfl | rfl <;> simp <;> linarith⟩
  have hKmax_pos : 0 < max K₁ K₂ := lt_max_of_lt_left (c := K₂) hK₁
  have hKmax_bd : max K₁ K₂ * ε < min C₁ C₂ := by
    have : ε * (2 * max K₁ K₂) < min C₁ C₂ := (lt_div_iff₀ (by positivity)).mp hε_C12
    nlinarith [mul_pos hKmax_pos hε_pos]
  refine ⟨hHyp1, hHyp2, fun Y hY ↦ ?_⟩
  rcases hY with rfl | rfl
  · rw [h1L1, h1L2, h1L3, h1sp]
    have hmin1 : min C₁ C₂ ≤ C₁ := min_le_left C₁ C₂
    have hbd1 : |r₁₂| ≤ max K₁ K₂ * ε :=
      le_trans hr₁₂_bd (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hε_pos.le)
    have hgt1 : -min C₁ C₂ < r₁₂ := by linarith [(abs_le.mp hbd1).1]
    exact ⟨lt_of_lt_of_le hr₁₁ (by linarith), hgt1, hr₁₂0, lt_of_le_of_lt hmin1 hr₁₃,
      hbd1, rfl⟩
  · rw [h2L1, h2L2, h2L3, h2sp]
    have hmin2 : min C₁ C₂ ≤ C₂ := min_le_right C₁ C₂
    have hbd2 : |r₂₂| ≤ max K₁ K₂ * ε :=
      le_trans hr₂₂_bd (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hε_pos.le)
    have hgt1 : -min C₁ C₂ < r₂₂ := by linarith [(abs_le.mp hbd2).1]
    exact ⟨lt_of_lt_of_le hr₂₁ (by linarith), hgt1, hr₂₂0, lt_of_le_of_lt hmin2 hr₂₃,
      hbd2, rfl⟩

/-- **Slow-eigenvalue limit.** As $\varepsilon \to 0^+$, $\lambda_2^\varepsilon(X_k) \to 0$
for $k \in \{1, 2\}$. -/
theorem tendsto_barkleyLambda2_nhdsGT_zero {D μ r c : ℝ} (hD : 0 < D) (hr : 2 / 3 < r)
    (hc : c < barkleyUb r) :
    Tendsto (fun ε ↦ barkleyLambda2 D μ r ε c barkleyX1) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε ↦ barkleyLambda2 D μ r ε c (barkleyX2 r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε₀, hε₀, _, _, K, hK, hhyp⟩ := barkley_equilibria_hyperbolic (μ := μ) hD hr hc
  have htend : ∀ X ∈ ({barkleyX1, barkleyX2 r} : Set (EuclideanSpace ℝ (Fin 3))),
      Tendsto (fun ε ↦ barkleyLambda2 D μ r ε c X) (𝓝[>] 0) (𝓝 0) := fun X hX ↦ by
    rw [Metric.tendsto_nhds]; intro δ hδ
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (min ε₀ (δ / (2 * K))) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hev] with ε ⟨hε_pos, hε_lt⟩
    have hbd := ((hhyp ε ⟨hε_pos, lt_of_lt_of_le hε_lt (min_le_left _ _)⟩).2.2 X hX).2.2.2.2.1
    rw [Real.dist_eq, sub_zero]
    have hKε : K * ε < δ := by
      have h1 : ε < δ / (2 * K) := lt_of_lt_of_le hε_lt (min_le_right _ _)
      have : ε * (2 * K) < δ := (lt_div_iff₀ (by positivity)).mp h1
      linarith
    linarith
  exact ⟨htend barkleyX1 (by simp), htend (barkleyX2 r) (by simp)⟩

/-- **Spectral ordering, simplicity, and $(2, 1)$ invariant dimensions (Hypothesis $H_1$).**
For $r > 2/3$, $D > 0$, $\mu \in \mathbb{R}$, and $c < u_b(r)$, there exists $\varepsilon_0 > 0$
such that for every $\varepsilon \in (0, \varepsilon_0)$ and every $X \in \{X_1, X_2(r)\}$:
1. $\lambda_1^\varepsilon(X) < \lambda_2^\varepsilon(X) < 0 < \lambda_3^\varepsilon(X)$,
2. $-\lambda_2^\varepsilon(X) < \lambda_3^\varepsilon(X)$,
3. all three eigenvalues are simple roots of the characteristic polynomial, and
4. the stable eigenspace sum $\ker(L - \lambda_1 I) \sqcup \ker(L - \lambda_2 I)$ has dimension
   $2$, while the unstable eigenspace $\ker(L - \lambda_3 I)$ has dimension $1$. -/
theorem barkley_equilibria_spectrum {D μ r c : ℝ} (hD : 0 < D) (hr : 2 / 3 < r)
    (hc : c < barkleyUb r) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ X ∈ ({barkleyX1, barkleyX2 r} : Set (EuclideanSpace ℝ (Fin 3))),
      let L : Module.End ℝ (EuclideanSpace ℝ (Fin 3)) :=
        (fderiv ℝ (barkleyODEVecField D μ r ε c) X).toLinearMap
      let l1 := barkleyLambda1 D μ r ε c X
      let l2 := barkleyLambda2 D μ r ε c X
      let l3 := barkleyLambda3 D μ r ε c X
      l1 < l2 ∧ l2 < 0 ∧ 0 < l3 ∧ -l2 < l3 ∧
      L.charpoly.rootMultiplicity l1 = 1 ∧
      L.charpoly.rootMultiplicity l2 = 1 ∧
      L.charpoly.rootMultiplicity l3 = 1 ∧
      Module.finrank ℝ ↥(Module.End.eigenspace L l1 ⊔ Module.End.eigenspace L l2) = 2 ∧
      Module.finrank ℝ ↥(Module.End.eigenspace L l3) = 1 := by
  obtain ⟨ε₀, hε₀, C, hC, _, _, hhyp⟩ := barkley_equilibria_hyperbolic (μ := μ) hD hr hc
  refine ⟨ε₀, hε₀, fun ε hε X hX ↦ ?_⟩
  intro L l1 l2 l3
  obtain ⟨hl1, hCl2, hl20, hl3, _, hsp⟩ := (hhyp ε hε).2.2 X hX
  have h12 : l1 < l2 := by linarith
  have h23 : l2 < l3 := by linarith
  have h13 : l1 < l3 := by linarith
  have hml2 : -l2 < l3 := by linarith
  have hl3_pos : 0 < l3 := lt_trans hC hl3
  have hL_char : L.charpoly =
      (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2) *
        (Polynomial.X - Polynomial.C l3) := by
    have hrts : ∀ x : ℝ, x ∈ ({l1, l2, l3} : Set ℝ) → L.charpoly.IsRoot x := fun x hx ↦ by
      have hx_spec : (x : ℂ) ∈ Dynamics.complexifiedSpectrum L := by
        rw [hsp]
        rcases hx with rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly] at hx_spec
      change Polynomial.aeval (algebraMap ℝ ℂ x) L.charpoly = 0 at hx_spec
      rw [Polynomial.aeval_algebraMap_apply, map_eq_zero] at hx_spec
      exact hx_spec
    exact monic_cubic_eq_prod_of_roots L.charpoly_monic
      (by rw [L.charpoly_natDegree, finrank_euclideanSpace_fin]) h12 h23
      (hrts l1 (by simp)) (hrts l2 (by simp)) (hrts l3 (by simp))
  have hm1 : L.charpoly.rootMultiplicity l1 = 1 := by
    rw [hL_char, mul_assoc, Polynomial.rootMultiplicity_mul (by
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero l1)
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero l2) (Polynomial.X_sub_C_ne_zero l3)))]
    have h2 :
        ((Polynomial.X - Polynomial.C l2) * (Polynomial.X - Polynomial.C l3)).eval l1 ≠ 0 := by
      simp [sub_ne_zero.mpr h12.ne, sub_ne_zero.mpr h13.ne]
    rw [Polynomial.rootMultiplicity_X_sub_C_self,
      Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot.def] using h2)]
  have hm2 : L.charpoly.rootMultiplicity l2 = 1 := by
    rw [hL_char, show (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2) *
        (Polynomial.X - Polynomial.C l3) =
        (Polynomial.X - Polynomial.C l2) *
          ((Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l3)) by ring,
      Polynomial.rootMultiplicity_mul (by
        exact mul_ne_zero (Polynomial.X_sub_C_ne_zero l2)
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero l1) (Polynomial.X_sub_C_ne_zero l3)))]
    have h13_ev :
        ((Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l3)).eval l2 ≠ 0 := by
      simp [sub_ne_zero.mpr h12.ne', sub_ne_zero.mpr h23.ne]
    rw [Polynomial.rootMultiplicity_X_sub_C_self,
      Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot.def] using h13_ev)]
  have hm3 : L.charpoly.rootMultiplicity l3 = 1 := by
    rw [hL_char, show (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2) *
        (Polynomial.X - Polynomial.C l3) =
        (Polynomial.X - Polynomial.C l3) *
          ((Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2)) by ring,
      Polynomial.rootMultiplicity_mul (by
        exact mul_ne_zero (Polynomial.X_sub_C_ne_zero l3)
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero l1) (Polynomial.X_sub_C_ne_zero l2)))]
    have h12_ev :
        ((Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2)).eval l3 ≠ 0 := by
      simp [sub_ne_zero.mpr h13.ne', sub_ne_zero.mpr h23.ne']
    rw [Polynomial.rootMultiplicity_X_sub_C_self,
      Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot.def] using h12_ev)]
  have hdim_eq : ∀ lam0 : ℝ, L.charpoly.rootMultiplicity lam0 = 1 →
      Module.finrank ℝ ↥(Module.End.eigenspace L lam0) = 1 := fun lam0 hm ↦ by
    have hge : 1 ≤ Module.finrank ℝ ↥(Module.End.eigenspace L lam0) := by
      rw [Submodule.one_le_finrank_iff]
      have hrt : L.charpoly.IsRoot lam0 := by
        rw [← Polynomial.rootMultiplicity_pos L.charpoly_monic.ne_zero]; omega
      rw [← Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff] at hrt
      exact hrt
    have hle : Module.finrank ℝ ↥(Module.End.eigenspace L lam0) ≤ 1 :=
      hm ▸ LinearMap.finrank_eigenspace_le L lam0
    omega
  have hd1 := hdim_eq l1 hm1
  have hd2 := hdim_eq l2 hm2
  have hd3 := hdim_eq l3 hm3
  have hdisj : Disjoint (Module.End.eigenspace L l1) (Module.End.eigenspace L l2) := by
    have hind := (L.independent_genEigenspace 1).pairwiseDisjoint
    exact hind (show l1 ≠ l2 from h12.ne)
  have hsup12 :
      Module.finrank ℝ ↥(Module.End.eigenspace L l1 ⊔ Module.End.eigenspace L l2) = 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (Module.End.eigenspace L l1) (Module.End.eigenspace L l2)
    rw [hdisj.eq_bot, finrank_bot, add_zero, hd1, hd2] at hsum
    exact hsum
  exact ⟨h12, hl20, hl3_pos, hml2, hm1, hm2, hm3, hsup12, hd3⟩

end Papers.arxiv_2502_08349
