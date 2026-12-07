module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Carballo, Christiana Pantelidou,
   Benjamin Withers, "Non-modal effects in black hole perturbation theory: Transient
   Superradiance", arXiv:2503.05871 (v2), https://arxiv.org/abs/2503.05871v2, DOI:
   https://doi.org/10.1007/JHEP08(2025)179. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2503_05871.Background

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 4D Einstein–Maxwell Spacetime, Hyperboloidal Pullback, and Schwarzschild-$\mathrm{AdS}_4$ Limit

This module formalizes the 4D planar static Einstein–Maxwell spacetime equations for pure
$\mathrm{AdS}_4$ and planar $\mathrm{RN\text{-}AdS}_4$,
including the 4D vacuum Maxwell divergence $\nabla_\mu F^{\mu\nu} = 0$, covariant Maxwell
stress-energy conservation $\nabla_\mu (T_F)^\mu{}_\nu = 0$, the hyperboloidal coordinate
pullback, and the Schwarzschild-$\mathrm{AdS}_4$ ($\mu \to 0$) limit of the
hyperboloidal shift polynomial $\gamma(z)$ from Sections 3.1–3.2 of `arXiv:2503.05871v2`, all
proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

open scoped Matrix

private lemma fin4_vec0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma fin4_vec1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma fin4_vec2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma fin4_vec3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private lemma fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

/-! ### 1. 4D Planar Static Metric, Christoffel Symbols, Ricci Tensor, and Einstein–Maxwell EOM -/

/-- Planar static 4D metric $ds^2 = -f(r)\,dt^2 + f(r)^{-1}\,dr^2 + r^2(dx_1^2 + dx_2^2)$. -/
def planarStaticMetric (f r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-f, 1 / f, r ^ 2, r ^ 2]
theorem planarStaticMetric_def (f r : ℝ) : planarStaticMetric f r =
    Matrix.diagonal ![-f, 1 / f, r ^ 2, r ^ 2] := by unfold planarStaticMetric; rfl

/-- Inverse planar static 4D metric $g^{\mu\nu} = \mathrm{diag}(-1/f, f, 1/r^2, 1/r^2)$. -/
def planarStaticInvMetric (f r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1 / f, f, 1 / r ^ 2, 1 / r ^ 2]
theorem planarStaticInvMetric_def (f r : ℝ) : planarStaticInvMetric f r =
    Matrix.diagonal ![-1 / f, f, 1 / r ^ 2, 1 / r ^ 2] := by unfold planarStaticInvMetric; rfl

private lemma planarStaticInvMetric_apply (f r : ℝ) (i j : Fin 4) :
    planarStaticInvMetric f r i j =
      if i = j then ![-1 / f, f, 1 / r ^ 2, 1 / r ^ 2] i else 0 := by
  rw [planarStaticInvMetric_def, Matrix.diagonal_apply]

/-- Product identity $g_{\mu\alpha} g^{\alpha\nu} = \delta_\mu^\nu$ for $f \ne 0, r \ne 0$. -/
theorem planarStaticMetric_mul_inv {f r : ℝ} (hf : f ≠ 0) (hr : r ≠ 0) :
    planarStaticMetric f r * planarStaticInvMetric f r = 1 := by
  rw [planarStaticMetric_def, planarStaticInvMetric_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hf, hr]

/-- Reverse product identity $g^{\mu\alpha} g_{\alpha\nu} = \delta_\mu^\nu$. -/
theorem planarStaticInvMetric_mul {f r : ℝ} (hf : f ≠ 0) (hr : r ≠ 0) :
    planarStaticInvMetric f r * planarStaticMetric f r = 1 := by
  rw [planarStaticMetric_def, planarStaticInvMetric_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hf, hr]

/-- Metric determinant identity $-\det g = r^4$ whenever $f \ne 0$. -/
theorem planarStaticMetric_det {f r : ℝ} (hf : f ≠ 0) :
    -(planarStaticMetric f r).det = r ^ 4 := by
  rw [planarStaticMetric_def, Matrix.det_diagonal, Fin.prod_univ_four,
    fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]; field_simp [hf]

/-- Partial derivatives $\partial_\alpha g_{\mu\nu}$ (nonzero only for $\alpha = 1$). -/
def planarStaticMetricDeriv (f fp r : ℝ) (alpha mu nu : Fin 4) : ℝ :=
  if alpha = 1 then Matrix.diagonal ![-fp, -fp / f ^ 2, 2 * r, 2 * r] mu nu else 0
theorem planarStaticMetricDeriv_def (f fp r : ℝ) (alpha mu nu : Fin 4) :
    planarStaticMetricDeriv f fp r alpha mu nu = if alpha = 1 then Matrix.diagonal
      ![-fp, -fp / f ^ 2, 2 * r, 2 * r] mu nu else 0 := by unfold planarStaticMetricDeriv; rfl

/-- Analytic radial derivative of `planarStaticMetric (f ·) ·` along $r$. -/
theorem hasDerivAt_planarStaticMetric {f : ℝ → ℝ} {fp r : ℝ} (hf : HasDerivAt f fp r)
    (hf0 : f r ≠ 0) (mu nu : Fin 4) :
    HasDerivAt (fun s ↦ planarStaticMetric (f s) s mu nu)
      (planarStaticMetricDeriv (f r) fp r 1 mu nu) r := by
  simp_rw [planarStaticMetric_def, Matrix.diagonal_apply]
  rw [planarStaticMetricDeriv_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    Matrix.diagonal_apply]; fin_cases mu <;> fin_cases nu <;> dsimp
  all_goals first
    | exact hasDerivAt_const r 0 | exact hf.neg
    | exact (hasDerivAt_pow 2 r).congr_deriv (by norm_num)
    | exact ((hf.inv hf0).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ one_div (f s))

/-- 4D Levi-Civita connection coefficients $\Gamma^\lambda_{\mu\nu}$ of `planarStaticMetric`. -/
def planarStaticChristoffel (f fp r : ℝ) (lam mu nu : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ rho : Fin 4, planarStaticInvMetric f r lam rho *
    (planarStaticMetricDeriv f fp r mu nu rho + planarStaticMetricDeriv f fp r nu mu rho -
      planarStaticMetricDeriv f fp r rho mu nu)
theorem planarStaticChristoffel_def (f fp r : ℝ) (lam mu nu : Fin 4) :
    planarStaticChristoffel f fp r lam mu nu = (1 / 2 : ℝ) * ∑ rho : Fin 4,
      planarStaticInvMetric f r lam rho * (planarStaticMetricDeriv f fp r mu nu rho +
        planarStaticMetricDeriv f fp r nu mu rho -
        planarStaticMetricDeriv f fp r rho mu nu) := by unfold planarStaticChristoffel; rfl

private def planarStaticChristoffelExplicit (f fp r : ℝ) (lam mu nu : Fin 4) : ℝ :=
  if lam = 0 ∧ (mu = 0 ∧ nu = 1 ∨ mu = 1 ∧ nu = 0) then fp / (2 * f)
  else if lam = 1 ∧ mu = 0 ∧ nu = 0 then f * fp / 2
  else if lam = 1 ∧ mu = 1 ∧ nu = 1 then -fp / (2 * f)
  else if lam = 1 ∧ (mu = 2 ∧ nu = 2 ∨ mu = 3 ∧ nu = 3) then -r * f
  else if (lam = 2 ∧ (mu = 1 ∧ nu = 2 ∨ mu = 2 ∧ nu = 1)) ∨
      (lam = 3 ∧ (mu = 1 ∧ nu = 3 ∨ mu = 3 ∧ nu = 1)) then 1 / r else 0
private lemma planarStaticChristoffel_eq_explicit {f fp r : ℝ} (hf : f ≠ 0) (hr : r ≠ 0)
    (lam mu nu : Fin 4) : planarStaticChristoffel f fp r lam mu nu =
      planarStaticChristoffelExplicit f fp r lam mu nu := by
  rw [planarStaticChristoffel_def, Fin.sum_univ_four]
  simp only [planarStaticInvMetric_apply, planarStaticMetricDeriv_def, Matrix.diagonal_apply]
  rcases fin4_eq lam with rfl | rfl | rfl | rfl <;> rcases fin4_eq mu with rfl | rfl | rfl | rfl
    <;> rcases fin4_eq nu with rfl | rfl | rfl | rfl <;>
    simp [planarStaticChristoffelExplicit] <;> field_simp [hf, hr]

/-- Coordinate partial derivatives $\partial_\alpha \Gamma^\lambda_{\mu\nu}$ ($\alpha = 1$). -/
def planarStaticChristoffelDeriv (f fp fpp r : ℝ) (alpha lam mu nu : Fin 4) : ℝ :=
  if alpha ≠ 1 then 0
  else if lam = 0 ∧ (mu = 0 ∧ nu = 1 ∨ mu = 1 ∧ nu = 0) then (fpp * f - fp ^ 2) / (2 * f ^ 2)
  else if lam = 1 ∧ mu = 0 ∧ nu = 0 then (fp ^ 2 + f * fpp) / 2
  else if lam = 1 ∧ mu = 1 ∧ nu = 1 then -(fpp * f - fp ^ 2) / (2 * f ^ 2)
  else if lam = 1 ∧ (mu = 2 ∧ nu = 2 ∨ mu = 3 ∧ nu = 3) then -f - r * fp
  else if (lam = 2 ∧ (mu = 1 ∧ nu = 2 ∨ mu = 2 ∧ nu = 1)) ∨
      (lam = 3 ∧ (mu = 1 ∧ nu = 3 ∨ mu = 3 ∧ nu = 1)) then -1 / r ^ 2 else 0
theorem planarStaticChristoffelDeriv_def (f fp fpp r : ℝ) (alpha lam mu nu : Fin 4) :
    planarStaticChristoffelDeriv f fp fpp r alpha lam mu nu = if alpha ≠ 1 then 0
      else if lam = 0 ∧ (mu = 0 ∧ nu = 1 ∨ mu = 1 ∧ nu = 0) then (fpp * f - fp ^ 2) / (2 * f ^ 2)
      else if lam = 1 ∧ mu = 0 ∧ nu = 0 then (fp ^ 2 + f * fpp) / 2
      else if lam = 1 ∧ mu = 1 ∧ nu = 1 then -(fpp * f - fp ^ 2) / (2 * f ^ 2)
      else if lam = 1 ∧ (mu = 2 ∧ nu = 2 ∨ mu = 3 ∧ nu = 3) then -f - r * fp
      else if (lam = 2 ∧ (mu = 1 ∧ nu = 2 ∨ mu = 2 ∧ nu = 1)) ∨ (lam = 3 ∧ (mu = 1 ∧ nu = 3 ∨
        mu = 3 ∧ nu = 1)) then -1 / r ^ 2 else 0 := by unfold planarStaticChristoffelDeriv; rfl

/-- Analytic radial derivative of `planarStaticChristoffel` along $r$. -/
theorem hasDerivAt_planarStaticChristoffel {f fp : ℝ → ℝ} {fpp r : ℝ}
    (hf : HasDerivAt f (fp r) r) (hfp : HasDerivAt fp fpp r) (hf0 : f r ≠ 0) (hr : r ≠ 0)
    (lam mu nu : Fin 4) :
    HasDerivAt (fun s ↦ planarStaticChristoffel (f s) (fp s) s lam mu nu)
      (planarStaticChristoffelDeriv (f r) (fp r) fpp r 1 lam mu nu) r := by
  refine HasDerivAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [hf.continuousAt.eventually_ne hf0,
      (continuousAt_id : ContinuousAt id r).eventually_ne hr] with s hfs hs
    exact planarStaticChristoffel_eq_explicit hfs hs lam mu nu)
  rw [planarStaticChristoffelDeriv_def, ite_eq_right_iff.mpr (fun h ↦ (h rfl).elim)]
  have hq : HasDerivAt (fun s ↦ fp s / (2 * f s)) ((fpp * f r - fp r ^ 2) / (2 * f r ^ 2)) r :=
    (hfp.fun_div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)).congr_deriv (by ring)
  have hnq : HasDerivAt (fun s ↦ -fp s / (2 * f s))
      (-(fpp * f r - fp r ^ 2) / (2 * f r ^ 2)) r :=
    (hq.neg.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [Pi.neg_apply, neg_div])
  rcases fin4_eq lam with rfl | rfl | rfl | rfl <;> rcases fin4_eq mu with rfl | rfl | rfl | rfl
    <;> rcases fin4_eq nu with rfl | rfl | rfl | rfl <;>
    simp only [planarStaticChristoffelExplicit, Fin.isValue, Fin.reduceEq, and_true, and_false,
      or_true, or_false, ↓reduceIte]
  all_goals first
    | exact hasDerivAt_const r 0 | exact hq | exact hnq
    | exact ((hf.fun_mul hfp).div_const 2).congr_deriv (by ring)
    | exact ((hasDerivAt_id' r).neg.fun_mul hf).congr_deriv (by rw [Pi.neg_apply]; ring)
    | exact ((hasDerivAt_const r (1 : ℝ)).fun_div (hasDerivAt_id' r) hr).congr_deriv (by ring)

/-- 4D Ricci tensor $R_{\mu\nu}$ for the planar static metric. -/
def planarStaticRicci (f fp fpp r : ℝ) (mu nu : Fin 4) : ℝ :=
  ∑ lam : Fin 4, (planarStaticChristoffelDeriv f fp fpp r lam lam mu nu -
      planarStaticChristoffelDeriv f fp fpp r nu lam mu lam) +
    ∑ lam : Fin 4, ∑ sig : Fin 4,
      (planarStaticChristoffel f fp r lam lam sig * planarStaticChristoffel f fp r sig mu nu -
        planarStaticChristoffel f fp r lam nu sig * planarStaticChristoffel f fp r sig mu lam)
theorem planarStaticRicci_def (f fp fpp r : ℝ) (mu nu : Fin 4) :
    planarStaticRicci f fp fpp r mu nu = ∑ lam : Fin 4,
      (planarStaticChristoffelDeriv f fp fpp r lam lam mu nu -
        planarStaticChristoffelDeriv f fp fpp r nu lam mu lam) +
      ∑ lam : Fin 4, ∑ sig : Fin 4, (planarStaticChristoffel f fp r lam lam sig *
        planarStaticChristoffel f fp r sig mu nu - planarStaticChristoffel f fp r lam nu sig *
        planarStaticChristoffel f fp r sig mu lam) := by unfold planarStaticRicci; rfl

/-- 4D Ricci scalar $R = g^{\mu\nu} R_{\mu\nu}$ for the planar static metric. -/
def planarStaticRicciScalar (f fp fpp r : ℝ) : ℝ :=
  ∑ mu : Fin 4, ∑ nu : Fin 4, planarStaticInvMetric f r mu nu * planarStaticRicci f fp fpp r mu nu
theorem planarStaticRicciScalar_def (f fp fpp r : ℝ) : planarStaticRicciScalar f fp fpp r =
    ∑ mu : Fin 4, ∑ nu : Fin 4, planarStaticInvMetric f r mu nu *
      planarStaticRicci f fp fpp r mu nu := by unfold planarStaticRicciScalar; rfl

/-- Mixed 4D Einstein tensor $G^\mu{}_\nu = g^{\mu\alpha} R_{\alpha\nu} - \frac{1}{2}
\delta^\mu_\nu R$. -/
def planarStaticEinsteinMixed (f fp fpp r : ℝ) (mu nu : Fin 4) : ℝ :=
  (∑ a : Fin 4, planarStaticInvMetric f r mu a * planarStaticRicci f fp fpp r a nu) -
    (1 / 2 : ℝ) * (if mu = nu then 1 else 0) * planarStaticRicciScalar f fp fpp r
theorem planarStaticEinsteinMixed_def (f fp fpp r : ℝ) (mu nu : Fin 4) :
    planarStaticEinsteinMixed f fp fpp r mu nu = (∑ a : Fin 4, planarStaticInvMetric f r mu a *
      planarStaticRicci f fp fpp r a nu) - (1 / 2 : ℝ) * (if mu = nu then 1 else 0) *
      planarStaticRicciScalar f fp fpp r := by unfold planarStaticEinsteinMixed; rfl

private lemma christoffel_sum_diag {f fp r : ℝ} (hf : f ≠ 0) (hr : r ≠ 0) (sig : Fin 4) :
    ∑ lam : Fin 4, planarStaticChristoffelExplicit f fp r lam lam sig =
      if sig = 1 then 2 / r else 0 := by
  rw [Fin.sum_univ_four]; rcases fin4_eq sig with rfl | rfl | rfl | rfl <;>
    simp [planarStaticChristoffelExplicit]; field_simp [hf, hr]; ring
private lemma christoffel_quad_inner {f fp r : ℝ} (hf : f ≠ 0) (hr : r ≠ 0) (lam mu nu : Fin 4) :
    ∑ sig : Fin 4, planarStaticChristoffelExplicit f fp r lam nu sig *
        planarStaticChristoffelExplicit f fp r sig mu lam =
      if lam = 0 ∧ mu = 0 ∧ nu = 0 then fp ^ 2 / 4
      else if lam = 0 ∧ mu = 1 ∧ nu = 1 then fp ^ 2 / (4 * f ^ 2)
      else if lam = 1 ∧ mu = 0 ∧ nu = 0 then fp ^ 2 / 4
      else if lam = 1 ∧ mu = 1 ∧ nu = 1 then fp ^ 2 / (4 * f ^ 2)
      else if lam = 1 ∧ (mu = 2 ∧ nu = 2 ∨ mu = 3 ∧ nu = 3) then -f
      else if (lam = 2 ∧ (mu = 2 ∧ nu = 2 ∨ mu = 1 ∧ nu = 1)) ∨
          (lam = 3 ∧ (mu = 3 ∧ nu = 3 ∨ mu = 1 ∧ nu = 1)) then
        if mu = 1 then 1 / r ^ 2 else -f else 0 := by
  rw [Fin.sum_univ_four]; rcases fin4_eq lam with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq mu with rfl | rfl | rfl | rfl <;> rcases fin4_eq nu with rfl | rfl | rfl | rfl
    <;> simp [planarStaticChristoffelExplicit] <;> field_simp [hf, hr] <;> ring
private lemma planarStaticRicci_eq_explicit {f fp fpp r : ℝ} (hf : f ≠ 0) (hr : r ≠ 0)
    (mu nu : Fin 4) : planarStaticRicci f fp fpp r mu nu =
      if mu = 0 ∧ nu = 0 then f * fpp / 2 + f * fp / r
      else if mu = 1 ∧ nu = 1 then -fpp / (2 * f) - fp / (r * f)
      else if (mu = 2 ∧ nu = 2) ∨ (mu = 3 ∧ nu = 3) then -r * fp - f else 0 := by
  rw [planarStaticRicci_def]; simp_rw [planarStaticChristoffel_eq_explicit hf hr,
    Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun lam sig ↦ planarStaticChristoffelExplicit f fp r lam lam sig *
        planarStaticChristoffelExplicit f fp r sig mu nu)]
  simp_rw [← Finset.sum_mul, christoffel_sum_diag hf hr, christoffel_quad_inner hf hr,
    planarStaticChristoffelDeriv_def]
  rcases fin4_eq mu with rfl | rfl | rfl | rfl <;> rcases fin4_eq nu with rfl | rfl | rfl | rfl
    <;> simp [Fin.sum_univ_four, planarStaticChristoffelExplicit] <;> field_simp [hf, hr] <;> ring

/-- Exact formula $R = -f'' - \frac{4 f'}{r} - \frac{2 f}{r^2}$. -/
theorem planarStaticRicciScalar_eq {f fp fpp r : ℝ} (hf : f ≠ 0) (hr : r ≠ 0) :
    planarStaticRicciScalar f fp fpp r = -fpp - 4 * fp / r - 2 * f / r ^ 2 := by
  rw [planarStaticRicciScalar_def]; simp_rw [planarStaticRicci_eq_explicit hf hr,
    planarStaticInvMetric_apply]
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, fin4_vec0, fin4_vec1,
    fin4_vec2, fin4_vec3, zero_mul, add_zero, zero_add, and_self, and_false, false_and, or_self,
    true_or, false_or]; field_simp [hf, hr]; ring

/-- Exact components of $G^\mu{}_\nu$ for the planar static metric. -/
theorem planarStaticEinsteinMixed_eq {f fp fpp r : ℝ} (hf : f ≠ 0) (hr : r ≠ 0) (mu nu : Fin 4) :
    planarStaticEinsteinMixed f fp fpp r mu nu =
      if mu = 0 ∧ nu = 0 ∨ mu = 1 ∧ nu = 1 then fp / r + f / r ^ 2
      else if mu = 2 ∧ nu = 2 ∨ mu = 3 ∧ nu = 3 then fpp / 2 + fp / r else 0 := by
  rw [planarStaticEinsteinMixed_def, planarStaticRicciScalar_eq hf hr]
  simp_rw [planarStaticRicci_eq_explicit hf hr, planarStaticInvMetric_apply]
  rw [Fin.sum_univ_four]; fin_cases mu <;> fin_cases nu <;> simp <;> field_simp [hf, hr] <;> ring

/-- Pure $\mathrm{AdS}_4$ ($f(r) = r^2$) has constant Ricci scalar $R = -12$. -/
theorem ads_ricciScalar {r : ℝ} (hr : r ≠ 0) :
    planarStaticRicciScalar (r ^ 2) (2 * r) 2 r = -12 := by
  rw [planarStaticRicciScalar_eq (pow_ne_zero 2 hr) hr]; field_simp [hr]; ring

/-- Pure $\mathrm{AdS}_4$ satisfies $G^\mu{}_\nu - 3 \delta^\mu_\nu = 0$ for all $\mu, \nu$. -/
theorem ads_einstein_vacuum {r : ℝ} (hr : r ≠ 0) (mu nu : Fin 4) :
    planarStaticEinsteinMixed (r ^ 2) (2 * r) 2 r mu nu - 3 * (if mu = nu then 1 else 0) = 0 := by
  rw [planarStaticEinsteinMixed_eq (pow_ne_zero 2 hr) hr]
  fin_cases mu <;> fin_cases nu <;> simp <;> field_simp [hr] <;> ring

/-- First radial derivative $f'(r)$ of `rnBlackening`. -/
def rnBlackeningDeriv (μ r : ℝ) : ℝ := 2 * r + (1 + μ ^ 2 / 4) / r ^ 2 - μ ^ 2 / (2 * r ^ 3)
theorem rnBlackeningDeriv_def (μ r : ℝ) : rnBlackeningDeriv μ r =
    2 * r + (1 + μ ^ 2 / 4) / r ^ 2 - μ ^ 2 / (2 * r ^ 3) := by unfold rnBlackeningDeriv; rfl

/-- Second radial derivative $f''(r)$ of `rnBlackening`. -/
def rnBlackeningSecondDeriv (μ r : ℝ) : ℝ :=
  2 - 2 * (1 + μ ^ 2 / 4) / r ^ 3 + 3 * μ ^ 2 / (2 * r ^ 4)
theorem rnBlackeningSecondDeriv_def (μ r : ℝ) : rnBlackeningSecondDeriv μ r =
    2 - 2 * (1 + μ ^ 2 / 4) / r ^ 3 + 3 * μ ^ 2 / (2 * r ^ 4) := by
  unfold rnBlackeningSecondDeriv; rfl

/-- Analytic derivative $\frac{d}{dr} f(r) = f'(r)$ for $r \ne 0$. -/
theorem hasDerivAt_rnBlackening {μ r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (rnBlackening μ) (rnBlackeningDeriv μ r) r := by
  rw [show rnBlackening μ = fun s ↦ s ^ 2 - (1 + μ ^ 2 / 4) / s + μ ^ 2 / 4 / s ^ 2 from
      funext fun s ↦ by rw [rnBlackening_def]; ring, rnBlackeningDeriv_def]
  exact (((hasDerivAt_pow 2 r).fun_sub ((hasDerivAt_const r (1 + μ ^ 2 / 4)).fun_div
    (hasDerivAt_id' r) hr)).fun_add ((hasDerivAt_const r (μ ^ 2 / 4)).fun_div (hasDerivAt_pow 2 r)
    (pow_ne_zero 2 hr))).congr_deriv (by push_cast; field_simp [hr]; ring)

/-- Analytic second derivative $\frac{d}{dr} f'(r) = f''(r)$ for $r \ne 0$. -/
theorem hasDerivAt_rnBlackeningDeriv {μ r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (rnBlackeningDeriv μ) (rnBlackeningSecondDeriv μ r) r := by
  rw [show rnBlackeningDeriv μ = fun s ↦ 2 * s + (1 + μ ^ 2 / 4) / s ^ 2 - μ ^ 2 / 2 / s ^ 3 from
      funext fun s ↦ by rw [rnBlackeningDeriv_def]; ring, rnBlackeningSecondDeriv_def]
  exact ((((hasDerivAt_id' r).const_mul 2).fun_add ((hasDerivAt_const r (1 + μ ^ 2 / 4)).fun_div
    (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr))).fun_sub ((hasDerivAt_const r (μ ^ 2 / 2)).fun_div
    (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr))).congr_deriv (by push_cast; field_simp [hr]; ring)

/-- Every $\mathrm{RN\text{-}AdS}_4$ black brane has constant Ricci scalar $R = -12$. -/
theorem rn_ricciScalar {μ r : ℝ} (hr : r ≠ 0) (hf : rnBlackening μ r ≠ 0) :
    planarStaticRicciScalar (rnBlackening μ r) (rnBlackeningDeriv μ r)
      (rnBlackeningSecondDeriv μ r) r = -12 := by
  rw [planarStaticRicciScalar_eq hf hr, rnBlackening_def, rnBlackeningDeriv_def,
    rnBlackeningSecondDeriv_def]; field_simp [hr]; ring

/-- Radial derivative $A_t'(r) = \mu / r^2$. -/
def rnGaugePotentialDeriv (μ r : ℝ) : ℝ := μ / r ^ 2
theorem rnGaugePotentialDeriv_def (μ r : ℝ) : rnGaugePotentialDeriv μ r = μ / r ^ 2 := by
  unfold rnGaugePotentialDeriv; rfl

/-- Analytic derivative $\frac{d}{dr} A_t(r) = \mu / r^2$ for $r \ne 0$. -/
theorem hasDerivAt_rnGaugePotential {μ r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (rnGaugePotential μ) (rnGaugePotentialDeriv μ r) r := by
  rw [show rnGaugePotential μ = fun s ↦ μ * (1 - s⁻¹) from
    funext fun s ↦ by rw [rnGaugePotential_def, one_div], rnGaugePotentialDeriv_def]
  exact (((hasDerivAt_id' r).inv hr).const_sub 1 |>.const_mul μ).congr_deriv (by field_simp [hr])

/-- Field strength $F_{\mu\nu}$ of $\mathrm{RN\text{-}AdS}_4$: $F_{rt} = \mu / r^2$. -/
def rnFieldStrength (μ r : ℝ) (mu nu : Fin 4) : ℝ :=
  (if mu = 1 ∧ nu = 0 then rnGaugePotentialDeriv μ r else 0) -
    (if nu = 1 ∧ mu = 0 then rnGaugePotentialDeriv μ r else 0)
theorem rnFieldStrength_def (μ r : ℝ) (mu nu : Fin 4) : rnFieldStrength μ r mu nu =
    (if mu = 1 ∧ nu = 0 then rnGaugePotentialDeriv μ r else 0) -
      (if nu = 1 ∧ mu = 0 then rnGaugePotentialDeriv μ r else 0) := by
  unfold rnFieldStrength; rfl

/-- Contravariant Maxwell field strength $F^{\mu\nu} = g^{\mu\alpha} g^{\nu\beta} F_{\alpha\beta}$
of the planar $\mathrm{RN\text{-}AdS}_4$ black brane. -/
def rnFieldStrengthUp (μ r : ℝ) (mu nu : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    planarStaticInvMetric (rnBlackening μ r) r mu a *
      planarStaticInvMetric (rnBlackening μ r) r nu b * rnFieldStrength μ r a b
theorem rnFieldStrengthUp_def (μ r : ℝ) (mu nu : Fin 4) : rnFieldStrengthUp μ r mu nu =
    ∑ a : Fin 4, ∑ b : Fin 4, planarStaticInvMetric (rnBlackening μ r) r mu a *
      planarStaticInvMetric (rnBlackening μ r) r nu b * rnFieldStrength μ r a b := by
  unfold rnFieldStrengthUp; rfl

/-- Exact components of $F^{\mu\nu}$ on the planar $\mathrm{RN\text{-}AdS}_4$ black brane:
$F^{rt} = -\mu / r^2$ and $F^{tr} = \mu / r^2$. -/
theorem rnFieldStrengthUp_eq {μ r : ℝ} (hr : r ≠ 0) (hf : rnBlackening μ r ≠ 0)
    (mu nu : Fin 4) :
    rnFieldStrengthUp μ r mu nu =
      if mu = 1 ∧ nu = 0 then -(μ / r ^ 2)
      else if mu = 0 ∧ nu = 1 then μ / r ^ 2 else 0 := by
  rw [rnFieldStrengthUp_def]; simp_rw [Fin.sum_univ_four, planarStaticInvMetric_apply,
    rnFieldStrength_def, rnGaugePotentialDeriv_def]
  fin_cases mu <;> fin_cases nu <;> simp <;> field_simp [hr, hf]

/-- Partial derivatives $\partial_\alpha F^{\mu\nu}$ of the static contravariant field strength
(nonzero only along the radial coordinate $\alpha = 1$). -/
def rnFieldStrengthUpDeriv (μ r : ℝ) (alpha mu nu : Fin 4) : ℝ :=
  if alpha = 1 then
    if mu = 1 ∧ nu = 0 then 2 * μ / r ^ 3
    else if mu = 0 ∧ nu = 1 then -(2 * μ / r ^ 3) else 0
  else 0
theorem rnFieldStrengthUpDeriv_def (μ r : ℝ) (alpha mu nu : Fin 4) :
    rnFieldStrengthUpDeriv μ r alpha mu nu =
      if alpha = 1 then
        if mu = 1 ∧ nu = 0 then 2 * μ / r ^ 3
        else if mu = 0 ∧ nu = 1 then -(2 * μ / r ^ 3) else 0
      else 0 := by unfold rnFieldStrengthUpDeriv; rfl

/-- Analytic radial derivative $\partial_r F^{\mu\nu}$ on the $\mathrm{RN\text{-}AdS}_4$
exterior ($r \ne 0$, $f(r) \ne 0$). -/
theorem hasDerivAt_rnFieldStrengthUp {μ r : ℝ} (hr : r ≠ 0) (hf : rnBlackening μ r ≠ 0)
    (mu nu : Fin 4) :
    HasDerivAt (fun s ↦ rnFieldStrengthUp μ s mu nu) (rnFieldStrengthUpDeriv μ r 1 mu nu) r := by
  refine HasDerivAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [eventually_ne_nhds hr,
      (hasDerivAt_rnBlackening hr).continuousAt.eventually_ne hf] with s hs hfs
    exact rnFieldStrengthUp_eq hs hfs mu nu)
  rw [rnFieldStrengthUpDeriv_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have hd : HasDerivAt (fun s : ℝ ↦ μ / s ^ 2) (-(2 * μ / r ^ 3)) r :=
    ((hasDerivAt_const r μ).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)).congr_deriv
      (by push_cast; field_simp [hr]; ring)
  by_cases h10 : mu = 1 ∧ nu = 0
  · rw [show (fun s ↦ if mu = 1 ∧ nu = 0 then -(μ / s ^ 2)
          else if mu = 0 ∧ nu = 1 then μ / s ^ 2 else (0 : ℝ)) = fun s ↦ -(μ / s ^ 2) from
        funext fun s ↦ ite_eq_left_iff.mpr fun h ↦ absurd h10 h,
      ite_eq_left_iff.mpr fun h ↦ absurd h10 h]
    exact hd.neg.congr_deriv (by ring)
  · by_cases h01 : mu = 0 ∧ nu = 1
    · rw [show (fun s ↦ if mu = 1 ∧ nu = 0 then -(μ / s ^ 2)
            else if mu = 0 ∧ nu = 1 then μ / s ^ 2 else (0 : ℝ)) = fun s ↦ μ / s ^ 2 from
          funext fun s ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10,
              ite_eq_left_iff.mpr fun h ↦ absurd h01 h],
        ite_eq_right_iff.mpr fun h ↦ absurd h h10,
        ite_eq_left_iff.mpr fun h ↦ absurd h01 h]
      exact hd.congr_deriv (by ring)
    · rw [show (fun s ↦ if mu = 1 ∧ nu = 0 then -(μ / s ^ 2)
            else if mu = 0 ∧ nu = 1 then μ / s ^ 2 else (0 : ℝ)) = fun _ ↦ (0 : ℝ) from
          funext fun s ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10,
              ite_eq_right_iff.mpr fun h ↦ absurd h h01],
        ite_eq_right_iff.mpr fun h ↦ absurd h h10,
        ite_eq_right_iff.mpr fun h ↦ absurd h h01]
      exact hasDerivAt_const r (0 : ℝ)

/-- 4D covariant divergence $\nabla_\mu F^{\mu\nu} = \partial_\mu F^{\mu\nu} +
\Gamma^\mu_{\mu\alpha} F^{\alpha\nu} + \Gamma^\nu_{\mu\alpha} F^{\mu\alpha}$ in planar static
coordinates. -/
def rnMaxwellDiv (μ r : ℝ) (nu : Fin 4) : ℝ :=
  ∑ mu : Fin 4, rnFieldStrengthUpDeriv μ r mu mu nu +
    ∑ mu : Fin 4, ∑ a : Fin 4,
      planarStaticChristoffel (rnBlackening μ r) (rnBlackeningDeriv μ r) r mu mu a *
        rnFieldStrengthUp μ r a nu +
    ∑ mu : Fin 4, ∑ a : Fin 4,
      planarStaticChristoffel (rnBlackening μ r) (rnBlackeningDeriv μ r) r nu mu a *
        rnFieldStrengthUp μ r mu a
theorem rnMaxwellDiv_def (μ r : ℝ) (nu : Fin 4) : rnMaxwellDiv μ r nu =
    ∑ mu : Fin 4, rnFieldStrengthUpDeriv μ r mu mu nu +
      ∑ mu : Fin 4, ∑ a : Fin 4,
        planarStaticChristoffel (rnBlackening μ r) (rnBlackeningDeriv μ r) r mu mu a *
          rnFieldStrengthUp μ r a nu +
      ∑ mu : Fin 4, ∑ a : Fin 4,
        planarStaticChristoffel (rnBlackening μ r) (rnBlackeningDeriv μ r) r nu mu a *
          rnFieldStrengthUp μ r mu a := by unfold rnMaxwellDiv; rfl

/-- **4D Vacuum Maxwell Divergence**: on the planar $\mathrm{RN\text{-}AdS}_4$
black brane ($r \ne 0$, $f(r) \ne 0$), both the density-divergence law
$\partial_r (\sqrt{-g} F^{r\nu}) = 0$ and the full 4D Christoffel covariant divergence
$\nabla_\mu F^{\mu\nu} = 0$ hold for every $\nu \in \{0, 1, 2, 3\}$. -/
theorem rn_maxwell_divergence_zero {μ r : ℝ} (hr : r ≠ 0) (hf : rnBlackening μ r ≠ 0)
    (nu : Fin 4) :
    HasDerivAt (fun s ↦ s ^ 2 * rnFieldStrengthUp μ s 1 nu) 0 r ∧
      rnMaxwellDiv μ r nu = 0 := by
  constructor
  · have hconst : ∀ᶠ s in nhds r,
        s ^ 2 * rnFieldStrengthUp μ s 1 nu = if nu = 0 then -μ else 0 := by
      filter_upwards [eventually_ne_nhds hr,
        (hasDerivAt_rnBlackening hr).continuousAt.eventually_ne hf] with s hs hfs
      rw [rnFieldStrengthUp_eq hs hfs]
      fin_cases nu <;> simp; field_simp [hs]
    exact (hasDerivAt_const r (if nu = 0 then -μ else 0)).congr_of_eventuallyEq hconst
  · rw [rnMaxwellDiv_def]
    simp_rw [planarStaticChristoffel_eq_explicit hf hr, rnFieldStrengthUp_eq hr hf,
      rnFieldStrengthUpDeriv_def, Fin.sum_univ_four]
    fin_cases nu <;> simp [planarStaticChristoffelExplicit]; field_simp [hr, hf]; ring

/-- Maxwell flux density $\sqrt{-g} F^{rt} = r^2 g^{rr} g^{tt} F_{rt}$. -/
def rnMaxwellVacuumFlux (μ r : ℝ) : ℝ :=
  r ^ 2 * ∑ a : Fin 4, ∑ b : Fin 4, planarStaticInvMetric (rnBlackening μ r) r 1 a *
    planarStaticInvMetric (rnBlackening μ r) r 0 b * rnFieldStrength μ r a b
theorem rnMaxwellVacuumFlux_def (μ r : ℝ) : rnMaxwellVacuumFlux μ r = r ^ 2 * ∑ a : Fin 4,
    ∑ b : Fin 4, planarStaticInvMetric (rnBlackening μ r) r 1 a * planarStaticInvMetric
      (rnBlackening μ r) r 0 b * rnFieldStrength μ r a b := by unfold rnMaxwellVacuumFlux; rfl

/-- Simplification $\sqrt{-g} F^{rt} = -\mu$ when $f(r) \ne 0$. -/
theorem rnMaxwellVacuumFlux_eq {μ r : ℝ} (hr : r ≠ 0) (hf : rnBlackening μ r ≠ 0) :
    rnMaxwellVacuumFlux μ r = -μ := by
  rw [rnMaxwellVacuumFlux_def, Fin.sum_univ_four]
  simp [planarStaticInvMetric_apply, rnFieldStrength_def, rnGaugePotentialDeriv_def]
  field_simp [hr, hf]

/-- Maxwell vacuum equation of motion $\partial_r (\sqrt{-g} F^{rt}) = 0$ on $r \ne 0$. -/
theorem hasDerivAt_rnMaxwellVacuum (μ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s ↦ s ^ 2 * (-(μ / s ^ 2))) 0 r :=
  (hasDerivAt_const r (-μ)).congr_of_eventuallyEq
    (Filter.Eventually.mono (eventually_ne_nhds hr) fun s hs ↦ by field_simp [hs])

/-- Mixed Maxwell stress-energy tensor
$(T_F)^\mu{}_\nu = F^{\mu\rho} F_{\nu\rho} - \frac{1}{4} \delta^\mu_\nu F^2$. -/
def maxwellStressMixed (gInv : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → ℝ)
    (mu nu : Fin 4) : ℝ :=
  (∑ a : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, gInv mu a * F a ρ * gInv ρ σ * F nu σ) -
    (1 / 4 : ℝ) * (if mu = nu then 1 else 0) *
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, gInv a ρ * gInv b σ * F a b * F ρ σ)
theorem maxwellStressMixed_def (gInv : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → ℝ)
    (mu nu : Fin 4) : maxwellStressMixed gInv F mu nu =
      (∑ a : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, gInv mu a * F a ρ * gInv ρ σ * F nu σ) -
      (1 / 4 : ℝ) * (if mu = nu then 1 else 0) * (∑ a : Fin 4, ∑ b : Fin 4, ∑ ρ : Fin 4,
        ∑ σ : Fin 4, gInv a ρ * gInv b σ * F a b * F ρ σ) := by unfold maxwellStressMixed; rfl

/-- Mixed Maxwell stress-energy tensor $(T_F)^\mu{}_\nu$ in Poincaré coordinates. -/
def rnMaxwellStressMixed (μ r : ℝ) (mu nu : Fin 4) : ℝ :=
  maxwellStressMixed (planarStaticInvMetric (rnBlackening μ r) r) (rnFieldStrength μ r) mu nu
theorem rnMaxwellStressMixed_def (μ r : ℝ) (mu nu : Fin 4) : rnMaxwellStressMixed μ r mu nu =
    maxwellStressMixed (planarStaticInvMetric (rnBlackening μ r) r)
      (rnFieldStrength μ r) mu nu := by unfold rnMaxwellStressMixed; rfl

/-- Exact components of $(T_F)^\mu{}_\nu$ on the $\mathrm{RN\text{-}AdS}_4$ black brane. -/
theorem rnMaxwellStressMixed_eq {μ r : ℝ} (hr : r ≠ 0) (hf : rnBlackening μ r ≠ 0)
    (mu nu : Fin 4) : rnMaxwellStressMixed μ r mu nu =
      if mu = 0 ∧ nu = 0 ∨ mu = 1 ∧ nu = 1 then -(μ ^ 2 / (2 * r ^ 4))
      else if mu = 2 ∧ nu = 2 ∨ mu = 3 ∧ nu = 3 then μ ^ 2 / (2 * r ^ 4) else 0 := by
  rw [rnMaxwellStressMixed_def, maxwellStressMixed_def]; simp_rw [planarStaticInvMetric_apply,
    rnFieldStrength_def, rnGaugePotentialDeriv_def, Fin.sum_univ_four]
  fin_cases mu <;> fin_cases nu <;> simp <;> field_simp [hr, hf] <;> ring

/-- Coordinate partial derivatives $\partial_\alpha (T_F)^\mu{}_\nu$ of the static background
Maxwell stress-energy tensor (nonzero only for $\alpha = 1$). -/
def rnMaxwellStressMixedDeriv (μ r : ℝ) (alpha mu nu : Fin 4) : ℝ :=
  if alpha = 1 then
    if mu = 0 ∧ nu = 0 ∨ mu = 1 ∧ nu = 1 then 2 * μ ^ 2 / r ^ 5
    else if mu = 2 ∧ nu = 2 ∨ mu = 3 ∧ nu = 3 then -(2 * μ ^ 2 / r ^ 5) else 0
  else 0
theorem rnMaxwellStressMixedDeriv_def (μ r : ℝ) (alpha mu nu : Fin 4) :
    rnMaxwellStressMixedDeriv μ r alpha mu nu =
      if alpha = 1 then
        if mu = 0 ∧ nu = 0 ∨ mu = 1 ∧ nu = 1 then 2 * μ ^ 2 / r ^ 5
        else if mu = 2 ∧ nu = 2 ∨ mu = 3 ∧ nu = 3 then -(2 * μ ^ 2 / r ^ 5) else 0
      else 0 := by unfold rnMaxwellStressMixedDeriv; rfl

/-- Analytic radial derivative $\partial_r (T_F)^\mu{}_\nu$ on the $\mathrm{RN\text{-}AdS}_4$
exterior ($r \ne 0$, $f(r) \ne 0$). -/
theorem hasDerivAt_rnMaxwellStressMixed {μ r : ℝ} (hr : r ≠ 0) (hf : rnBlackening μ r ≠ 0)
    (mu nu : Fin 4) :
    HasDerivAt (fun s ↦ rnMaxwellStressMixed μ s mu nu)
      (rnMaxwellStressMixedDeriv μ r 1 mu nu) r := by
  refine HasDerivAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [eventually_ne_nhds hr,
      (hasDerivAt_rnBlackening hr).continuousAt.eventually_ne hf] with s hs hfs
    exact rnMaxwellStressMixed_eq hs hfs mu nu)
  rw [rnMaxwellStressMixedDeriv_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have hd : HasDerivAt (fun s : ℝ ↦ μ ^ 2 / (2 * s ^ 4)) (-(2 * μ ^ 2 / r ^ 5)) r :=
    ((hasDerivAt_const r (μ ^ 2)).fun_div ((hasDerivAt_pow 4 r).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 4 hr))).congr_deriv
      (by push_cast; field_simp [hr]; ring)
  by_cases h01 : mu = 0 ∧ nu = 0 ∨ mu = 1 ∧ nu = 1
  · rw [show (fun s ↦ if mu = 0 ∧ nu = 0 ∨ mu = 1 ∧ nu = 1 then -(μ ^ 2 / (2 * s ^ 4))
          else if mu = 2 ∧ nu = 2 ∨ mu = 3 ∧ nu = 3 then μ ^ 2 / (2 * s ^ 4) else (0 : ℝ)) =
        fun s ↦ -(μ ^ 2 / (2 * s ^ 4)) from
        funext fun s ↦ ite_eq_left_iff.mpr fun h ↦ absurd h01 h,
      ite_eq_left_iff.mpr fun h ↦ absurd h01 h]
    exact hd.neg.congr_deriv (by ring)
  · by_cases h23 : mu = 2 ∧ nu = 2 ∨ mu = 3 ∧ nu = 3
    · rw [show (fun s ↦ if mu = 0 ∧ nu = 0 ∨ mu = 1 ∧ nu = 1 then -(μ ^ 2 / (2 * s ^ 4))
            else if mu = 2 ∧ nu = 2 ∨ mu = 3 ∧ nu = 3 then μ ^ 2 / (2 * s ^ 4) else (0 : ℝ)) =
          fun s ↦ μ ^ 2 / (2 * s ^ 4) from
          funext fun s ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01,
              ite_eq_left_iff.mpr fun h ↦ absurd h23 h],
        ite_eq_right_iff.mpr fun h ↦ absurd h h01,
        ite_eq_left_iff.mpr fun h ↦ absurd h23 h]
      exact hd.congr_deriv (by ring)
    · rw [show (fun s ↦ if mu = 0 ∧ nu = 0 ∨ mu = 1 ∧ nu = 1 then -(μ ^ 2 / (2 * s ^ 4))
            else if mu = 2 ∧ nu = 2 ∨ mu = 3 ∧ nu = 3 then μ ^ 2 / (2 * s ^ 4) else (0 : ℝ)) =
          fun _ ↦ (0 : ℝ) from
          funext fun s ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01,
              ite_eq_right_iff.mpr fun h ↦ absurd h h23],
        ite_eq_right_iff.mpr fun h ↦ absurd h h01,
        ite_eq_right_iff.mpr fun h ↦ absurd h h23]
      exact hasDerivAt_const r (0 : ℝ)

/-- 4D covariant divergence
$\nabla_\mu (T_F)^\mu{}_\nu = \partial_\mu (T_F)^\mu{}_\nu +
\Gamma^\mu_{\mu\alpha} (T_F)^\alpha{}_\nu - \Gamma^\alpha_{\mu\nu} (T_F)^\mu{}_\alpha$
in planar static coordinates. -/
def rnMaxwellStressDiv (μ r : ℝ) (nu : Fin 4) : ℝ :=
  ∑ mu : Fin 4, rnMaxwellStressMixedDeriv μ r mu mu nu +
    ∑ mu : Fin 4, ∑ a : Fin 4,
      planarStaticChristoffel (rnBlackening μ r) (rnBlackeningDeriv μ r) r mu mu a *
        rnMaxwellStressMixed μ r a nu -
    ∑ mu : Fin 4, ∑ a : Fin 4,
      planarStaticChristoffel (rnBlackening μ r) (rnBlackeningDeriv μ r) r a mu nu *
        rnMaxwellStressMixed μ r mu a
theorem rnMaxwellStressDiv_def (μ r : ℝ) (nu : Fin 4) : rnMaxwellStressDiv μ r nu =
    ∑ mu : Fin 4, rnMaxwellStressMixedDeriv μ r mu mu nu +
      ∑ mu : Fin 4, ∑ a : Fin 4,
        planarStaticChristoffel (rnBlackening μ r) (rnBlackeningDeriv μ r) r mu mu a *
          rnMaxwellStressMixed μ r a nu -
      ∑ mu : Fin 4, ∑ a : Fin 4,
        planarStaticChristoffel (rnBlackening μ r) (rnBlackeningDeriv μ r) r a mu nu *
          rnMaxwellStressMixed μ r mu a := by unfold rnMaxwellStressDiv; rfl

/-- **4D Covariant Conservation of the Background Maxwell Stress Tensor (`\label{eq:conservation}`,
$\psi = 0$)**: $\nabla_\mu (T_F)^\mu{}_\nu = 0$ for every $\nu \in \{0, 1, 2, 3\}$ whenever
$r \ne 0$ and $f(r) \ne 0$. -/
theorem rn_maxwell_stress_conservation {μ r : ℝ} (hr : r ≠ 0) (hf : rnBlackening μ r ≠ 0)
    (nu : Fin 4) :
    rnMaxwellStressDiv μ r nu = 0 := by
  rw [rnMaxwellStressDiv_def]
  simp_rw [planarStaticChristoffel_eq_explicit hf hr, rnMaxwellStressMixed_eq hr hf,
    rnMaxwellStressMixedDeriv_def, Fin.sum_univ_four]
  fin_cases nu <;> simp [planarStaticChristoffelExplicit]; field_simp [hr, hf]; ring

/-- **4D Einstein–Maxwell Equations for $\mathrm{RN\text{-}AdS}_4$ (`paper.tex:158`)**:
$G^\mu{}_\nu - 3 \delta^\mu_\nu = \frac{1}{2} (T_F)^\mu{}_\nu$ whenever
$r \ne 0$ and $f(r) \ne 0$. -/
theorem rn_einstein_maxwell {μ r : ℝ} (hr : r ≠ 0) (hf : rnBlackening μ r ≠ 0) (mu nu : Fin 4) :
    planarStaticEinsteinMixed (rnBlackening μ r) (rnBlackeningDeriv μ r)
        (rnBlackeningSecondDeriv μ r) r mu nu -
      3 * (if mu = nu then 1 else 0) = (1 / 2 : ℝ) * rnMaxwellStressMixed μ r mu nu := by
  rw [planarStaticEinsteinMixed_eq hf hr, rnMaxwellStressMixed_eq hr hf, rnBlackening_def,
    rnBlackeningDeriv_def, rnBlackeningSecondDeriv_def]
  fin_cases mu <;> fin_cases nu <;> simp <;> field_simp [hr] <;> ring

/-! ### 2. Hyperboloidal Coordinate Pullback and Background Gauge Stress-Energy -/

/-- Jacobian $J^a{}_b = \partial(t, r, x_1, x_2)_a / \partial(\tau, z, x_1, x_2)_b$ for
$t = \tau - h(z)$, $r = R(z)$ (`paper.tex:207`). -/
def hyperboloidalJacobian (hp Rp : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, -hp, 0, 0], ![0, Rp, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
theorem hyperboloidalJacobian_def (hp Rp : ℝ) : hyperboloidalJacobian hp Rp = Matrix.of
    ![![1, -hp, 0, 0], ![0, Rp, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
  unfold hyperboloidalJacobian; rfl

/-- General hyperboloidal metric matrix. -/
def hyperboloidalMetricGeneral (f R hp Rp : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-f, f * hp, 0, 0], ![f * hp, Rp ^ 2 / f - f * hp ^ 2, 0, 0],
    ![0, 0, R ^ 2, 0], ![0, 0, 0, R ^ 2]]
theorem hyperboloidalMetricGeneral_def (f R hp Rp : ℝ) : hyperboloidalMetricGeneral f R hp Rp =
    Matrix.of ![![-f, f * hp, 0, 0], ![f * hp, Rp ^ 2 / f - f * hp ^ 2, 0, 0],
      ![0, 0, R ^ 2, 0], ![0, 0, 0, R ^ 2]] := by unfold hyperboloidalMetricGeneral; rfl

/-- Pullback $J^T g_{\mathrm{static}} J = g_{\mathrm{hyp}}$. -/
theorem hyperboloidal_metric_pullback_general (f R hp Rp : ℝ) :
    (hyperboloidalJacobian hp Rp)ᵀ * planarStaticMetric f R * hyperboloidalJacobian hp Rp =
      hyperboloidalMetricGeneral f R hp Rp := by
  rw [hyperboloidalJacobian_def, planarStaticMetric_def, hyperboloidalMetricGeneral_def]; ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
    Matrix.of_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Hyperboloidal metric matrix for $R(z) = 1/z$ in terms of `Background.lean` components. -/
def hyperboloidalMetric (μ hp z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![hyperboloidalGtt μ z, hyperboloidalGtz μ hp z, 0, 0],
    ![hyperboloidalGtz μ hp z, hyperboloidalGzz μ hp z, 0, 0],
    ![0, 0, 1 / z ^ 2, 0], ![0, 0, 0, 1 / z ^ 2]]
theorem hyperboloidalMetric_def (μ hp z : ℝ) : hyperboloidalMetric μ hp z = Matrix.of
    ![![hyperboloidalGtt μ z, hyperboloidalGtz μ hp z, 0, 0],
      ![hyperboloidalGtz μ hp z, hyperboloidalGzz μ hp z, 0, 0], ![0, 0, 1 / z ^ 2, 0],
      ![0, 0, 0, 1 / z ^ 2]] := by unfold hyperboloidalMetric; rfl

/-- Analytic derivative $\frac{d}{dz}(1/z) = -1/z^2$ (`paper.tex:218`). -/
theorem hasDerivAt_compactificationRadius {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / x) (-1 / z ^ 2) z := by
  rw [show (fun x : ℝ ↦ 1 / x) = fun x ↦ x⁻¹ from funext one_div]
  exact ((hasDerivAt_id' z).inv hz).congr_deriv (by ring)

/-- Specialization of the metric pullback to $R(z) = 1/z$ and $f = \mathrm{rnBlackening}\ \mu$. -/
theorem hyperboloidal_metric_pullback (μ hp z : ℝ) :
    (hyperboloidalJacobian hp (-1 / z ^ 2))ᵀ * planarStaticMetric (rnBlackening μ (1 / z))
        (1 / z) * hyperboloidalJacobian hp (-1 / z ^ 2) = hyperboloidalMetric μ hp z := by
  rw [hyperboloidal_metric_pullback_general, hyperboloidalMetricGeneral_def,
    hyperboloidalMetric_def, hyperboloidalGtt_def, hyperboloidalGtz_def, hyperboloidalGzz_def,
    hyperboloidalBlackening_def]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring

private lemma det_block2x2_diag2 (a b c d : ℝ) :
    (Matrix.of ![![a, b, 0, 0], ![b, c, 0, 0], ![0, 0, d, 0], ![0, 0, 0, d]]).det =
      (a * c - b ^ 2) * d ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]; simp [fin4_vec2, fin4_vec3]
  simp [Matrix.det_fin_three, fin4_vec2, fin4_vec3,
    show Fin.succ (0 : Fin 3) = 1 from rfl, show Fin.succ (1 : Fin 3) = 2 from rfl,
    show Fin.succ (2 : Fin 3) = 3 from rfl, show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl,
    show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl]; ring

/-- Hyperboloidal metric determinant $-\det g = 1 / z^8$ whenever $\tilde{f}(z) \ne 0$. -/
theorem hyperboloidalMetric_det {μ hp z : ℝ} (hf : hyperboloidalBlackening μ z ≠ 0) :
    -(hyperboloidalMetric μ hp z).det = 1 / z ^ 8 := by
  rw [hyperboloidalMetric_def, det_block2x2_diag2, hyperboloidal_metric_det hf]; ring

/-- Volume element $\sqrt{-g} = 1 / z^4$ for $z > 0$ and $\tilde{f}(z) \ne 0$. -/
theorem sqrt_neg_hyperboloidalMetric_det {μ hp z : ℝ} (hz : 0 < z)
    (hf : hyperboloidalBlackening μ z ≠ 0) :
    Real.sqrt (-(hyperboloidalMetric μ hp z).det) = 1 / z ^ 4 := by
  rw [hyperboloidalMetric_det hf, show (1 / z ^ 8 : ℝ) = (1 / z ^ 4) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- Inverse hyperboloidal metric $g^{\mu\nu}$ for arbitrary $\tilde{f}$ and $h'$. -/
def hyperboloidalInvMetricGeneral (ft hp z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-1 / ft + z ^ 4 * ft * hp ^ 2, z ^ 4 * ft * hp, 0, 0],
    ![z ^ 4 * ft * hp, z ^ 4 * ft, 0, 0], ![0, 0, z ^ 2, 0], ![0, 0, 0, z ^ 2]]
theorem hyperboloidalInvMetricGeneral_def (ft hp z : ℝ) : hyperboloidalInvMetricGeneral ft hp z =
    Matrix.of ![![-1 / ft + z ^ 4 * ft * hp ^ 2, z ^ 4 * ft * hp, 0, 0],
      ![z ^ 4 * ft * hp, z ^ 4 * ft, 0, 0], ![0, 0, z ^ 2, 0], ![0, 0, 0, z ^ 2]] := by
  unfold hyperboloidalInvMetricGeneral; rfl

/-- Component evaluation of `hyperboloidalInvMetricGeneral`. -/
theorem hyperboloidalInvMetricGeneral_apply (ft hp z : ℝ) (mu nu : Fin 4) :
    hyperboloidalInvMetricGeneral ft hp z mu nu =
      if mu = 0 ∧ nu = 0 then -1 / ft + z ^ 4 * ft * hp ^ 2
      else if (mu = 0 ∧ nu = 1) ∨ (mu = 1 ∧ nu = 0) then z ^ 4 * ft * hp
      else if mu = 1 ∧ nu = 1 then z ^ 4 * ft
      else if (mu = 2 ∧ nu = 2) ∨ (mu = 3 ∧ nu = 3) then z ^ 2 else 0 := by
  rw [hyperboloidalInvMetricGeneral_def, Matrix.of_apply]; fin_cases mu <;> fin_cases nu <;> rfl

/-- Symmetry of the inverse hyperboloidal metric $g^{\mu\nu} = g^{\nu\mu}$. -/
theorem hyperboloidalInvMetricGeneral_symm (ft hp z : ℝ) (mu nu : Fin 4) :
    hyperboloidalInvMetricGeneral ft hp z mu nu = hyperboloidalInvMetricGeneral ft hp z nu mu := by
  rw [hyperboloidalInvMetricGeneral_apply, hyperboloidalInvMetricGeneral_apply]
  fin_cases mu <;> fin_cases nu <;> simp

/-- Inverse hyperboloidal metric $g^{\mu\nu}$ for $\mathrm{RN\text{-}AdS}_4$. -/
def hyperboloidalInvMetric (μ hp z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  hyperboloidalInvMetricGeneral (hyperboloidalBlackening μ z) hp z
theorem hyperboloidalInvMetric_def (μ hp z : ℝ) : hyperboloidalInvMetric μ hp z =
    hyperboloidalInvMetricGeneral (hyperboloidalBlackening μ z) hp z := by
  unfold hyperboloidalInvMetric; rfl

/-- Inverse metric identity $g_{\mu\alpha} g^{\alpha\nu} = \delta_\mu^\nu$. -/
theorem hyperboloidalMetric_mul_inv {μ hp z : ℝ} (hz : z ≠ 0)
    (hf : hyperboloidalBlackening μ z ≠ 0) :
    hyperboloidalMetric μ hp z * hyperboloidalInvMetric μ hp z = 1 := by
  rw [hyperboloidalMetric_def, hyperboloidalInvMetric_def, hyperboloidalInvMetricGeneral_def,
    hyperboloidalGtt_def, hyperboloidalGtz_def, hyperboloidalGzz_def]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hz, hf] <;> ring

/-- Reverse inverse metric identity $g^{\mu\alpha} g_{\alpha\nu} = \delta_\mu^\nu$. -/
theorem hyperboloidalInvMetric_mul {μ hp z : ℝ} (hz : z ≠ 0)
    (hf : hyperboloidalBlackening μ z ≠ 0) :
    hyperboloidalInvMetric μ hp z * hyperboloidalMetric μ hp z = 1 := by
  rw [hyperboloidalMetric_def, hyperboloidalInvMetric_def, hyperboloidalInvMetricGeneral_def,
    hyperboloidalGtt_def, hyperboloidalGtz_def, hyperboloidalGzz_def]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hz, hf] <;> ring

/-- Pullback of $A = A_t(1/z)\,dt$ to hyperboloidal coordinates. -/
theorem hyperboloidal_gauge_pullback (μ hp z : ℝ) :
    (hyperboloidalJacobian hp (-1 / z ^ 2))ᵀ.mulVec ![rnGaugePotential μ (1 / z), 0, 0, 0] =
      ![hyperboloidalGaugeTau μ z, hyperboloidalGaugeZ μ hp z, 0, 0] := by
  rw [hyperboloidalJacobian_def, rnGaugePotential_def, hyperboloidalGaugeTau_def,
    hyperboloidalGaugeZ_def]; ext i; rw [Matrix.mulVec_eq_sum, Fin.sum_univ_four]
  fin_cases i <;> simp; ring

/-- Background field strength $F_{\mu\nu}$ in hyperboloidal coordinates ($F_{z\tau} = -\mu$). -/
def hyperboloidalFieldStrength (μ : ℝ) (mu nu : Fin 4) : ℝ :=
  if mu = 1 ∧ nu = 0 then -μ else if mu = 0 ∧ nu = 1 then μ else 0
theorem hyperboloidalFieldStrength_def (μ : ℝ) (mu nu : Fin 4) : hyperboloidalFieldStrength μ mu
    nu = if mu = 1 ∧ nu = 0 then -μ else if mu = 0 ∧ nu = 1 then μ else 0 := by
  unfold hyperboloidalFieldStrength; rfl

/-- Pullback of $F = F_{rt}\,dr \wedge dt$ gives $F_{z\tau} = -\mu$. -/
theorem hyperboloidalFieldStrength_eq_pullback {μ hp z : ℝ} (hz : z ≠ 0) :
    (hyperboloidalJacobian hp (-1 / z ^ 2))ᵀ * Matrix.of (rnFieldStrength μ (1 / z)) *
        hyperboloidalJacobian hp (-1 / z ^ 2) = Matrix.of (hyperboloidalFieldStrength μ) := by
  rw [hyperboloidalJacobian_def]; ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
    rnFieldStrength_def, rnGaugePotentialDeriv_def, hyperboloidalFieldStrength_def]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hz]; ring

/-- Curl verification $F_{z\tau} = \partial_z A_\tau - \partial_\tau A_z = -\mu$. -/
theorem hyperboloidalFieldStrength_z_tau (μ hp z τ : ℝ) :
    HasDerivAt (hyperboloidalGaugeTau μ) (-μ) z ∧ HasDerivAt (fun _ : ℝ ↦
      hyperboloidalGaugeZ μ hp z) 0 τ ∧ hyperboloidalFieldStrength μ 1 0 = -μ :=
  ⟨hasDerivAt_hyperboloidalGaugeTau μ z, hasDerivAt_const τ _,
    by rw [hyperboloidalFieldStrength_def]; simp⟩

/-- Mixed background Maxwell stress-energy tensor $(T_F)^\mu{}_\nu$ in hyperboloidal coords. -/
def hyperboloidalMaxwellStressMixed (μ hp z : ℝ) (mu nu : Fin 4) : ℝ :=
  maxwellStressMixed (hyperboloidalInvMetric μ hp z) (hyperboloidalFieldStrength μ) mu nu
theorem hyperboloidalMaxwellStressMixed_def (μ hp z : ℝ) (mu nu : Fin 4) :
    hyperboloidalMaxwellStressMixed μ hp z mu nu = maxwellStressMixed
      (hyperboloidalInvMetric μ hp z) (hyperboloidalFieldStrength μ) mu nu := by
  unfold hyperboloidalMaxwellStressMixed; rfl

/-- Background Maxwell energy density $-\sqrt{-g}\,(T_F)^\tau{}_\tau = \mu^2 / 2$
(`paper.tex:289-291`). -/
theorem hyperboloidalMaxwellEnergyDensity {μ hp z : ℝ} (hz : z ≠ 0)
    (hf : hyperboloidalBlackening μ z ≠ 0) :
    -(1 / z ^ 4) * hyperboloidalMaxwellStressMixed μ hp z 0 0 = μ ^ 2 / 2 := by
  rw [hyperboloidalMaxwellStressMixed_def, maxwellStressMixed_def, hyperboloidalInvMetric_def]
  simp [hyperboloidalInvMetricGeneral_apply, hyperboloidalFieldStrength_def, Fin.sum_univ_four]
  field_simp [hz, hf]; ring

/-! ### 3. Schwarzschild-$\mathrm{AdS}_4$ ($\mu \to 0$) Limit of $\gamma(z)$ -/

/-- Exact Schwarzschild-$\mathrm{AdS}_4$ ($\mu = 0$) evaluation: with $\tilde{f}_0(z) =
(1 - z)(1 + z + z^2)/z^2$ and $h_0'(z) = -\frac{1}{3(1 - z)}$, the hyperboloidal shift factor
equals $z^2 \tilde{f}_0(z) h_0'(z) = -(1 + z + z^2)/3$ (`paper.tex:227`). -/
theorem schwarzschildAdS_shiftPoly_eq {z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    z ^ 2 * hyperboloidalBlackening 0 z * (-1 / (3 * (1 - z))) = -(1 + z + z ^ 2) / 3 := by
  have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [hyperboloidalBlackening_eq_factor 0 hz0, blackeningCubicFactor_def]
  field_simp [hz0, h1mz]; ring

/-- Asymptotic limit of the hyperboloidal shift polynomial as $z_c \to +\infty$:
$\gamma(z; z_c) \to -(1 + z + z^2)/3$ (`paper.tex:227`). -/
theorem tendsto_hyperboloidalShiftPoly_atTop (z : ℝ) :
    Filter.Tendsto (fun zc : ℝ ↦ hyperboloidalShiftPoly zc z) Filter.atTop
      (nhds (-(1 + z + z ^ 2) / 3)) := by
  have hinv1 : Filter.Tendsto (fun zc : ℝ ↦ zc⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hinv2 : Filter.Tendsto (fun zc : ℝ ↦ (zc ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    simpa [inv_pow] using hinv1.pow 2
  have hp1 : Filter.Tendsto
      (fun zc : ℝ ↦ 1 + (1 + zc⁻¹) * z + (1 + zc⁻¹ + (zc ^ 2)⁻¹) * z ^ 2)
      Filter.atTop (nhds (1 + z + z ^ 2)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := (1 : ℝ))).add hinv1).mul_const z)).add
      ((((tendsto_const_nhds (x := (1 : ℝ))).add hinv1).add hinv2).mul_const (z ^ 2))
    simpa only [add_zero, one_mul] using h
  have hp2 : Filter.Tendsto
      (fun zc : ℝ ↦ 1 + (zc ^ 2)⁻¹ + 2 * (zc⁻¹ + (zc ^ 2)⁻¹) * z)
      Filter.atTop (nhds 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv2).add
      (((hinv1.add hinv2).const_mul 2).mul_const z)
    simpa only [add_zero, mul_zero, zero_mul] using h
  have hd1 : Filter.Tendsto (fun zc : ℝ ↦ 3 + 2 * zc⁻¹ + (zc ^ 2)⁻¹)
      Filter.atTop (nhds 3) := by
    have h := ((tendsto_const_nhds (x := (3 : ℝ))).add (hinv1.const_mul 2)).add hinv2
    simpa only [mul_zero, add_zero] using h
  have hd2 : Filter.Tendsto (fun zc : ℝ ↦ 1 + 2 * zc⁻¹ + 3 * (zc ^ 2)⁻¹)
      Filter.atTop (nhds 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv1.const_mul 2)).add (hinv2.const_mul 3)
    simpa only [mul_zero, add_zero] using h
  have hrat : Filter.Tendsto (fun zc : ℝ ↦
      -((1 + (1 + zc⁻¹) * z + (1 + zc⁻¹ + (zc ^ 2)⁻¹) * z ^ 2) *
          (1 + (zc ^ 2)⁻¹ + 2 * (zc⁻¹ + (zc ^ 2)⁻¹) * z)) /
        ((3 + 2 * zc⁻¹ + (zc ^ 2)⁻¹) * (1 + 2 * zc⁻¹ + 3 * (zc ^ 2)⁻¹)))
      Filter.atTop (nhds (-(1 + z + z ^ 2) / 3)) := by
    convert (hp1.mul hp2).neg.div (hd1.mul hd2) (by norm_num) using 1
    ring_nf
  refine hrat.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with zc hzc
  rw [hyperboloidalShiftPoly_def]
  have hdA : 3 * zc ^ 2 + 2 * zc + 1 ≠ 0 := by positivity
  have hdB : zc ^ 2 + 2 * zc + 3 ≠ 0 := by positivity
  have hdA' : 3 + 2 * zc⁻¹ + (zc ^ 2)⁻¹ ≠ 0 := by positivity
  have hdB' : 1 + 2 * zc⁻¹ + 3 * (zc ^ 2)⁻¹ ≠ 0 := by positivity
  field_simp [hzc.ne', hdA, hdB, hdA', hdB']

/-- Divergence of the Cauchy horizon location $z_c(\mu) \to +\infty$ in the uncharged
Schwarzschild-$\mathrm{AdS}_4$ limit $\mu \to 0$ (`paper.tex:227`). -/
theorem tendsto_cauchyHorizonZ_zero :
    Filter.Tendsto cauchyHorizonZ (nhdsWithin 0 ({0}ᶜ)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  set B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hε : 0 < Real.sqrt (4 / B) := Real.sqrt_pos.mpr (div_pos (by norm_num) hB)
  have hmem : Metric.ball (0 : ℝ) (Real.sqrt (4 / B)) ∩ ({0}ᶜ : Set ℝ) ∈
      nhdsWithin (0 : ℝ) ({0}ᶜ) :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hε)) self_mem_nhdsWithin
  filter_upwards [hmem] with μ hμ
  have hμne : μ ≠ 0 := hμ.2
  have hμsq_pos : 0 < μ ^ 2 := sq_pos_of_ne_zero hμne
  have hdist : |μ| < Real.sqrt (4 / B) := by simpa [Metric.mem_ball, Real.dist_eq] using hμ.1
  have hμsq_lt : μ ^ 2 < 4 / B := by
    have hsq : |μ| ^ 2 < Real.sqrt (4 / B) ^ 2 :=
      pow_lt_pow_left₀ hdist (abs_nonneg μ) (by decide)
    rw [sq_abs, Real.sq_sqrt (div_nonneg (by norm_num) hB.le)] at hsq
    exact hsq
  have hroot := isCauchyHorizonRoot_cauchyHorizonZ hμne
  have hzc_pos : 0 < cauchyHorizonZ μ := pos_of_isCauchyHorizonRoot hroot
  have hcub := isCauchyHorizonRoot_iff.mp hroot
  have h4_lt : 4 * cauchyHorizonZ μ ^ 2 < μ ^ 2 * cauchyHorizonZ μ ^ 3 := by linarith
  have h4_lt' : 4 < μ ^ 2 * cauchyHorizonZ μ := by
    nlinarith [sq_pos_of_pos hzc_pos]
  have hB_lt : μ ^ 2 * B < 4 := (lt_div_iff₀ hB).mp hμsq_lt
  have hB_lt_zc : B < cauchyHorizonZ μ := by nlinarith
  exact le_trans (le_max_left M 1) hB_lt_zc.le

/-- **Schwarzschild-$\mathrm{AdS}_4$ Limit of $\gamma(z)$ (`paper.tex:227`)**: as $\mu \to 0$
($\mu \ne 0$), the Cauchy-horizon-regularized shift polynomial $\gamma(z; z_c(\mu))$ converges
pointwise to the Schwarzschild-$\mathrm{AdS}_4$ value $-(1 + z + z^2)/3$. -/
theorem tendsto_hyperboloidalShiftPoly_mu_zero (z : ℝ) :
    Filter.Tendsto (fun μ : ℝ ↦ hyperboloidalShiftPoly (cauchyHorizonZ μ) z)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (-(1 + z + z ^ 2) / 3)) :=
  (tendsto_hyperboloidalShiftPoly_atTop z).comp tendsto_cauchyHorizonZ_zero

end Papers.arxiv_2503_05871
