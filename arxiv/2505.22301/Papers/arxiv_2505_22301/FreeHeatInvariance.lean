module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Critical
   ageing correlators from Schrödinger-invariance", arXiv:2505.22301 (v2),
   https://arxiv.org/abs/2505.22301, DOI: https://doi.org/10.1088/1751-8121/ae2075. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_22301.SchrodingerSymmetry

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Free Schrödinger / Heat Equation Invariance and Time-Power Conjugation

Formalizes invariance of the 1D free Schrödinger / heat operator $(2 \mathcal{M} \partial_t -
\partial_r^2) \varphi = 0$ under $\mathfrak{sch}(1)$ (Section 2.2, lines 407–409) and the
far-from-equilibrium time-power change of representation $e^{\xi \ln t} G e^{-\xi \ln t}$
(Section 2.3, Equations `(2.9)` and `(2.10)`, lines 454–468) from Malte Henkel and Stoimen
Stoimenov, *Critical ageing correlators from Schrödinger-invariance* (`arXiv:2505.22301v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_22301.freeSchrodingerOp1D`: differential operator
  `2 * M * ∂_t f - ∂_r^2 f`.
* `freeSchrodingerOp1D_preserves_schrodingerXNegOne`, `_XZero`, `_XOne`, `_Y`, `_M0`,
  `freeSchrodingerOp1D_schrodingerXOne_sol_iff`: dynamical symmetry of the free Schrödinger / heat
  equation, including the exact `δ = 1/4` threshold for `X_1`.
* `Papers.arxiv_2505_22301.heatKernel1D`, `freeSchrodingerOp1D_heatKernel1D`: fundamental
  solution `t^(-1/2) * exp(-M r^2 / (2 t))`.
* `Papers.arxiv_2505_22301.conjByTimeRpow`, `conjByTimeRpow_schrodingerX*`,
  `conjByTimeRpow_schrodingerY`, `conjByTimeRpow_schrodingerX_eq_expLog`: non-equilibrium
  representation conjugation Eq. `(2.9)` and shifted generators Eq. `(2.10)`.

## Source correspondence

* `stoimenov15-correlateur-arxiv.tex`:
  - Section 2.2 (lines 407–409): invariance of `(2 M ∂_t - ∂_r^2) φ = 0` under `sch(1)`.
  - Section 2.3, Equations `(2.9)` and `(2.10)` (lines 454–468): representation conjugation
    `e^{ξ ln t} X_n^{equi} e^{-ξ ln t}`, giving `δ_eff = δ - ξ` in `X_0` and
    `X_{-1} = -∂_t + ξ / t`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22301

/-- 1D free Schrödinger / heat operator `(2 M ∂_t - ∂_r^2) f` from source line 407. -/
def freeSchrodingerOp1D (M : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  2 * M * deriv (fun τ ↦ f τ r) t - deriv (deriv (f t)) r

theorem freeSchrodingerOp1D_def (M : ℝ) (f : ℝ → ℝ → ℝ) :
    freeSchrodingerOp1D M f = fun t r ↦
      2 * M * deriv (fun τ ↦ f τ r) t - deriv (deriv (f t)) r := by
  funext t r; rfl

@[simp]
theorem freeSchrodingerOp1D_apply (M : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) :
    freeSchrodingerOp1D M f t r = 2 * M * deriv (fun τ ↦ f τ r) t - deriv (deriv (f t)) r := by
  rfl

/-! ### Private partial-derivative helpers for `freeSchrodingerOp1D` -/

private lemma isOpen_posTime : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
  isOpen_Ioi.prod isOpen_univ

private lemma contDiffAt_of_contDiffOn {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ContDiffAt ℝ n (Function.uncurry f) (t, r) :=
  hf.contDiffAt (isOpen_posTime.mem_nhds ⟨ht, trivial⟩)

private lemma differentiableAt_uncurry_of_contDiffOn {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    DifferentiableAt ℝ (Function.uncurry f) (t, r) :=
  (contDiffAt_of_contDiffOn hf ht r).differentiableAt (by positivity)

private lemma hasDerivAt_t {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun τ ↦ f τ r) (deriv (fun τ ↦ f τ r) t) t :=
  (TauCeti.hasDerivAt_parameterCurve_uncurry
    (differentiableAt_uncurry_of_contDiffOn hf ht r)).differentiableAt.hasDerivAt

private lemma hasDerivAt_r {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun x ↦ f t x) (deriv (fun x ↦ f t x) r) r :=
  (TauCeti.hasDerivAt_timeSlice_uncurry
    (differentiableAt_uncurry_of_contDiffOn hf ht r)).differentiableAt.hasDerivAt

private lemma contDiffOn_dt {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ)) :
    ContDiffOn ℝ m (Function.uncurry fun t r ↦ deriv (fun τ ↦ f τ r) t)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
  have hfd : ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    ((hf.fderiv_of_isOpen isOpen_posTime (by rw [hcast])).clm_apply contDiffOn_const)
  refine hfd.congr fun p hp ↦ ?_
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.contDiffAt (isOpen_posTime.mem_nhds hp)).differentiableAt (by positivity)
  exact (TauCeti.hasDerivAt_parameterCurve_uncurry hdiff).deriv

private lemma contDiffOn_dr {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ)) :
    ContDiffOn ℝ m (Function.uncurry fun t r ↦ deriv (fun x ↦ f t x) r)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
  have hfd : ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    ((hf.fderiv_of_isOpen isOpen_posTime (by rw [hcast])).clm_apply contDiffOn_const)
  refine hfd.congr fun p hp ↦ ?_
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.contDiffAt (isOpen_posTime.mem_nhds hp)).differentiableAt (by positivity)
  exact (TauCeti.hasDerivAt_timeSlice_uncurry hdiff).deriv

private lemma deriv_tr_eq_rt {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    deriv (fun τ ↦ deriv (fun x ↦ f τ x) r) t =
      deriv (fun x ↦ deriv (fun τ ↦ f τ x) t) r := by
  have hca : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry f) (t, r) := by
    simpa using contDiffAt_of_contDiffOn hf ht r
  simpa [Function.uncurry] using deriv_deriv_comm hca

private lemma deriv_rrt_eq_trr {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    deriv (fun x ↦ deriv (fun y ↦ deriv (fun τ ↦ f τ y) t) x) r =
      deriv (fun τ ↦ deriv (deriv (f τ)) r) t := by
  have hf2 : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ) :=
    hf.of_le (by norm_num)
  have hcongr : (fun x ↦ deriv (fun y ↦ deriv (fun τ ↦ f τ y) t) x) =
      fun x ↦ deriv (fun τ ↦ deriv (fun y ↦ f τ y) x) t :=
    funext fun x ↦ (deriv_tr_eq_rt hf2 ht x).symm
  rw [hcongr]
  exact (deriv_tr_eq_rt (contDiffOn_dr (m := 2) hf) ht r).symm

private lemma deriv_t_freeSchrodingerOp1D {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M : ℝ) :
    deriv (fun τ ↦ freeSchrodingerOp1D M f τ r) t =
      2 * M * deriv (fun τ ↦ deriv (fun s ↦ f s r) τ) t -
        deriv (fun τ ↦ deriv (deriv (f τ)) r) t := by
  have h1 := (hasDerivAt_t (m := 1) (contDiffOn_dt (m := 2) hf) ht r).const_mul (2 * M)
  have h2 := hasDerivAt_t (m := 0) (contDiffOn_dr (m := 1) (contDiffOn_dr (m := 2) hf)) ht r
  exact ((h1.sub h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by simp [freeSchrodingerOp1D_apply])).deriv

private lemma deriv_r_freeSchrodingerOp1D {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M : ℝ) :
    deriv (fun x ↦ freeSchrodingerOp1D M f t x) r =
      2 * M * deriv (fun x ↦ deriv (fun τ ↦ f τ x) t) r -
        deriv (fun x ↦ deriv (deriv (f t)) x) r := by
  have h1 := (hasDerivAt_r (m := 1) (contDiffOn_dt (m := 2) hf) ht r).const_mul (2 * M)
  have h2 := hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) (contDiffOn_dr (m := 2) hf)) ht r
  exact ((h1.sub h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [freeSchrodingerOp1D_apply])).deriv

private lemma deriv_t_xNegOne {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (fun τ ↦ schrodingerX (-1) M δ f τ r) t =
      -deriv (fun τ ↦ deriv (fun s ↦ f s r) τ) t := by
  have hd := (hasDerivAt_t (m := 0) (contDiffOn_dt (m := 1) hf) ht r).neg
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
    simp [schrodingerX_neg_one])).deriv

private lemma deriv_r_xNegOne {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (fun x ↦ schrodingerX (-1) M δ f t x) r =
      -deriv (fun x ↦ deriv (fun τ ↦ f τ x) t) r := by
  have hd := (hasDerivAt_r (m := 0) (contDiffOn_dt (m := 1) hf) ht r).neg
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    simp [schrodingerX_neg_one])).deriv

private lemma deriv_t_xZero {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (fun τ ↦ schrodingerX 0 M δ f τ r) t =
      -deriv (fun τ ↦ f τ r) t - t * deriv (fun τ ↦ deriv (fun s ↦ f s r) τ) t
        - (1 / 2) * r * deriv (fun τ ↦ deriv (fun x ↦ f τ x) r) t
        - δ * deriv (fun τ ↦ f τ r) t := by
  have h1 := (hasDerivAt_id t).neg.mul (hasDerivAt_t (m := 0) (contDiffOn_dt (m := 1) hf) ht r)
  have h2 := (hasDerivAt_t (m := 0) (contDiffOn_dr (m := 1) hf) ht r).const_mul ((1 / 2 : ℝ) * r)
  have h3 := (hasDerivAt_t (m := 1) hf ht r).const_mul δ
  have hall : HasDerivAt (fun τ ↦ schrodingerX 0 M δ f τ r) _ t :=
    ((h1.sub h2).sub h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [schrodingerX_zero])
  rw [hall.deriv]; simp only [Pi.neg_apply, id_eq]; ring

private lemma deriv_r_xZero {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (fun x ↦ schrodingerX 0 M δ f t x) r =
      -t * deriv (fun x ↦ deriv (fun τ ↦ f τ x) t) r
        - (1 / 2) * deriv (fun x ↦ f t x) r - (1 / 2) * r * deriv (deriv (f t)) r
        - δ * deriv (fun x ↦ f t x) r := by
  have h1 := (hasDerivAt_r (m := 0) (contDiffOn_dt (m := 1) hf) ht r).const_mul (-t)
  have h2 := ((hasDerivAt_id r).const_mul (1 / 2 : ℝ)).mul
    (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hf) ht r)
  have h3 := (hasDerivAt_r (m := 1) hf ht r).const_mul δ
  have hall : HasDerivAt (fun x ↦ schrodingerX 0 M δ f t x) _ r :=
    ((h1.sub h2).sub h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [schrodingerX_zero])
  rw [hall.deriv]; simp only [id_eq]; ring

private lemma deriv_t_xOne {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (fun τ ↦ schrodingerX 1 M δ f τ r) t =
      -2 * t * deriv (fun τ ↦ f τ r) t - t ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ f s r) τ) t
        - r * deriv (fun x ↦ f t x) r - t * r * deriv (fun τ ↦ deriv (fun x ↦ f τ x) r) t
        - 2 * δ * f t r - 2 * δ * t * deriv (fun τ ↦ f τ r) t
        - (1 / 2) * M * r ^ 2 * deriv (fun τ ↦ f τ r) t := by
  have h1 := (hasDerivAt_pow 2 t).neg.mul (hasDerivAt_t (m := 0) (contDiffOn_dt (m := 1) hf) ht r)
  have h2 := ((hasDerivAt_id t).mul_const r).mul
    (hasDerivAt_t (m := 0) (contDiffOn_dr (m := 1) hf) ht r)
  have h3 := ((hasDerivAt_id t).const_mul (2 * δ)).mul (hasDerivAt_t (m := 1) hf ht r)
  have h4 := (hasDerivAt_t (m := 1) hf ht r).const_mul ((1 / 2 : ℝ) * M * r ^ 2)
  have hall : HasDerivAt (fun τ ↦ schrodingerX 1 M δ f τ r) _ t :=
    (((h1.sub h2).sub h3).sub h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [schrodingerX_one])
  rw [hall.deriv]; simp only [Pi.neg_apply, id_eq, Nat.cast_ofNat]; ring

private lemma deriv_r_xOne {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (fun x ↦ schrodingerX 1 M δ f t x) r =
      -t ^ 2 * deriv (fun x ↦ deriv (fun τ ↦ f τ x) t) r
        - t * deriv (fun x ↦ f t x) r - t * r * deriv (deriv (f t)) r
        - 2 * δ * t * deriv (fun x ↦ f t x) r
        - M * r * f t r - (1 / 2) * M * r ^ 2 * deriv (fun x ↦ f t x) r := by
  have h1 := (hasDerivAt_r (m := 0) (contDiffOn_dt (m := 1) hf) ht r).const_mul (-(t ^ 2))
  have h2 := ((hasDerivAt_id r).const_mul t).mul
    (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hf) ht r)
  have h3 := (hasDerivAt_r (m := 1) hf ht r).const_mul (2 * δ * t)
  have h4 := ((hasDerivAt_pow 2 r).const_mul ((1 / 2 : ℝ) * M)).mul
    (hasDerivAt_r (m := 1) hf ht r)
  have hall : HasDerivAt (fun x ↦ schrodingerX 1 M δ f t x) _ r :=
    (((h1.sub h2).sub h3).sub h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [schrodingerX_one])
  rw [hall.deriv]; simp only [id_eq, Nat.cast_ofNat]; ring

private lemma deriv_t_yFalse {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M : ℝ) :
    deriv (fun τ ↦ schrodingerY false M f τ r) t =
      -deriv (fun τ ↦ deriv (fun x ↦ f τ x) r) t := by
  have hd := (hasDerivAt_t (m := 0) (contDiffOn_dr (m := 1) hf) ht r).neg
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
    simp [schrodingerY_false])).deriv

private lemma deriv_r_yFalse {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M : ℝ) :
    deriv (fun x ↦ schrodingerY false M f t x) r = -deriv (deriv (f t)) r := by
  have hd := (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hf) ht r).neg
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    simp [schrodingerY_false])).deriv

private lemma deriv_t_yTrue {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M : ℝ) :
    deriv (fun τ ↦ schrodingerY true M f τ r) t =
      -deriv (fun x ↦ f t x) r - t * deriv (fun τ ↦ deriv (fun x ↦ f τ x) r) t
        - M * r * deriv (fun τ ↦ f τ r) t := by
  have h1 := (hasDerivAt_id t).neg.mul (hasDerivAt_t (m := 0) (contDiffOn_dr (m := 1) hf) ht r)
  have h2 := (hasDerivAt_t (m := 1) hf ht r).const_mul (M * r)
  have hall : HasDerivAt (fun τ ↦ schrodingerY true M f τ r) _ t :=
    (h1.sub h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [schrodingerY_true])
  rw [hall.deriv]; simp only [Pi.neg_apply, id_eq]; ring

private lemma deriv_r_yTrue {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M : ℝ) :
    deriv (fun x ↦ schrodingerY true M f t x) r =
      -t * deriv (deriv (f t)) r - M * f t r - M * r * deriv (fun x ↦ f t x) r := by
  have h1 := (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hf) ht r).const_mul (-t)
  have h2 := ((hasDerivAt_id r).const_mul M).mul (hasDerivAt_r (m := 1) hf ht r)
  have hall : HasDerivAt (fun x ↦ schrodingerY true M f t x) _ r :=
    (h1.sub h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [schrodingerY_true])
  rw [hall.deriv]; simp only [id_eq]; ring

private lemma deriv_rr_xNegOne {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (deriv (schrodingerX (-1) M δ f t)) r =
      -deriv (fun x ↦ deriv (fun y ↦ deriv (fun τ ↦ f τ y) t) x) r := by
  have hd := (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) (contDiffOn_dt (m := 2) hf)) ht r).neg
  exact (hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ deriv_r_xNegOne (hf.of_le (by norm_num)) ht x M δ)).deriv

private lemma deriv_rr_xZero {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (deriv (schrodingerX 0 M δ f t)) r =
      -t * deriv (fun x ↦ deriv (fun y ↦ deriv (fun τ ↦ f τ y) t) x) r
        - deriv (deriv (f t)) r
        - (1 / 2) * r * deriv (fun x ↦ deriv (deriv (f t)) x) r
        - δ * deriv (deriv (f t)) r := by
  have hdr := contDiffOn_dr (m := 2) hf
  have h1 := (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) (contDiffOn_dt (m := 2) hf))
    ht r).const_mul (-t)
  have h2 := (hasDerivAt_r (m := 1) hdr ht r).const_mul (1 / 2 : ℝ)
  have h3 := ((hasDerivAt_id r).const_mul (1 / 2 : ℝ)).mul
    (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hdr) ht r)
  have h4 := (hasDerivAt_r (m := 1) hdr ht r).const_mul δ
  have hall : HasDerivAt (fun x ↦ deriv (fun y ↦ schrodingerX 0 M δ f t y) x) _ r :=
    (((h1.sub h2).sub h3).sub h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ deriv_r_xZero (hf.of_le (by norm_num)) ht x M δ)
  rw [hall.deriv]; simp only [id_eq]; ring

private lemma deriv_rr_xOne {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (deriv (schrodingerX 1 M δ f t)) r =
      -t ^ 2 * deriv (fun x ↦ deriv (fun y ↦ deriv (fun τ ↦ f τ y) t) x) r
        - 2 * t * deriv (deriv (f t)) r
        - t * r * deriv (fun x ↦ deriv (deriv (f t)) x) r
        - 2 * δ * t * deriv (deriv (f t)) r
        - M * f t r - 2 * M * r * deriv (fun x ↦ f t x) r
        - (1 / 2) * M * r ^ 2 * deriv (deriv (f t)) r := by
  have hdr := contDiffOn_dr (m := 2) hf
  have h1 := (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) (contDiffOn_dt (m := 2) hf))
    ht r).const_mul (-(t ^ 2))
  have h2 := (hasDerivAt_r (m := 1) hdr ht r).const_mul t
  have h3 := ((hasDerivAt_id r).const_mul t).mul
    (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hdr) ht r)
  have h4 := (hasDerivAt_r (m := 1) hdr ht r).const_mul (2 * δ * t)
  have h5 := ((hasDerivAt_id r).const_mul M).mul (hasDerivAt_r (m := 2) hf ht r)
  have h6 := ((hasDerivAt_pow 2 r).const_mul ((1 / 2 : ℝ) * M)).mul (hasDerivAt_r (m := 1) hdr ht r)
  have hall : HasDerivAt (fun x ↦ deriv (fun y ↦ schrodingerX 1 M δ f t y) x) _ r :=
    (((((h1.sub h2).sub h3).sub h4).sub h5).sub h6).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ deriv_r_xOne (hf.of_le (by norm_num)) ht x M δ)
  rw [hall.deriv]; simp only [id_eq, Nat.cast_ofNat]; ring

private lemma deriv_rr_yFalse {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M : ℝ) :
    deriv (deriv (schrodingerY false M f t)) r =
      -deriv (fun x ↦ deriv (deriv (f t)) x) r := by
  have hd := (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) (contDiffOn_dr (m := 2) hf)) ht r).neg
  exact (hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ deriv_r_yFalse (hf.of_le (by norm_num)) ht x M)).deriv

private lemma deriv_rr_yTrue {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M : ℝ) :
    deriv (deriv (schrodingerY true M f t)) r =
      -t * deriv (fun x ↦ deriv (deriv (f t)) x) r
        - 2 * M * deriv (fun x ↦ f t x) r
        - M * r * deriv (deriv (f t)) r := by
  have hdr := contDiffOn_dr (m := 2) hf
  have h1 := (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hdr) ht r).const_mul (-t)
  have h2 := (hasDerivAt_r (m := 2) hf ht r).const_mul M
  have h3 := ((hasDerivAt_id r).const_mul M).mul (hasDerivAt_r (m := 1) hdr ht r)
  have hall : HasDerivAt (fun x ↦ deriv (fun y ↦ schrodingerY true M f t y) x) _ r :=
    ((h1.sub h2).sub h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ deriv_r_yTrue (hf.of_le (by norm_num)) ht x M)
  rw [hall.deriv]; simp only [id_eq]; ring

/-! ### Invariance of the 1D free Schrödinger / heat equation -/

/-- Intertwining identity `(2 M ∂_t - ∂_r^2)(X_{-1} φ) = X_{-1}((2 M ∂_t - ∂_r^2) φ)`. -/
theorem freeSchrodingerOp1D_schrodingerXNegOne (M δ : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    freeSchrodingerOp1D M (schrodingerX (-1) M δ φ) t r =
      schrodingerX (-1) M δ (freeSchrodingerOp1D M φ) t r := by
  rw [freeSchrodingerOp1D_apply, deriv_t_xNegOne (hφ.of_le (by norm_num)) ht r M δ,
    deriv_rr_xNegOne hφ ht r M δ, deriv_rrt_eq_trr hφ ht r, schrodingerX_neg_one,
    deriv_t_freeSchrodingerOp1D hφ ht r M]
  ring

/-- Intertwining identity for `X_0` on the free Schrödinger / heat operator. -/
theorem freeSchrodingerOp1D_schrodingerXZero (M δ : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    freeSchrodingerOp1D M (schrodingerX 0 M δ φ) t r =
      schrodingerX 0 M δ (freeSchrodingerOp1D M φ) t r - freeSchrodingerOp1D M φ t r := by
  have hφ2 : ContDiffOn ℝ 2 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ) := hφ.of_le (by norm_num)
  rw [freeSchrodingerOp1D_apply, deriv_t_xZero hφ2 ht r M δ, deriv_rr_xZero hφ ht r M δ,
    deriv_rrt_eq_trr hφ ht r, deriv_tr_eq_rt hφ2 ht r, schrodingerX_zero,
    freeSchrodingerOp1D_apply, deriv_t_freeSchrodingerOp1D hφ ht r M,
    deriv_r_freeSchrodingerOp1D hφ ht r M]
  ring

/-- Intertwining identity for `X_1`, isolating the `(1 - 4 * δ) * M * φ` anomaly term. -/
theorem freeSchrodingerOp1D_schrodingerXOne (M δ : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    freeSchrodingerOp1D M (schrodingerX 1 M δ φ) t r =
      schrodingerX 1 M δ (freeSchrodingerOp1D M φ) t r -
        2 * t * freeSchrodingerOp1D M φ t r + (1 - 4 * δ) * M * φ t r := by
  have hφ2 : ContDiffOn ℝ 2 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ) := hφ.of_le (by norm_num)
  rw [freeSchrodingerOp1D_apply, deriv_t_xOne hφ2 ht r M δ, deriv_rr_xOne hφ ht r M δ,
    deriv_rrt_eq_trr hφ ht r, deriv_tr_eq_rt hφ2 ht r, schrodingerX_one,
    freeSchrodingerOp1D_apply, deriv_t_freeSchrodingerOp1D hφ ht r M,
    deriv_r_freeSchrodingerOp1D hφ ht r M]
  ring

/-- Exact commutation of `2 M ∂_t - ∂_r^2` with `Y_{\pm 1/2}`. -/
theorem freeSchrodingerOp1D_schrodingerY (m_half : Bool) (M : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    freeSchrodingerOp1D M (schrodingerY m_half M φ) t r =
      schrodingerY m_half M (freeSchrodingerOp1D M φ) t r := by
  have hφ2 : ContDiffOn ℝ 2 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ) := hφ.of_le (by norm_num)
  cases m_half
  · rw [freeSchrodingerOp1D_apply, deriv_t_yFalse hφ2 ht r M, deriv_rr_yFalse hφ ht r M,
      deriv_tr_eq_rt hφ2 ht r, schrodingerY_false, deriv_r_freeSchrodingerOp1D hφ ht r M]
    ring
  · rw [freeSchrodingerOp1D_apply, deriv_t_yTrue hφ2 ht r M, deriv_rr_yTrue hφ ht r M,
      deriv_tr_eq_rt hφ2 ht r, schrodingerY_true, freeSchrodingerOp1D_apply,
      deriv_r_freeSchrodingerOp1D hφ ht r M]
    ring

/-- Exact commutation of `2 M ∂_t - ∂_r^2` with `M_0`. -/
theorem freeSchrodingerOp1D_schrodingerM0 (M M' : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    freeSchrodingerOp1D M (schrodingerM0 M' φ) t r =
      schrodingerM0 M' (freeSchrodingerOp1D M φ) t r := by
  have hdt : deriv (fun τ ↦ schrodingerM0 M' φ τ r) t = -M' * deriv (fun τ ↦ φ τ r) t :=
    (((hasDerivAt_t (m := 1) hφ ht r).const_mul (-M')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [schrodingerM0_apply])).deriv
  have hdr1 : ∀ x, deriv (fun y ↦ schrodingerM0 M' φ t y) x = -M' * deriv (fun y ↦ φ t y) x :=
    fun x ↦ (((hasDerivAt_r (m := 1) hφ ht x).const_mul (-M')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [schrodingerM0_apply])).deriv
  have hdrr : deriv (deriv (schrodingerM0 M' φ t)) r = -M' * deriv (deriv (φ t)) r :=
    (((hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hφ) ht r).const_mul
      (-M')).congr_of_eventuallyEq (Filter.Eventually.of_forall hdr1)).deriv
  rw [freeSchrodingerOp1D_apply, hdt, hdrr, schrodingerM0_apply, freeSchrodingerOp1D_apply]
  ring

private lemma freeSchrodingerOp1D_derivs_zero {M : ℝ} {φ : ℝ → ℝ → ℝ}
    (hsol : ∀ τ x, 0 < τ → freeSchrodingerOp1D M φ τ x = 0) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    freeSchrodingerOp1D M φ t r = 0 ∧
      deriv (fun τ ↦ freeSchrodingerOp1D M φ τ r) t = 0 ∧
      deriv (fun x ↦ freeSchrodingerOp1D M φ t x) r = 0 := by
  have hev : (fun τ ↦ freeSchrodingerOp1D M φ τ r) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
    exact hsol τ r hτ
  have hconst : (fun x ↦ freeSchrodingerOp1D M φ t x) = fun _ ↦ 0 := funext fun x ↦ hsol t x ht
  exact ⟨hsol t r ht, by rw [hev.deriv_eq, deriv_const], by rw [hconst, deriv_const]⟩

/-- Time translation `X_{-1}` sends solutions of `(2 M ∂_t - ∂_r^2) φ = 0` to solutions. -/
theorem freeSchrodingerOp1D_preserves_schrodingerXNegOne (M δ : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ))
    (hsol : ∀ τ x, 0 < τ → freeSchrodingerOp1D M φ τ x = 0) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    freeSchrodingerOp1D M (schrodingerX (-1) M δ φ) t r = 0 := by
  obtain ⟨_, hdt, _⟩ := freeSchrodingerOp1D_derivs_zero hsol ht r
  rw [freeSchrodingerOp1D_schrodingerXNegOne M δ hφ ht r, schrodingerX_neg_one, hdt, neg_zero]

/-- Dilatation `X_0` sends solutions of `(2 M ∂_t - ∂_r^2) φ = 0` to solutions. -/
theorem freeSchrodingerOp1D_preserves_schrodingerXZero (M δ : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ))
    (hsol : ∀ τ x, 0 < τ → freeSchrodingerOp1D M φ τ x = 0) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    freeSchrodingerOp1D M (schrodingerX 0 M δ φ) t r = 0 := by
  obtain ⟨h0, hdt, hdr⟩ := freeSchrodingerOp1D_derivs_zero hsol ht r
  rw [freeSchrodingerOp1D_schrodingerXZero M δ hφ ht r, schrodingerX_zero, h0, hdt, hdr]; ring

/-- Special conformal generator `X_1` at `δ = 1/4` preserves solutions of the heat equation. -/
theorem freeSchrodingerOp1D_preserves_schrodingerXOne (M : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ))
    (hsol : ∀ τ x, 0 < τ → freeSchrodingerOp1D M φ τ x = 0) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    freeSchrodingerOp1D M (schrodingerX 1 M (1 / 4) φ) t r = 0 := by
  obtain ⟨h0, hdt, hdr⟩ := freeSchrodingerOp1D_derivs_zero hsol ht r
  rw [freeSchrodingerOp1D_schrodingerXOne M (1 / 4) hφ ht r, schrodingerX_one, h0, hdt, hdr]; ring

/-- Exact `δ = 1/4` threshold for `X_1` invariance of `(2 M ∂_t - ∂_r^2) φ = 0`. -/
theorem freeSchrodingerOp1D_schrodingerXOne_sol_iff (M δ : ℝ) (hM : M ≠ 0) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ))
    (hsol : ∀ τ x, 0 < τ → freeSchrodingerOp1D M φ τ x = 0)
    {t : ℝ} (ht : 0 < t) (r : ℝ) (hφne : φ t r ≠ 0) :
    freeSchrodingerOp1D M (schrodingerX 1 M δ φ) t r = 0 ↔ δ = 1 / 4 := by
  obtain ⟨h0, hdt, hdr⟩ := freeSchrodingerOp1D_derivs_zero hsol ht r
  rw [freeSchrodingerOp1D_schrodingerXOne M δ hφ ht r, schrodingerX_one, h0, hdt, hdr]
  have hid : -t ^ 2 * 0 - t * r * 0 - 2 * δ * t * 0 - (1 / 2) * M * r ^ 2 * 0 -
      2 * t * 0 + (1 - 4 * δ) * M * φ t r = (1 - 4 * δ) * M * φ t r := by ring
  rw [hid, mul_eq_zero, mul_eq_zero]
  exact ⟨fun h ↦ by
    rcases h with (h1 | h2) | h3
    · linarith
    · exact absurd h2 hM
    · exact absurd h3 hφne, fun h ↦ Or.inl (Or.inl (by linarith))⟩

/-- Galilean generators `Y_{\pm 1/2}` send solutions of the heat equation to solutions. -/
theorem freeSchrodingerOp1D_preserves_schrodingerY (m_half : Bool) (M : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ))
    (hsol : ∀ τ x, 0 < τ → freeSchrodingerOp1D M φ τ x = 0) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    freeSchrodingerOp1D M (schrodingerY m_half M φ) t r = 0 := by
  obtain ⟨h0, _, hdr⟩ := freeSchrodingerOp1D_derivs_zero hsol ht r
  rw [freeSchrodingerOp1D_schrodingerY m_half M hφ ht r]
  cases m_half
  · rw [schrodingerY_false, hdr, neg_zero]
  · rw [schrodingerY_true, hdr, h0]; ring

/-- Mass generator `M_0` sends solutions of the heat equation to solutions. -/
theorem freeSchrodingerOp1D_preserves_schrodingerM0 (M M' : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.univ))
    (hsol : ∀ τ x, 0 < τ → freeSchrodingerOp1D M φ τ x = 0) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    freeSchrodingerOp1D M (schrodingerM0 M' φ) t r = 0 := by
  rw [freeSchrodingerOp1D_schrodingerM0 M M' hφ ht r, schrodingerM0_apply, hsol t r ht, mul_zero]

/-- Fundamental 1D Schrödinger/heat kernel `t^(-1/2) * exp(-M * r^2 / (2 * t))` (`δ = 1/4`). -/
def heatKernel1D (M t r : ℝ) : ℝ :=
  t ^ (-(1 / 2 : ℝ)) * Real.exp (-M * r ^ 2 / (2 * t))

theorem heatKernel1D_def (M : ℝ) :
    heatKernel1D M = fun t r ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-M * r ^ 2 / (2 * t)) := by
  funext t r; rfl

@[simp]
theorem heatKernel1D_apply (M t r : ℝ) :
    heatKernel1D M t r = t ^ (-(1 / 2 : ℝ)) * Real.exp (-M * r ^ 2 / (2 * t)) := by
  rfl

/-- The fundamental 1D heat kernel is `C^3` on `(0, ∞) × ℝ`. -/
theorem heatKernel1D_contDiffOn (M : ℝ) :
    ContDiffOn ℝ 3 (Function.uncurry (heatKernel1D M)) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hs : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), 2 * p.1 ≠ 0 :=
    fun p hp ↦ mul_ne_zero two_ne_zero (ne_of_gt hp.1)
  have hpow : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.1 ^ (-(1 / 2 : ℝ))) (Set.Ioi 0 ×ˢ Set.univ) :=
    contDiffOn_fst.rpow_const_of_ne fun p hp ↦ ne_of_gt hp.1
  have hexp : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ Real.exp (-M * p.2 ^ 2 / (2 * p.1)))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    ((contDiffOn_const.mul (contDiffOn_snd.pow 2)).div
      (contDiffOn_const.mul contDiffOn_fst) hs).exp
  exact (hpow.mul hexp).congr fun _ _ ↦ rfl

private lemma hasDerivAt_r_heatKernel1D (M t x : ℝ) :
    HasDerivAt (heatKernel1D M t)
      (t ^ (-(1 / 2 : ℝ)) * (Real.exp (-M * x ^ 2 / (2 * t)) * (-M * (2 * x) / (2 * t)))) x := by
  have harg : HasDerivAt (fun y ↦ -M * y ^ 2 / (2 * t)) (-M * (2 * x) / (2 * t)) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (-M)).div_const (2 * t) using 1
    simp [Nat.cast_ofNat]
  exact harg.exp.const_mul (t ^ (-(1 / 2 : ℝ)))

/-- The fundamental 1D heat kernel solves `(2 M ∂_t - ∂_r^2) φ = 0` for `t > 0`. -/
theorem freeSchrodingerOp1D_heatKernel1D (M : ℝ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    freeSchrodingerOp1D M (heatKernel1D M) t r = 0 := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have htpow : HasDerivAt (fun τ ↦ τ ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0)
  have harg_t : HasDerivAt (fun τ ↦ -M * r ^ 2 / (2 * τ))
      (-M * r ^ 2 * (-2 / (2 * t) ^ 2)) t := by
    convert (((hasDerivAt_id t).const_mul (2 : ℝ)).inv
      (mul_ne_zero two_ne_zero ht0)).const_mul (-M * r ^ 2) using 1
    · funext τ; simp [id_eq, div_eq_mul_inv]
    · simp [id_eq]
  have hdt : deriv (fun τ ↦ heatKernel1D M τ r) t =
      (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) * Real.exp (-M * r ^ 2 / (2 * t)) +
        t ^ (-(1 / 2 : ℝ)) * (Real.exp (-M * r ^ 2 / (2 * t)) *
          (-M * r ^ 2 * (-2 / (2 * t) ^ 2))) :=
    (htpow.mul harg_t.exp).deriv
  have hdr_eq : ∀ x, deriv (heatKernel1D M t) x = (-M * x / t) * heatKernel1D M t x := fun x ↦ by
    rw [(hasDerivAt_r_heatKernel1D M t x).deriv, heatKernel1D_apply]
    field_simp
  have hlin_r : HasDerivAt (fun x ↦ -M * x / t) (-M / t) r := by
    convert ((hasDerivAt_id r).const_mul (-M)).div_const t using 1
    · funext x; simp [id_eq]
    · ring
  have hdrr : deriv (deriv (heatKernel1D M t)) r =
      (-M / t) * heatKernel1D M t r + (-M * r / t) *
        (t ^ (-(1 / 2 : ℝ)) * (Real.exp (-M * r ^ 2 / (2 * t)) *
          (-M * (2 * r) / (2 * t)))) := by
    have hm : HasDerivAt (deriv (heatKernel1D M t)) _ r :=
      (hlin_r.mul (hasDerivAt_r_heatKernel1D M t r)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hdr_eq)
    exact hm.deriv
  have hrpow : t ^ (-(1 / 2 : ℝ) - 1) = t ^ (-(1 / 2 : ℝ)) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  rw [freeSchrodingerOp1D_apply, hdt, hdrr, heatKernel1D_apply, hrpow]
  field_simp
  ring

/-! ### Non-equilibrium time-power representation conjugation -/

/-- Change of representation `e^{ξ ln t} G e^{-ξ ln t} = t^ξ G t^{-ξ}` from
`gl:hyp` (line 455). -/
def conjByTimeRpow (ξ : ℝ) (G : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  t ^ ξ * G (fun τ x ↦ τ ^ (-ξ) * f τ x) t r

theorem conjByTimeRpow_def (ξ : ℝ) (G : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    conjByTimeRpow ξ G f = fun t r ↦ t ^ ξ * G (fun τ x ↦ τ ^ (-ξ) * f τ x) t r := by
  funext t r; rfl

@[simp]
theorem conjByTimeRpow_apply (ξ : ℝ) (G : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (t r : ℝ) :
    conjByTimeRpow ξ G f t r = t ^ ξ * G (fun τ x ↦ τ ^ (-ξ) * f τ x) t r := by
  rfl

private lemma deriv_t_rpow_mul {ξ t : ℝ} (ht : 0 < t) {f : ℝ → ℝ → ℝ} (r : ℝ)
    (hft : DifferentiableAt ℝ (fun τ ↦ f τ r) t) :
    deriv (fun τ ↦ τ ^ (-ξ) * f τ r) t =
      (-ξ) * t ^ (-ξ - 1) * f t r + t ^ (-ξ) * deriv (fun τ ↦ f τ r) t :=
  ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).mul hft.hasDerivAt).deriv

private lemma deriv_r_rpow_mul (ξ t r : ℝ) (f : ℝ → ℝ → ℝ) :
    deriv (fun x ↦ t ^ (-ξ) * f t x) r = t ^ (-ξ) * deriv (fun x ↦ f t x) r :=
  deriv_const_mul_field (t ^ (-ξ))

private lemma rpow_mul_rpow_neg_sub_one {ξ t : ℝ} (ht : 0 < t) :
    t ^ ξ * t ^ (-ξ - 1) = t⁻¹ := by
  have hex : ξ + (-ξ - 1) = -1 := by ring
  rw [← Real.rpow_add ht, hex, Real.rpow_neg_one]

/-- Dilatation conjugation (`gl:X0gen`, line 462): `e^{ξ ln t} X_0 e^{-ξ ln t}` shifts
the scaling dimension to `δ_eff = δ - ξ`. -/
theorem conjByTimeRpow_schrodingerXZero (ξ M δ : ℝ) {f : ℝ → ℝ → ℝ}
    {t : ℝ} (ht : 0 < t) (r : ℝ) (hft : DifferentiableAt ℝ (fun τ ↦ f τ r) t) :
    conjByTimeRpow ξ (schrodingerX 0 M δ) f t r =
      -t * deriv (fun τ ↦ f τ r) t - (1 / 2) * r * deriv (fun x ↦ f t x) r -
        (δ - ξ) * f t r := by
  have h1 : t ^ ξ * t ^ (-ξ) = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have h2 := rpow_mul_rpow_neg_sub_one (ξ := ξ) ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  rw [conjByTimeRpow_apply, schrodingerX_zero, deriv_t_rpow_mul ht r hft, deriv_r_rpow_mul]
  linear_combination (ξ * f t r * t) * h2 +
    (-t * deriv (fun τ ↦ f τ r) t - 1 / 2 * r * deriv (fun x ↦ f t x) r - δ * f t r) * h1 +
    ξ * f t r * mul_inv_cancel₀ ht0

/-- Time-translation conjugation (`gl:X-1gen`, line 466):
`e^{ξ ln t} X_{-1} e^{-ξ ln t} = -∂_t + ξ / t`. -/
theorem conjByTimeRpow_schrodingerXNegOne (ξ M δ : ℝ) {f : ℝ → ℝ → ℝ}
    {t : ℝ} (ht : 0 < t) (r : ℝ) (hft : DifferentiableAt ℝ (fun τ ↦ f τ r) t) :
    conjByTimeRpow ξ (schrodingerX (-1) M δ) f t r =
      -deriv (fun τ ↦ f τ r) t + (ξ / t) * f t r := by
  have h1 : t ^ ξ * t ^ (-ξ) = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have h2 := rpow_mul_rpow_neg_sub_one (ξ := ξ) ht
  rw [conjByTimeRpow_apply, schrodingerX_neg_one, deriv_t_rpow_mul ht r hft, div_eq_mul_inv]
  linear_combination (ξ * f t r) * h2 - deriv (fun τ ↦ f τ r) t * h1

/-- Special conformal conjugation `e^{ξ ln t} X_1 e^{-ξ ln t}` shifts `2 δ` to `2 δ - ξ`. -/
theorem conjByTimeRpow_schrodingerXOne (ξ M δ : ℝ) {f : ℝ → ℝ → ℝ}
    {t : ℝ} (ht : 0 < t) (r : ℝ) (hft : DifferentiableAt ℝ (fun τ ↦ f τ r) t) :
    conjByTimeRpow ξ (schrodingerX 1 M δ) f t r =
      -t ^ 2 * deriv (fun τ ↦ f τ r) t - t * r * deriv (fun x ↦ f t x) r -
        (2 * δ - ξ) * t * f t r - (1 / 2) * M * r ^ 2 * f t r := by
  have h1 : t ^ ξ * t ^ (-ξ) = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have h2 := rpow_mul_rpow_neg_sub_one (ξ := ξ) ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  rw [conjByTimeRpow_apply, schrodingerX_one, deriv_t_rpow_mul ht r hft, deriv_r_rpow_mul]
  linear_combination (ξ * t ^ 2 * f t r) * h2 +
    (-t ^ 2 * deriv (fun τ ↦ f τ r) t - t * r * deriv (fun x ↦ f t x) r -
      2 * δ * t * f t r - 1 / 2 * M * r ^ 2 * f t r) * h1 +
    (ξ * t * f t r) * mul_inv_cancel₀ ht0

/-- Galilean/spatial translation generators `Y_m` commute with time-power conjugation. -/
theorem conjByTimeRpow_schrodingerY (ξ : ℝ) (m_half : Bool) (M : ℝ) (f : ℝ → ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    conjByTimeRpow ξ (schrodingerY m_half M) f t r = schrodingerY m_half M f t r := by
  have h1 : t ^ ξ * t ^ (-ξ) = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  cases m_half
  · rw [conjByTimeRpow_apply, schrodingerY_false, schrodingerY_false, deriv_r_rpow_mul]
    linear_combination -deriv (fun x ↦ f t x) r * h1
  · rw [conjByTimeRpow_apply, schrodingerY_true, schrodingerY_true, deriv_r_rpow_mul]
    linear_combination (-t * deriv (fun x ↦ f t x) r - M * r * f t r) * h1

/-- Equivalence of `t^ξ X_n t^{-ξ}` with `e^{ξ ln t} X_n e^{-ξ ln t}` (`gl:hyp`, line 455)
for `0 < t`. -/
theorem conjByTimeRpow_schrodingerX_eq_expLog (ξ : ℝ) (n : ℤ) (M δ : ℝ)
    (f : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    conjByTimeRpow ξ (schrodingerX n M δ) f t r =
      Real.exp (ξ * Real.log t) *
        schrodingerX n M δ (fun τ x ↦ Real.exp (-ξ * Real.log τ) * f τ x) t r := by
  have hev : (fun τ ↦ τ ^ (-ξ) * f τ r) =ᶠ[nhds t]
      fun τ ↦ Real.exp (-ξ * Real.log τ) * f τ r := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
    rw [Real.rpow_def_of_pos hτ, mul_comm (Real.log τ) (-ξ)]
  have hdt := hev.deriv_eq
  have hdr : deriv (fun x ↦ t ^ (-ξ) * f t x) r =
      deriv (fun x ↦ Real.exp (-ξ * Real.log t) * f t x) r := by
    rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t) (-ξ)]
  have hpt : t ^ (-ξ) * f t r = Real.exp (-ξ * Real.log t) * f t r := by
    rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t) (-ξ)]
  have hpre : t ^ ξ = Real.exp (ξ * Real.log t) := by
    rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t) ξ]
  rw [conjByTimeRpow_apply, schrodingerX_def, schrodingerX_def]
  dsimp only
  rw [hpre, hdt, hdr, hpt]

end Papers.arxiv_2505_22301
