module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Lodone, "Phase variation and
   angular momentum of the Riemann, and, Dirichlet Xi functions", arXiv:2501.10826 (v1),
   https://arxiv.org/abs/2501.10826. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2501_10826.AngularMomentum

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Critical-Line Rotation and Angular Momentum Derivative

Formalizes Section 3.4 (`\label{DerAngMom}`, Eqs. `(3.9)–(3.11)`) of Giovanni Lodone, *"Phase
variation and angular momentum of the Riemann, and, Dirichlet Xi functions"* (`arXiv:2501.10826v1`).

## Main declarations

- `Papers.arxiv_2501_10826.criticalLineEta`, `Papers.arxiv_2501_10826.criticalLineEtaReal`:
  critical-line real rotation $\eta(s, \chi) = \varepsilon(\chi)^{-1/2}\,\xi(s, \chi)$
  (Eq. `(3.9)`).
- `Papers.arxiv_2501_10826.im_criticalLineEta_stripPoint_zero`,
  `Papers.arxiv_2501_10826.criticalLineEta_stripPoint_zero_eq`,
  `Papers.arxiv_2501_10826.angularMomentum_criticalLineEta`,
  `Papers.arxiv_2501_10826.differentiable_criticalLineEta`: reality on $\varepsilon = 0$,
  invariance of angular momentum, and entirety of $\eta(s, \chi)$ for primitive $\chi \ne 1$.
- `Papers.arxiv_2501_10826.criticalLineDerivativeMatrix`,
  `Papers.arxiv_2501_10826.hasDerivAt_angularMomentum_zero_eq_det`,
  `Papers.arxiv_2501_10826.hasDerivAt_angularMomentum_zero`,
  `Papers.arxiv_2501_10826.hasDerivAt_angularMomentum_riemannXi_zero_eq_det`,
  `Papers.arxiv_2501_10826.hasDerivAt_angularMomentum_criticalLineEta_zero_eq_det`:
  the $2 \times 2$ determinant identity for
  $\left.\partial_\varepsilon \mathcal{L}[g](t, \varepsilon)\right|_{\varepsilon = 0}$
  (Eq. `(3.10)`).
- `Papers.arxiv_2501_10826.critical_point_sign_of_deriv_angularMomentum_zero_pos`,
  `Papers.arxiv_2501_10826.localMax_pos_and_localMin_neg_of_critical_point_sign`:
  critical-point sign criterion $u(t)(-u''(t)) > 0$ (Eq. `(3.11)`) and strict positivity at
  local maxima / strict negativity at local minima.
- `Papers.arxiv_2501_10826.deriv_angularMomentum_zero_nonneg_of_pos`: forward implication
  $\mathcal{L}[g](t, \varepsilon) > 0$ ($\varepsilon > 0$) $\implies$
  $\left.\partial_\varepsilon \mathcal{L}[g](t, \varepsilon)\right|_{\varepsilon = 0} \ge 0$.

## Source correspondence

- `AngMomPaper18Gen25-v1.tex`:
  - Subsection `\label{DerAngMom}`, Eq. `(3.9)` (`\label{EpsZero}`): `criticalLineEta`,
    `criticalLineEtaReal`, `im_criticalLineEta_stripPoint_zero`,
    `criticalLineEta_stripPoint_zero_eq`, `angularMomentum_criticalLineEta`,
    `differentiable_criticalLineEta`.
  - Eq. `(3.10)` (`\label{AngMomDerivSuEps}`): `criticalLineDerivativeMatrix`,
    `hasDerivAt_angularMomentum_zero_eq_det`, `hasDerivAt_angularMomentum_zero`,
    `hasDerivAt_angularMomentum_riemannXi_zero_eq_det`,
    `hasDerivAt_angularMomentum_criticalLineEta_zero_eq_det`.
  - Eq. `(3.11)` (`\label{maxminrel}`) and surrounding text:
    `critical_point_sign_of_deriv_angularMomentum_zero_pos`,
    `localMax_pos_and_localMin_neg_of_critical_point_sign`,
    `localMax_pos_and_localMin_neg_riemannXi_of_deriv_angularMomentum_zero_pos`,
    `localMax_pos_and_localMin_neg_criticalLineEta_of_deriv_angularMomentum_zero_pos`,
    `deriv_angularMomentum_zero_nonneg_of_pos`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Complex Real Filter Topology Set
open scoped ComplexConjugate

namespace Papers.arxiv_2501_10826

/-! ### Critical-line real rotation $\eta(s, \chi)$ (Eq. `(3.9)`) -/

/-- Critical-line real rotation of the completed Dirichlet $L$-function (Eq. `(3.9)`):
$$\eta(s, \chi) = \varepsilon(\chi)^{-1/2}\,\xi(s, \chi),$$
chosen so that $\eta(\tfrac{1}{2} + i t, \chi) \in \mathbb{R}$ for every primitive character
$\chi$. -/
@[expose] noncomputable def criticalLineEta {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) : ℂ :=
  χ.rootNumber ^ (-(1 / 2 : ℂ)) * χ.completedXi s

theorem criticalLineEta_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    criticalLineEta χ s = χ.rootNumber ^ (-(1 / 2 : ℂ)) * χ.completedXi s := rfl

/-- Real-valued critical-line profile $t \mapsto \mathrm{Re}\,\eta(\tfrac{1}{2} + i t, \chi)$. -/
@[expose] noncomputable def criticalLineEtaReal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) : ℝ :=
  (criticalLineEta χ (stripPoint t 0)).re

theorem criticalLineEtaReal_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    criticalLineEtaReal χ t = (criticalLineEta χ (stripPoint t 0)).re := rfl

/-- For every primitive Dirichlet character $\chi$, $\eta(\tfrac{1}{2} + i t, \chi)$ has
vanishing imaginary part on the critical line $\varepsilon = 0$ (Eq. `(3.9)`). -/
theorem im_criticalLineEta_stripPoint_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t : ℝ) :
    (criticalLineEta χ (stripPoint t 0)).im = 0 := by
  have hnorm_ε : ‖χ.rootNumber‖ = 1 := by
    have hfe := TauCeti.LFunctions.dirichletData_hasFunctionalEquation χ hχ
    simpa [TauCeti.LFunctions.dirichletData_rootNumber] using hfe.norm_rootNumber
  have hw_mul : χ.rootNumber * (χ.rootNumber ^ (-(1 / 2 : ℂ))) =
      conj (χ.rootNumber ^ (-(1 / 2 : ℂ))) :=
    PaperLib.LSeries.mul_cpow_neg_half_eq_conj_of_norm_eq_one hnorm_ε
  have hconj_s : conj (stripPoint t 0) = 1 - stripPoint t 0 := by
    apply Complex.ext <;> simp; norm_num
  rcases eq_or_ne q 1 with rfl | hq
  · have hχ1 : χ = 1 := Subsingleton.elim χ 1
    subst hχ1
    have hmod : (1 : DirichletCharacter ℂ 1).completedXi (stripPoint t 0) =
        completedRiemannZeta (stripPoint t 0) :=
      DirichletCharacter.completedXi_modOne (1 : DirichletCharacter ℂ 1) (stripPoint t 0)
    have hconj_zeta : conj (completedRiemannZeta (stripPoint t 0)) =
        completedRiemannZeta (stripPoint t 0) := by
      calc conj (completedRiemannZeta (stripPoint t 0))
          = completedRiemannZeta (conj (stripPoint t 0)) := (completedRiemannZeta_conj _).symm
        _ = completedRiemannZeta (1 - stripPoint t 0) := by rw [hconj_s]
        _ = completedRiemannZeta (stripPoint t 0) := completedRiemannZeta_one_sub _
    set w1 : ℂ := (1 : DirichletCharacter ℂ 1).rootNumber ^ (-(1 / 2 : ℂ))
    have hconj : conj (criticalLineEta (1 : DirichletCharacter ℂ 1) (stripPoint t 0)) =
        criticalLineEta (1 : DirichletCharacter ℂ 1) (stripPoint t 0) := by
      calc conj (w1 * (1 : DirichletCharacter ℂ 1).completedXi (stripPoint t 0))
          = conj w1 * conj ((1 : DirichletCharacter ℂ 1).completedXi (stripPoint t 0)) :=
              map_mul _ _ _
        _ = conj w1 * completedRiemannZeta (stripPoint t 0) := by rw [hmod, hconj_zeta]
        _ = ((1 : DirichletCharacter ℂ 1).rootNumber * w1) *
              completedRiemannZeta (stripPoint t 0) := by rw [hw_mul]
        _ = w1 * ((1 : DirichletCharacter ℂ 1).rootNumber *
              completedRiemannZeta (stripPoint t 0)) := by ring
        _ = w1 * ((1 : DirichletCharacter ℂ 1).rootNumber *
              (1 : DirichletCharacter ℂ 1)⁻¹.completedXi (1 - stripPoint t 0)) := by
              rw [inv_one, DirichletCharacter.completedXi_modOne, completedRiemannZeta_one_sub]
        _ = w1 * (1 : DirichletCharacter ℂ 1).completedXi (stripPoint t 0) := by
              rw [← DirichletCharacter.completedXi_eq_rootNumber_mul_one_sub hχ]
    exact Complex.conj_eq_iff_im.mp hconj
  · have hne : χ ≠ 1 := fun h1 ↦ hq (by
      rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at hχ
      exact hχ.symm)
    have h0 : conj (stripPoint t 0) ≠ 0 ∨ q ≠ 1 := Or.inr hq
    have h1 : conj (stripPoint t 0) ≠ 1 ∨ χ ≠ 1 := Or.inr hne
    set w : ℂ := χ.rootNumber ^ (-(1 / 2 : ℂ))
    have hconj : conj (criticalLineEta χ (stripPoint t 0)) =
        criticalLineEta χ (stripPoint t 0) := by
      calc conj (w * χ.completedXi (stripPoint t 0))
          = conj w * conj (χ.completedXi (stripPoint t 0)) := map_mul _ _ _
        _ = conj w * χ⁻¹.completedXi (conj (stripPoint t 0)) := by
            rw [χ.completedXi_inv_conj h0 h1, Complex.conj_conj]
        _ = conj w * χ⁻¹.completedXi (1 - stripPoint t 0) := by rw [hconj_s]
        _ = (χ.rootNumber * w) * χ⁻¹.completedXi (1 - stripPoint t 0) := by rw [hw_mul]
        _ = w * (χ.rootNumber * χ⁻¹.completedXi (1 - stripPoint t 0)) := by ring
        _ = w * χ.completedXi (stripPoint t 0) := by
            rw [← DirichletCharacter.completedXi_eq_rootNumber_mul_one_sub hχ]
    exact Complex.conj_eq_iff_im.mp hconj

/-- On the critical line $\varepsilon = 0$, $\eta(\tfrac{1}{2} + i t, \chi)$ equals the coerced
real function `criticalLineEtaReal χ t`. -/
theorem criticalLineEta_stripPoint_zero_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t : ℝ) :
    criticalLineEta χ (stripPoint t 0) = (criticalLineEtaReal χ t : ℂ) := by
  apply Complex.ext
  · rfl
  · exact im_criticalLineEta_stripPoint_zero hχ t

/-- Because $|\varepsilon(\chi)^{-1/2}| = 1$, $\eta(\cdot, \chi)$ and $\xi(\cdot, \chi)$ have
identical angular momentum everywhere in the complex plane (First Lemma on angular momentum). -/
theorem angularMomentum_criticalLineEta {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t ε : ℝ) :
    angularMomentum (criticalLineEta χ) t ε = angularMomentum χ.completedXi t ε := by
  have hnorm_ε : ‖χ.rootNumber‖ = 1 := by
    have hfe := TauCeti.LFunctions.dirichletData_hasFunctionalEquation χ hχ
    simpa [TauCeti.LFunctions.dirichletData_rootNumber] using hfe.norm_rootNumber
  have hw_norm : ‖χ.rootNumber ^ (-(1 / 2 : ℂ))‖ = 1 :=
    PaperLib.LSeries.norm_cpow_neg_half_of_norm_eq_one hnorm_ε
  have hfun : criticalLineEta χ = fun s ↦ χ.rootNumber ^ (-(1 / 2 : ℂ)) * χ.completedXi s := rfl
  rw [hfun, angularMomentum_const_mul, hw_norm, one_pow, one_mul]

/-- On the critical line $\varepsilon = 0$, $\mathcal{L}[\eta(\cdot, \chi)](t, 0) = 0$. -/
theorem angularMomentum_criticalLineEta_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t : ℝ) :
    angularMomentum (criticalLineEta χ) t 0 = 0 := by
  rw [angularMomentum_criticalLineEta hχ, angularMomentum_completedXi_zero hχ]

/-- For every nonprincipal character $\chi \ne 1$, $\eta(\cdot, \chi)$ is an entire function. -/
theorem differentiable_criticalLineEta {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) :
    Differentiable ℂ (criticalLineEta χ) :=
  (DirichletCharacter.differentiable_completedXi hne).const_mul _

/-! ### Derivative of angular momentum at $\varepsilon = 0$ (Eq. `(3.10)`) -/

private lemma hasDerivAt_comp_stripPoint_fst' {g : ℂ → ℂ} {t ε : ℝ}
    (hg : DifferentiableAt ℂ g (stripPoint t ε)) :
    HasDerivAt (fun τ : ℝ ↦ g (stripPoint τ ε)) (Complex.I * deriv g (stripPoint t ε)) t := by
  have h1 := HasDerivAt.scomp t hg.hasDerivAt (hasDerivAt_stripPoint_fst t ε)
  simpa [Function.comp_def, smul_eq_mul] using h1

private lemma hasDerivAt_comp_stripPoint_snd' {g : ℂ → ℂ} {t ε : ℝ}
    (hg : DifferentiableAt ℂ g (stripPoint t ε)) :
    HasDerivAt (fun δ : ℝ ↦ g (stripPoint t δ)) (deriv g (stripPoint t ε)) ε := by
  have h1 := HasDerivAt.scomp ε hg.hasDerivAt (hasDerivAt_stripPoint_snd t ε)
  simpa [Function.comp_def, smul_eq_mul] using h1

/-- Any function $g$ differentiable along the critical line and real-valued there has
$\mathcal{L}[g](t, 0) = 0$. -/
theorem angularMomentum_eq_zero_of_im_stripPoint_zero {g : ℂ → ℂ}
    (hreal : ∀ τ : ℝ, (g (stripPoint τ 0)).im = 0) {t : ℝ}
    (hd : DifferentiableAt ℝ (fun τ : ℝ ↦ g (stripPoint τ 0)) t) :
    angularMomentum g t 0 = 0 := by
  rw [angularMomentum_eq_det hd]
  simp_rw [hreal]
  simp

/-- Along the critical line $\varepsilon = 0$, if $g$ is entire and real-valued on the critical
line with profile $u(t) = \mathrm{Re}\,g(\tfrac{1}{2} + i t)$, then
$g'(\tfrac{1}{2} + i t) = -i\,u'(t)$. -/
theorem deriv_stripPoint_zero_eq_neg_mul_I {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ τ : ℝ, (g (stripPoint τ 0)).im = 0) (t : ℝ) :
    deriv g (stripPoint t 0) =
      -((deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t : ℝ) : ℂ) * Complex.I := by
  set u : ℝ → ℝ := fun τ ↦ (g (stripPoint τ 0)).re
  have h1 : HasDerivAt (fun τ : ℝ ↦ g (stripPoint τ 0))
      (Complex.I * deriv g (stripPoint t 0)) t :=
    hasDerivAt_comp_stripPoint_fst' (hg (stripPoint t 0))
  have hu : HasDerivAt u (Complex.I * deriv g (stripPoint t 0)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  have hu_eq : deriv u t = (Complex.I * deriv g (stripPoint t 0)).re := hu.deriv
  have h2 : HasDerivAt (fun τ : ℝ ↦ (u τ : ℂ)) ((deriv u t : ℝ) : ℂ) t := by
    rw [hu_eq]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hfun : (fun τ : ℝ ↦ g (stripPoint τ 0)) = (fun τ : ℝ ↦ (u τ : ℂ)) := by
    funext τ
    apply Complex.ext
    · rfl
    · exact hreal τ
  rw [hfun] at h1
  have huniq : ((deriv u t : ℝ) : ℂ) = Complex.I * deriv g (stripPoint t 0) := h2.unique h1
  calc deriv g (stripPoint t 0)
      = (-Complex.I) * (Complex.I * deriv g (stripPoint t 0)) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    _ = (-Complex.I) * ((deriv u t : ℝ) : ℂ) := by rw [← huniq]
    _ = -((deriv u t : ℝ) : ℂ) * Complex.I := by ring

/-- Along the critical line $\varepsilon = 0$, if $g$ is entire and real-valued on the critical
line with profile $u(t) = \mathrm{Re}\,g(\tfrac{1}{2} + i t)$, then
$g''(\tfrac{1}{2} + i t) = -u''(t)$. -/
theorem deriv_deriv_stripPoint_zero_eq_neg {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ τ : ℝ, (g (stripPoint τ 0)).im = 0) (t : ℝ) :
    deriv (deriv g) (stripPoint t 0) =
      -((deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t : ℝ) : ℂ) := by
  set u : ℝ → ℝ := fun τ ↦ (g (stripPoint τ 0)).re
  have hg' : Differentiable ℂ (deriv g) := hg.deriv
  have h1 : HasDerivAt (fun τ : ℝ ↦ deriv g (stripPoint τ 0))
      (Complex.I * deriv (deriv g) (stripPoint t 0)) t :=
    hasDerivAt_comp_stripPoint_fst' (hg' (stripPoint t 0))
  have hrel : ∀ τ : ℝ, deriv g (stripPoint τ 0) = -((deriv u τ : ℝ) : ℂ) * Complex.I :=
    deriv_stripPoint_zero_eq_neg_mul_I hg hreal
  have hu'_eq : deriv u = fun τ : ℝ ↦ (Complex.I * deriv g (stripPoint τ 0)).re := by
    ext τ
    rw [hrel τ]
    simp
  have hu'_diff : DifferentiableAt ℝ (deriv u) t := by
    rw [hu'_eq]
    exact Complex.reCLM.differentiableAt.comp t
      ((hasDerivAt_comp_stripPoint_fst' (hg' (stripPoint t 0))).differentiableAt.const_mul
        Complex.I)
  have h2 : HasDerivAt (fun τ : ℝ ↦ -((deriv u τ : ℝ) : ℂ) * Complex.I)
      (-((deriv (deriv u) t : ℝ) : ℂ) * Complex.I) t := by
    have h2a : HasDerivAt (fun τ : ℝ ↦ ((deriv u τ : ℝ) : ℂ))
        ((deriv (deriv u) t : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hu'_diff.hasDerivAt
    simpa [neg_mul] using (h2a.neg).mul_const Complex.I
  have hfun : (fun τ : ℝ ↦ deriv g (stripPoint τ 0)) =
      (fun τ : ℝ ↦ -((deriv u τ : ℝ) : ℂ) * Complex.I) := funext hrel
  rw [hfun] at h1
  have huniq : -((deriv (deriv u) t : ℝ) : ℂ) * Complex.I =
      Complex.I * deriv (deriv g) (stripPoint t 0) := h2.unique h1
  calc deriv (deriv g) (stripPoint t 0)
      = (-Complex.I) * (Complex.I * deriv (deriv g) (stripPoint t 0)) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    _ = (-Complex.I) * (-((deriv (deriv u) t : ℝ) : ℂ) * Complex.I) := by rw [← huniq]
    _ = ((deriv (deriv u) t : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
    _ = -((deriv (deriv u) t : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring

/-- The $2 \times 2$ derivative matrix appearing in Eq. `(3.10)`:
$$\begin{pmatrix} u(t) & -u'(t) \\ u'(t) & -u''(t) \end{pmatrix}.$$ -/
@[expose] noncomputable def criticalLineDerivativeMatrix (u : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![u t, -deriv u t], ![deriv u t, -deriv (deriv u) t]]

theorem criticalLineDerivativeMatrix_def (u : ℝ → ℝ) (t : ℝ) :
    criticalLineDerivativeMatrix u t =
      ![![u t, -deriv u t], ![deriv u t, -deriv (deriv u) t]] := rfl

@[simp]
theorem det_criticalLineDerivativeMatrix (u : ℝ → ℝ) (t : ℝ) :
    Matrix.det (criticalLineDerivativeMatrix u t) =
      (deriv u t) ^ 2 - u t * deriv (deriv u) t := by
  have hdet := Matrix.det_fin_two (criticalLineDerivativeMatrix u t)
  simp only [criticalLineDerivativeMatrix_def, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one] at hdet
  rw [criticalLineDerivativeMatrix_def, hdet]
  ring

theorem det_criticalLineDerivativeMatrix_eq_iteratedDeriv (u : ℝ → ℝ) (t : ℝ) :
    Matrix.det (criticalLineDerivativeMatrix u t) =
      (deriv u t) ^ 2 - u t * iteratedDeriv 2 u t := by
  rw [det_criticalLineDerivativeMatrix, iteratedDeriv_succ, iteratedDeriv_one]

/-- **Derivative of angular momentum at $\varepsilon = 0$** (Eq. `(3.10)`): for any entire
function $g$ that is real-valued on the critical line with $u(t) = \mathrm{Re}\,g(\tfrac{1}{2} +
i t)$,
$$\left.\frac{\partial \mathcal{L}[g](t, \varepsilon)}{\partial \varepsilon}
\right|_{\varepsilon = 0} = (u'(t))^2 - u(t)\,u''(t).$$ -/
theorem hasDerivAt_angularMomentum_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ τ : ℝ, (g (stripPoint τ 0)).im = 0) (t : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ angularMomentum g t ε)
      ((deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t) ^ 2 -
        (g (stripPoint t 0)).re * deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t) 0 := by
  set u : ℝ → ℝ := fun τ ↦ (g (stripPoint τ 0)).re
  have hg' : Differentiable ℂ (deriv g) := hg.deriv
  have hd1 : HasDerivAt (fun δ : ℝ ↦ starRingEnd ℂ (g (stripPoint t δ)))
      (starRingEnd ℂ (deriv g (stripPoint t 0))) 0 :=
    (hasDerivAt_comp_stripPoint_snd' (hg (stripPoint t 0))).star
  have hd2 : HasDerivAt (fun δ : ℝ ↦ deriv g (stripPoint t δ))
      (deriv (deriv g) (stripPoint t 0)) 0 :=
    hasDerivAt_comp_stripPoint_snd' (hg' (stripPoint t 0))
  have hprod : HasDerivAt (fun δ : ℝ ↦ starRingEnd ℂ (g (stripPoint t δ)) *
      deriv g (stripPoint t δ))
      (starRingEnd ℂ (deriv g (stripPoint t 0)) * deriv g (stripPoint t 0) +
        starRingEnd ℂ (g (stripPoint t 0)) * deriv (deriv g) (stripPoint t 0)) 0 :=
    hd1.mul hd2
  have hre : HasDerivAt (fun δ : ℝ ↦
      (starRingEnd ℂ (g (stripPoint t δ)) * deriv g (stripPoint t δ)).re)
      (starRingEnd ℂ (deriv g (stripPoint t 0)) * deriv g (stripPoint t 0) +
        starRingEnd ℂ (g (stripPoint t 0)) * deriv (deriv g) (stripPoint t 0)).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hprod
  have hfun : (fun δ : ℝ ↦ angularMomentum g t δ) =
      (fun δ : ℝ ↦ (starRingEnd ℂ (g (stripPoint t δ)) * deriv g (stripPoint t δ)).re) :=
    funext fun δ ↦ angularMomentum_of_differentiableAt (hg (stripPoint t δ))
  rw [hfun]
  refine hre.congr_deriv ?_
  have hg0 : g (stripPoint t 0) = ((u t : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hreal t
  have hg1 : deriv g (stripPoint t 0) = -((deriv u t : ℝ) : ℂ) * Complex.I :=
    deriv_stripPoint_zero_eq_neg_mul_I hg hreal t
  have hg2 : deriv (deriv g) (stripPoint t 0) = -((deriv (deriv u) t : ℝ) : ℂ) :=
    deriv_deriv_stripPoint_zero_eq_neg hg hreal t
  rw [hg0, hg1, hg2]
  have hconj_u : starRingEnd ℂ ((u t : ℝ) : ℂ) = ((u t : ℝ) : ℂ) := Complex.conj_ofReal _
  have hconj_du : starRingEnd ℂ (-((deriv u t : ℝ) : ℂ) * Complex.I) =
      ((deriv u t : ℝ) : ℂ) * Complex.I := by
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj_u, hconj_du]
  have halg : (((deriv u t : ℝ) : ℂ) * Complex.I) * (-((deriv u t : ℝ) : ℂ) * Complex.I) +
      ((u t : ℝ) : ℂ) * -((deriv (deriv u) t : ℝ) : ℂ) =
      (((deriv u t : ℝ) : ℂ)) ^ 2 - ((u t : ℝ) : ℂ) * ((deriv (deriv u) t : ℝ) : ℂ) := by
    calc (((deriv u t : ℝ) : ℂ) * Complex.I) * (-((deriv u t : ℝ) : ℂ) * Complex.I) +
          ((u t : ℝ) : ℂ) * -((deriv (deriv u) t : ℝ) : ℂ)
        = (((deriv u t : ℝ) : ℂ)) ^ 2 * (-(Complex.I * Complex.I)) -
            ((u t : ℝ) : ℂ) * ((deriv (deriv u) t : ℝ) : ℂ) := by ring
      _ = (((deriv u t : ℝ) : ℂ)) ^ 2 -
            ((u t : ℝ) : ℂ) * ((deriv (deriv u) t : ℝ) : ℂ) := by
            rw [Complex.I_mul_I]; ring
  rw [halg]
  simp [sq]

/-- **Determinant form of Eq. `(3.10)`**:
$$\left.\frac{\partial \mathcal{L}[g](t, \varepsilon)}{\partial \varepsilon}
\right|_{\varepsilon = 0}
= \det\begin{pmatrix} u(t) & -u'(t) \\ u'(t) & -u''(t) \end{pmatrix}.$$ -/
theorem hasDerivAt_angularMomentum_zero_eq_det {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ τ : ℝ, (g (stripPoint τ 0)).im = 0) (t : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ angularMomentum g t ε)
      (Matrix.det
        ![![(fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t,
            -deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t],
          ![deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t,
            -deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t]]) 0 := by
  have h := hasDerivAt_angularMomentum_zero hg hreal t
  rwa [← det_criticalLineDerivativeMatrix (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t] at h

/-- Value of `deriv (fun ε ↦ angularMomentum g t ε) 0` for entire $g$ real-valued on the
critical line. -/
theorem deriv_angularMomentum_zero_eq {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ τ : ℝ, (g (stripPoint τ 0)).im = 0) (t : ℝ) :
    deriv (fun ε : ℝ ↦ angularMomentum g t ε) 0 =
      (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t) ^ 2 -
        (g (stripPoint t 0)).re * deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t :=
  (hasDerivAt_angularMomentum_zero hg hreal t).deriv

/-- Determinant value of `deriv (fun ε ↦ angularMomentum g t ε) 0`. -/
theorem deriv_angularMomentum_zero_eq_det {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ τ : ℝ, (g (stripPoint τ 0)).im = 0) (t : ℝ) :
    deriv (fun ε : ℝ ↦ angularMomentum g t ε) 0 =
      Matrix.det
        ![![(fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t,
            -deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t],
          ![deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t,
            -deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t]] :=
  (hasDerivAt_angularMomentum_zero_eq_det hg hreal t).deriv

/-- Eq. `(3.10)` specialized to the Riemann $\xi$ function (Section 3.4, final sentence). -/
theorem hasDerivAt_angularMomentum_riemannXi_zero_eq_det (t : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ angularMomentum riemannXi t ε)
      (Matrix.det
        ![![(fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re) t,
            -deriv (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re) t],
          ![deriv (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re) t,
            -deriv (deriv (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re)) t]]) 0 :=
  hasDerivAt_angularMomentum_zero_eq_det differentiable_riemannXi
    (fun τ ↦ by simpa [stripPoint_zero, riemannBigXi_def] using riemannBigXi_ofReal_im_eq_zero τ)
    t

/-- Expanded Eq. `(3.10)` specialized to `riemannXi`. -/
theorem hasDerivAt_angularMomentum_riemannXi_zero (t : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ angularMomentum riemannXi t ε)
      ((deriv (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re) t) ^ 2 -
        (riemannXi (stripPoint t 0)).re *
          deriv (deriv (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re)) t) 0 :=
  hasDerivAt_angularMomentum_zero differentiable_riemannXi
    (fun τ ↦ by simpa [stripPoint_zero, riemannBigXi_def] using riemannBigXi_ofReal_im_eq_zero τ)
    t

/-- Eq. `(3.10)` specialized to the critical-line rotation $\eta(s, \chi)$ of a primitive
nonprincipal Dirichlet character $\chi \ne 1$. -/
theorem hasDerivAt_angularMomentum_criticalLineEta_zero_eq_det {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (t : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ angularMomentum (criticalLineEta χ) t ε)
      (Matrix.det
        ![![criticalLineEtaReal χ t, -deriv (criticalLineEtaReal χ) t],
          ![deriv (criticalLineEtaReal χ) t, -deriv (deriv (criticalLineEtaReal χ)) t]]) 0 :=
  hasDerivAt_angularMomentum_zero_eq_det (differentiable_criticalLineEta hne)
    (im_criticalLineEta_stripPoint_zero hχ) t

/-- Expanded Eq. `(3.10)` specialized to `criticalLineEta χ`. -/
theorem hasDerivAt_angularMomentum_criticalLineEta_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (t : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ angularMomentum (criticalLineEta χ) t ε)
      ((deriv (criticalLineEtaReal χ) t) ^ 2 -
        criticalLineEtaReal χ t * deriv (deriv (criticalLineEtaReal χ)) t) 0 :=
  hasDerivAt_angularMomentum_zero (differentiable_criticalLineEta hne)
    (im_criticalLineEta_stripPoint_zero hχ) t

/-! ### Critical-point sign criterion (Eq. `(3.11)`) and local-extrema characterization -/

/-- **Critical-point sign criterion** (Eq. `(3.11)`): at any critical point $u'(t) = 0$,
positivity of $(u'(t))^2 - u(t)\,u''(t)$ reduces to
$$u(t)\,(-u''(t)) > 0.$$ -/
theorem critical_point_sign_of_deriv_angularMomentum_zero_pos {u : ℝ → ℝ} {t : ℝ}
    (hpos : 0 < (deriv u t) ^ 2 - u t * deriv (deriv u) t)
    (hcrit : deriv u t = 0) :
    0 < u t * (-deriv (deriv u) t) := by
  rw [hcrit] at hpos
  linarith

/-- Same critical-point sign criterion expressed directly in terms of
$\left.\partial_\varepsilon \mathcal{L}[g](t, \varepsilon)\right|_{\varepsilon = 0} > 0$. -/
theorem critical_point_sign_of_hasDerivAt_angularMomentum_zero_pos {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hreal : ∀ τ : ℝ, (g (stripPoint τ 0)).im = 0) {t : ℝ}
    (hpos : 0 < deriv (fun ε : ℝ ↦ angularMomentum g t ε) 0)
    (hcrit : deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t = 0) :
    0 < (g (stripPoint t 0)).re *
      (-deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t) := by
  rw [deriv_angularMomentum_zero_eq hg hreal t] at hpos
  exact critical_point_sign_of_deriv_angularMomentum_zero_pos hpos hcrit

/-- Non-degeneracy at a critical point satisfying $u(t)\,(-u''(t)) > 0$: neither $u(t)$ nor
$u''(t)$ can vanish. -/
theorem nondegenerate_of_critical_point_sign {u : ℝ → ℝ} {t : ℝ}
    (hprod : 0 < u t * (-deriv (deriv u) t)) :
    u t ≠ 0 ∧ deriv (deriv u) t ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro hu0
    rw [hu0, zero_mul] at hprod
    exact lt_irrefl 0 hprod
  · intro hdd0
    rw [hdd0, neg_zero, mul_zero] at hprod
    exact lt_irrefl 0 hprod

/-- At a local maximum $t_0$ of a continuous function $u : \mathbb{R} \to \mathbb{R}$ satisfying
the critical-point sign condition $u'(t) = 0 \implies u(t)\,(-u''(t)) > 0$, we have
$u(t_0) > 0$ and $u''(t_0) < 0$. -/
theorem pos_and_deriv_deriv_neg_of_isLocalMax_of_critical_point_sign {u : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContinuousAt u t₀)
    (hsign : ∀ t : ℝ, deriv u t = 0 → 0 < u t * (-deriv (deriv u) t))
    (hmax : IsLocalMax u t₀) :
    0 < u t₀ ∧ deriv (deriv u) t₀ < 0 := by
  have hd : deriv u t₀ = 0 := hmax.deriv_eq_zero
  have hprod : 0 < u t₀ * (-deriv (deriv u) t₀) := hsign t₀ hd
  have hnonpos : deriv (deriv u) t₀ ≤ 0 := TauCeti.deriv_deriv_nonpos_of_isLocalMax hu hmax
  have hne : deriv (deriv u) t₀ ≠ 0 := (nondegenerate_of_critical_point_sign hprod).2
  have hneg : deriv (deriv u) t₀ < 0 := lt_of_le_of_ne hnonpos hne
  have hpos_neg : 0 < -deriv (deriv u) t₀ := neg_pos.mpr hneg
  exact ⟨pos_of_mul_pos_left hprod hpos_neg.le, hneg⟩

/-- At a local minimum $t_0$ of a continuous function $u : \mathbb{R} \to \mathbb{R}$ satisfying
the critical-point sign condition $u'(t) = 0 \implies u(t)\,(-u''(t)) > 0$, we have
$u(t_0) < 0$ and $u''(t_0) > 0$. -/
theorem neg_and_deriv_deriv_pos_of_isLocalMin_of_critical_point_sign {u : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContinuousAt u t₀)
    (hsign : ∀ t : ℝ, deriv u t = 0 → 0 < u t * (-deriv (deriv u) t))
    (hmin : IsLocalMin u t₀) :
    u t₀ < 0 ∧ 0 < deriv (deriv u) t₀ := by
  have hd : deriv u t₀ = 0 := hmin.deriv_eq_zero
  have hprod : 0 < u t₀ * (-deriv (deriv u) t₀) := hsign t₀ hd
  have hnonneg : 0 ≤ deriv (deriv u) t₀ := TauCeti.deriv_deriv_nonneg_of_isLocalMin hu hmin
  have hne : deriv (deriv u) t₀ ≠ 0 := (nondegenerate_of_critical_point_sign hprod).2
  have hpos : 0 < deriv (deriv u) t₀ := lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hprod' : 0 < (-u t₀) * deriv (deriv u) t₀ := by linarith
  exact ⟨neg_pos.mp (pos_of_mul_pos_left hprod' hpos.le), hpos⟩

/-- **Local-extrema sign characterization from Eq. `(3.11)`**: if a continuous function
$u : \mathbb{R} \to \mathbb{R}$ satisfies $u'(t) = 0 \implies u(t)\,(-u''(t)) > 0$, then:
(a) every critical point is non-degenerate ($u(t) \ne 0$ and $u''(t) \ne 0$),
(b) every local maximum $t_0$ has $u(t_0) > 0$ and $u''(t_0) < 0$, and
(c) every local minimum $t_0$ has $u(t_0) < 0$ and $u''(t_0) > 0$. -/
theorem localMax_pos_and_localMin_neg_of_critical_point_sign {u : ℝ → ℝ}
    (hu : Continuous u)
    (hsign : ∀ t : ℝ, deriv u t = 0 → 0 < u t * (-deriv (deriv u) t)) :
    (∀ t : ℝ, deriv u t = 0 → u t ≠ 0 ∧ deriv (deriv u) t ≠ 0) ∧
      (∀ t₀ : ℝ, IsLocalMax u t₀ → 0 < u t₀ ∧ deriv (deriv u) t₀ < 0) ∧
      (∀ t₀ : ℝ, IsLocalMin u t₀ → u t₀ < 0 ∧ 0 < deriv (deriv u) t₀) :=
  ⟨fun _ ht ↦ nondegenerate_of_critical_point_sign (hsign _ ht),
   fun t₀ hmax ↦ pos_and_deriv_deriv_neg_of_isLocalMax_of_critical_point_sign
     (hu.continuousAt (x := t₀)) hsign hmax,
   fun t₀ hmin ↦ neg_and_deriv_deriv_pos_of_isLocalMin_of_critical_point_sign
     (hu.continuousAt (x := t₀)) hsign hmin⟩

/-- Application of `localMax_pos_and_localMin_neg_of_critical_point_sign` to the critical-line
profile $u(t) = \mathrm{Re}\,g(\tfrac{1}{2} + i t)$ of any entire function $g$ real-valued on
the critical line whenever
$\left.\partial_\varepsilon \mathcal{L}[g](t, \varepsilon)\right|_{\varepsilon = 0} > 0$. -/
theorem localMax_pos_and_localMin_neg_of_deriv_angularMomentum_zero_pos {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hreal : ∀ τ : ℝ, (g (stripPoint τ 0)).im = 0)
    (hpos : ∀ t : ℝ, 0 < deriv (fun ε : ℝ ↦ angularMomentum g t ε) 0) :
    (∀ t : ℝ, deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t = 0 →
      (g (stripPoint t 0)).re ≠ 0 ∧
        deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t ≠ 0) ∧
    (∀ t₀ : ℝ, IsLocalMax (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t₀ →
      0 < (g (stripPoint t₀ 0)).re ∧
        deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t₀ < 0) ∧
    (∀ t₀ : ℝ, IsLocalMin (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t₀ →
      (g (stripPoint t₀ 0)).re < 0 ∧
        0 < deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t₀) := by
  have hu : Continuous (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) :=
    Complex.continuous_re.comp
      (hg.continuous.comp (Continuous.add continuous_const
        (Complex.continuous_ofReal.mul continuous_const)))
  exact localMax_pos_and_localMin_neg_of_critical_point_sign hu
    (fun t ht ↦ critical_point_sign_of_hasDerivAt_angularMomentum_zero_pos hg hreal (hpos t) ht)

/-- Specialization of the local-extrema sign property to `riemannXi` (Section 3.4). -/
theorem localMax_pos_and_localMin_neg_riemannXi_of_deriv_angularMomentum_zero_pos
    (hpos : ∀ t : ℝ, 0 < deriv (fun ε : ℝ ↦ angularMomentum riemannXi t ε) 0) :
    (∀ t : ℝ, deriv (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re) t = 0 →
      (riemannXi (stripPoint t 0)).re ≠ 0 ∧
        deriv (deriv (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re)) t ≠ 0) ∧
    (∀ t₀ : ℝ, IsLocalMax (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re) t₀ →
      0 < (riemannXi (stripPoint t₀ 0)).re ∧
        deriv (deriv (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re)) t₀ < 0) ∧
    (∀ t₀ : ℝ, IsLocalMin (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re) t₀ →
      (riemannXi (stripPoint t₀ 0)).re < 0 ∧
        0 < deriv (deriv (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re)) t₀) :=
  localMax_pos_and_localMin_neg_of_deriv_angularMomentum_zero_pos differentiable_riemannXi
    (fun τ ↦ by simpa [stripPoint_zero, riemannBigXi_def] using riemannBigXi_ofReal_im_eq_zero τ)
    hpos

/-- Specialization of the local-extrema sign property to `criticalLineEtaReal χ` for a primitive
nonprincipal Dirichlet character $\chi \ne 1$ (Section 3.4). -/
theorem localMax_pos_and_localMin_neg_criticalLineEta_of_deriv_angularMomentum_zero_pos
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (hpos : ∀ t : ℝ, 0 < deriv (fun ε : ℝ ↦ angularMomentum (criticalLineEta χ) t ε) 0) :
    (∀ t : ℝ, deriv (criticalLineEtaReal χ) t = 0 →
      criticalLineEtaReal χ t ≠ 0 ∧ deriv (deriv (criticalLineEtaReal χ)) t ≠ 0) ∧
    (∀ t₀ : ℝ, IsLocalMax (criticalLineEtaReal χ) t₀ →
      0 < criticalLineEtaReal χ t₀ ∧ deriv (deriv (criticalLineEtaReal χ)) t₀ < 0) ∧
    (∀ t₀ : ℝ, IsLocalMin (criticalLineEtaReal χ) t₀ →
      criticalLineEtaReal χ t₀ < 0 ∧ 0 < deriv (deriv (criticalLineEtaReal χ)) t₀) :=
  localMax_pos_and_localMin_neg_of_deriv_angularMomentum_zero_pos
    (differentiable_criticalLineEta hne) (im_criticalLineEta_stripPoint_zero hχ) hpos

/-- **Forward implication from critical-strip angular momentum positivity**: if $g$ is entire and
real-valued on the critical line and $\mathcal{L}[g](t, \varepsilon) > 0$ for all
$\varepsilon > 0$, then
$$\left.\frac{\partial \mathcal{L}[g](t, \varepsilon)}{\partial \varepsilon}
\right|_{\varepsilon = 0} = (u'(t))^2 - u(t)\,u''(t) \ge 0.$$ -/
theorem deriv_angularMomentum_zero_nonneg_of_pos {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ τ : ℝ, (g (stripPoint τ 0)).im = 0) (t : ℝ)
    (hpos : ∀ ε : ℝ, 0 < ε → 0 < angularMomentum g t ε) :
    0 ≤ deriv (fun ε : ℝ ↦ angularMomentum g t ε) 0 ∧
      0 ≤ (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t) ^ 2 -
        (g (stripPoint t 0)).re * deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t := by
  have hd : Differentiable ℝ (fun τ : ℝ ↦ g (stripPoint τ 0)) := fun τ ↦
    (hasDerivAt_comp_stripPoint_fst' (hg (stripPoint τ 0))).differentiableAt
  have hzero : angularMomentum g t 0 = 0 :=
    angularMomentum_eq_zero_of_im_stripPoint_zero hreal (hd t)
  have hderiv := hasDerivAt_angularMomentum_zero hg hreal t
  have hslope : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (angularMomentum g t ε - angularMomentum g t 0))
      (𝓝[≠] 0) (𝓝 ((deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t) ^ 2 -
        (g (stripPoint t 0)).re * deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t)) := by
    simpa using hderiv.tendsto_slope_zero
  have hslope_gt : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (angularMomentum g t ε - angularMomentum g t 0))
      (𝓝[>] 0) (𝓝 ((deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t) ^ 2 -
        (g (stripPoint t 0)).re * deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t)) :=
    hslope.mono_left (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx))
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ ε⁻¹ • (angularMomentum g t ε - angularMomentum g t 0) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hzero, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hε.le) (hpos ε hε).le
  have hnonneg : 0 ≤ (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re) t) ^ 2 -
      (g (stripPoint t 0)).re * deriv (deriv (fun τ : ℝ ↦ (g (stripPoint τ 0)).re)) t :=
    ge_of_tendsto hslope_gt hev
  exact ⟨by rw [hderiv.deriv]; exact hnonneg, hnonneg⟩

/-- Forward implication specialized to `riemannXi`: if $\mathcal{L}[\xi](t, \varepsilon) > 0$
for all $\varepsilon > 0$, then
$\left.\partial_\varepsilon \mathcal{L}[\xi](t, \varepsilon)\right|_{\varepsilon = 0} \ge 0$. -/
theorem deriv_angularMomentum_riemannXi_zero_nonneg_of_pos (t : ℝ)
    (hpos : ∀ ε : ℝ, 0 < ε → 0 < angularMomentum riemannXi t ε) :
    0 ≤ deriv (fun ε : ℝ ↦ angularMomentum riemannXi t ε) 0 ∧
      0 ≤ (deriv (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re) t) ^ 2 -
        (riemannXi (stripPoint t 0)).re *
          deriv (deriv (fun τ : ℝ ↦ (riemannXi (stripPoint τ 0)).re)) t :=
  deriv_angularMomentum_zero_nonneg_of_pos differentiable_riemannXi
    (fun τ ↦ by simpa [stripPoint_zero, riemannBigXi_def] using riemannBigXi_ofReal_im_eq_zero τ)
    t hpos

/-- Forward implication specialized to `criticalLineEta χ` (equivalently
`χ.completedXi`): if $\mathcal{L}[\eta(\cdot, \chi)](t, \varepsilon) > 0$ for all
$\varepsilon > 0$, then
$\left.\partial_\varepsilon \mathcal{L}[\eta(\cdot, \chi)](t, \varepsilon)\right|_{\varepsilon = 0}
\ge 0$. -/
theorem deriv_angularMomentum_criticalLineEta_zero_nonneg_of_pos {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (t : ℝ)
    (hpos : ∀ ε : ℝ, 0 < ε → 0 < angularMomentum (criticalLineEta χ) t ε) :
    0 ≤ deriv (fun ε : ℝ ↦ angularMomentum (criticalLineEta χ) t ε) 0 ∧
      0 ≤ (deriv (criticalLineEtaReal χ) t) ^ 2 -
        criticalLineEtaReal χ t * deriv (deriv (criticalLineEtaReal χ)) t :=
  deriv_angularMomentum_zero_nonneg_of_pos (differentiable_criticalLineEta hne)
    (im_criticalLineEta_stripPoint_zero hχ) t hpos

end Papers.arxiv_2501_10826
