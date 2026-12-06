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

public import PaperLib.NumberTheory.LFunctions.RiemannSiegel
public import PaperLib.NumberTheory.LSeries.RiemannXi.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Phase Variation and Angular Momentum of Completed Zeta and Dirichlet L-Functions

Formalizes Section 2 (`\label{VarPhase}`, `\label{AngMomDef}`, `\label{Lemma1AngMom}`,
`\label{Lemma2AngMom}`) of Giovanni Lodone, *"Phase variation and angular momentum of the
Riemann, and, Dirichlet Xi functions"* (`arXiv:2501.10826v1`).

## Main declarations

- `Papers.arxiv_2501_10826.stripPoint`: critical-strip parametrization
  $s(t, \varepsilon) = \frac{1}{2} + \varepsilon + i t$.
- `Papers.arxiv_2501_10826.angularMomentum`: angular momentum
  $\mathcal{L}[f](t, \varepsilon) = \det\begin{pmatrix} \mathrm{Re}\,f & \mathrm{Im}\,f \\
  \partial_t \mathrm{Re}\,f & \partial_t \mathrm{Im}\,f \end{pmatrix}
  = \mathrm{Im}(\overline{f(s)}\,\partial_t f(s))$.
- `Papers.arxiv_2501_10826.angularMomentum_eq_det`,
  `Papers.arxiv_2501_10826.angularMomentum_of_differentiableAt`,
  `Papers.arxiv_2501_10826.angularMomentum_eq_normSq_mul_re_logDeriv`: determinant, holomorphic,
  and logarithmic-derivative identities.
- `Papers.arxiv_2501_10826.hasDerivAt_arctan_im_div_re`: phase derivative formula.
- `Papers.arxiv_2501_10826.angularMomentum_riemannXi_zero`,
  `Papers.arxiv_2501_10826.angularMomentum_completedXi_zero`: vanishing on the critical line
  $\varepsilon = 0$ for $\xi(s)$ and $\xi(s, \chi_{\mathrm{primitive}})$.
- `Papers.arxiv_2501_10826.angularMomentum_const_mul`: First Lemma on angular momentum.
- `Papers.arxiv_2501_10826.angularMomentum_mul`: Second Lemma on angular momentum.
- `Papers.arxiv_2501_10826.angularMomentum_cexp_linear`,
  `Papers.arxiv_2501_10826.hadamardExpTrunc`,
  `Papers.arxiv_2501_10826.angularMomentum_hadamardExpTrunc`: angular momentum of exponential
  Hadamard factors and finite-truncation remainder behavior.

## Source correspondence

- `AngMomPaper18Gen25-v1.tex`:
  - Eq. `(1.2)`: `stripPoint`.
  - Eq. `(2.1)` (`\label{VarPhase}`): `hasDerivAt_arctan_im_div_re`,
    `im_logDeriv_stripPoint_eq_div_normSq`.
  - Eq. `(2.2)` (`\label{AngMomDef}`): `angularMomentum`, `angularMomentum_eq_det`,
    `angularMomentum_riemannXi_zero`.
  - Subsection `\label{Lemma1AngMom}`, Eq. `(2.3)` (`\label{lemma1}`):
    `angularMomentum_const_mul`, `angularMomentum_completedXi_zero`.
  - Subsection `\label{Lemma2AngMom}`, Eq. `(2.4)` (`\label{lemma2}`), Eqs. `(2.6)–(2.8)`:
    `angularMomentum_mul`, `angularMomentum_cexp_linear`, `hadamardExpTrunc`,
    `angularMomentum_hadamardExpTrunc`.
-/

public section

open Complex Real Filter Topology Set
open scoped ComplexConjugate

namespace Papers.arxiv_2501_10826

/-! ### Critical-strip coordinates and angular momentum -/

/-- Critical-strip parametrization $s(t, \varepsilon) = \frac{1}{2} + \varepsilon + i t$. -/
@[expose] noncomputable def stripPoint (t ε : ℝ) : ℂ :=
  (1 / 2 : ℂ) + (ε : ℂ) + (t : ℂ) * Complex.I

theorem stripPoint_def (t ε : ℝ) :
    stripPoint t ε = (1 / 2 : ℂ) + (ε : ℂ) + (t : ℂ) * Complex.I := rfl

@[simp]
theorem stripPoint_re (t ε : ℝ) : (stripPoint t ε).re = 1 / 2 + ε := by
  simp [stripPoint]

@[simp]
theorem stripPoint_im (t ε : ℝ) : (stripPoint t ε).im = t := by
  simp [stripPoint]

@[simp]
theorem stripPoint_zero (t : ℝ) : stripPoint t 0 = (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by
  simp [stripPoint]

theorem hasDerivAt_stripPoint_fst (t ε : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ stripPoint τ ε) Complex.I t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * Complex.I) (1 * Complex.I) t :=
    (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
  simpa [stripPoint, add_assoc] using h1.const_add ((1 / 2 : ℂ) + (ε : ℂ))

theorem hasDerivAt_stripPoint_snd (t ε : ℝ) :
    HasDerivAt (fun δ : ℝ ↦ stripPoint t δ) 1 ε := by
  have h1 : HasDerivAt (fun δ : ℝ ↦ (1 / 2 : ℂ) + (δ : ℂ)) (0 + 1) ε :=
    (hasDerivAt_const ε (1 / 2 : ℂ)).add Complex.ofRealCLM.hasDerivAt
  simpa [stripPoint] using h1.add_const ((t : ℂ) * Complex.I)

/-- Angular momentum of a complex function $f$ along $s(t, \varepsilon) = \frac{1}{2} + \varepsilon
+ i t$ at fixed $\varepsilon$:
$$\mathcal{L}[f](t, \varepsilon) = \mathrm{Im}\!\left(\overline{f(s(t, \varepsilon))}\,
\frac{\partial}{\partial t} f(s(t, \varepsilon))\right).$$ -/
@[expose] noncomputable def angularMomentum (f : ℂ → ℂ) (t ε : ℝ) : ℝ :=
  (starRingEnd ℂ (f (stripPoint t ε)) * deriv (fun τ : ℝ ↦ f (stripPoint τ ε)) t).im

theorem angularMomentum_def (f : ℂ → ℂ) (t ε : ℝ) :
    angularMomentum f t ε =
      (starRingEnd ℂ (f (stripPoint t ε)) * deriv (fun τ : ℝ ↦ f (stripPoint τ ε)) t).im := rfl

private lemma hasDerivAt_re_comp {g : ℝ → ℂ} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    HasDerivAt (fun τ : ℝ ↦ (g τ).re) (deriv g t).re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt

private lemma hasDerivAt_im_comp {g : ℝ → ℂ} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    HasDerivAt (fun τ : ℝ ↦ (g τ).im) (deriv g t).im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt

/-- Determinant expansion of angular momentum:
$$\mathcal{L}[f](t, \varepsilon) = \det\begin{pmatrix} \mathrm{Re}\,f & \mathrm{Im}\,f \\
\partial_t \mathrm{Re}\,f & \partial_t \mathrm{Im}\,f \end{pmatrix}.$$ -/
theorem angularMomentum_eq_det {f : ℂ → ℂ} {t ε : ℝ}
    (hf : DifferentiableAt ℝ (fun τ : ℝ ↦ f (stripPoint τ ε)) t) :
    angularMomentum f t ε =
      (f (stripPoint t ε)).re * deriv (fun τ : ℝ ↦ (f (stripPoint τ ε)).im) t -
        (f (stripPoint t ε)).im * deriv (fun τ : ℝ ↦ (f (stripPoint τ ε)).re) t := by
  rw [angularMomentum_def, (hasDerivAt_re_comp hf).deriv, (hasDerivAt_im_comp hf).deriv]
  simp
  ring

private lemma hasDerivAt_comp_stripPoint_fst {g : ℂ → ℂ} {t ε : ℝ}
    (hg : DifferentiableAt ℂ g (stripPoint t ε)) :
    HasDerivAt (fun τ : ℝ ↦ g (stripPoint τ ε)) (Complex.I * deriv g (stripPoint t ε)) t := by
  have h1 := HasDerivAt.scomp t hg.hasDerivAt (hasDerivAt_stripPoint_fst t ε)
  simpa [Function.comp_def, smul_eq_mul] using h1

/-- For a complex-differentiable function $f$, $\mathcal{L}[f](t, \varepsilon) =
\mathrm{Re}(\overline{f(s)}\,f'(s))$. -/
theorem angularMomentum_of_differentiableAt {f : ℂ → ℂ} {t ε : ℝ}
    (hf : DifferentiableAt ℂ f (stripPoint t ε)) :
    angularMomentum f t ε =
      (starRingEnd ℂ (f (stripPoint t ε)) * deriv f (stripPoint t ε)).re := by
  rw [angularMomentum_def, (hasDerivAt_comp_stripPoint_fst hf).deriv]
  have hmul : starRingEnd ℂ (f (stripPoint t ε)) * (Complex.I * deriv f (stripPoint t ε)) =
      (starRingEnd ℂ (f (stripPoint t ε)) * deriv f (stripPoint t ε)) * Complex.I := by ring
  rw [hmul, Complex.mul_I_im]

/-- Away from zeros of a complex-differentiable function $f$,
$\mathcal{L}[f](t, \varepsilon) = \|f(s)\|^2\,\mathrm{Re}(f'(s)/f(s))$. -/
theorem angularMomentum_eq_normSq_mul_re_logDeriv {f : ℂ → ℂ} {t ε : ℝ}
    (hf : DifferentiableAt ℂ f (stripPoint t ε)) (hne : f (stripPoint t ε) ≠ 0) :
    angularMomentum f t ε =
      ‖f (stripPoint t ε)‖ ^ 2 * (logDeriv f (stripPoint t ε)).re := by
  rw [angularMomentum_of_differentiableAt hf, logDeriv_apply]
  have hconj : starRingEnd ℂ (f (stripPoint t ε)) =
      ((‖f (stripPoint t ε)‖ ^ 2 : ℝ) : ℂ) * (f (stripPoint t ε))⁻¹ := by
    apply mul_right_cancel₀ hne
    rw [Complex.conj_mul', mul_assoc, inv_mul_cancel₀ hne, mul_one, Complex.ofReal_pow]
  rw [hconj, mul_assoc, ← div_eq_inv_mul, Complex.re_ofReal_mul]

/-- Phase-derivative identity (`\label{VarPhase}`, Eq. `(2.1)`): wherever $\mathrm{Re}\,f(s) \ne 0$,
$$\frac{\partial}{\partial t}\arctan\!\left(\frac{\mathrm{Im}\,f(s)}{\mathrm{Re}\,f(s)}\right)
= \frac{\mathcal{L}[f](t, \varepsilon)}{\|f(s)\|^2}.$$ -/
theorem hasDerivAt_arctan_im_div_re {f : ℂ → ℂ} {t ε : ℝ}
    (hf : DifferentiableAt ℝ (fun τ : ℝ ↦ f (stripPoint τ ε)) t)
    (hre : (f (stripPoint t ε)).re ≠ 0) :
    HasDerivAt (fun τ : ℝ ↦ Real.arctan ((f (stripPoint τ ε)).im / (f (stripPoint τ ε)).re))
      (angularMomentum f t ε / ‖f (stripPoint t ε)‖ ^ 2) t := by
  have hd_re : HasDerivAt (fun τ : ℝ ↦ (f (stripPoint τ ε)).re)
      (deriv (fun τ : ℝ ↦ (f (stripPoint τ ε)).re) t) t := by
    rw [(hasDerivAt_re_comp hf).deriv]; exact hasDerivAt_re_comp hf
  have hd_im : HasDerivAt (fun τ : ℝ ↦ (f (stripPoint τ ε)).im)
      (deriv (fun τ : ℝ ↦ (f (stripPoint τ ε)).im) t) t := by
    rw [(hasDerivAt_im_comp hf).deriv]; exact hasDerivAt_im_comp hf
  have hd_div := hd_im.div hd_re hre
  have hd_atan := (Real.hasDerivAt_arctan _).comp t hd_div
  refine hd_atan.congr_deriv ?_
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [angularMomentum_eq_det hf, Complex.sq_norm, Complex.normSq_apply]
  set u := (f (stripPoint t ε)).re
  set v := (f (stripPoint t ε)).im
  have h1 : 1 + (v / u) ^ 2 = (u * u + v * v) / u ^ 2 := by field_simp [hre]
  rw [h1]
  field_simp [hre]

/-- Imaginary logarithmic-derivative form of phase variation:
$\mathrm{Im}(\partial_t f / f) = \mathcal{L}[f](t, \varepsilon) / \|f(s)\|^2$. -/
theorem im_logDeriv_stripPoint_eq_div_normSq (f : ℂ → ℂ) (t ε : ℝ) :
    (deriv (fun τ : ℝ ↦ f (stripPoint τ ε)) t / f (stripPoint t ε)).im =
      angularMomentum f t ε / ‖f (stripPoint t ε)‖ ^ 2 := by
  rw [angularMomentum_def, div_eq_mul_inv, Complex.inv_def, ← mul_assoc,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    mul_comm (deriv _ t), mul_comm, ← div_eq_inv_mul, Complex.normSq_eq_norm_sq]

/-- On the critical line $\varepsilon = 0$, $\mathcal{L}[\xi](t, 0) = 0$. -/
theorem angularMomentum_riemannXi_zero (t : ℝ) :
    angularMomentum riemannXi t 0 = 0 := by
  have hd : Differentiable ℝ (fun τ : ℝ ↦ riemannXi (stripPoint τ 0)) := fun τ ↦
    (hasDerivAt_comp_stripPoint_fst (differentiable_riemannXi (stripPoint τ 0))).differentiableAt
  rw [angularMomentum_eq_det (hd t)]
  have him0 : ∀ τ : ℝ, (riemannXi (stripPoint τ 0)).im = 0 := fun τ ↦ by
    simpa [stripPoint_zero, riemannBigXi_def] using riemannBigXi_ofReal_im_eq_zero τ
  simp_rw [him0]
  simp

/-! ### First Lemma on angular momentum (`\label{Lemma1AngMom}`) -/

/-- **First Lemma on angular momentum** (`\label{Lemma1AngMom}`, Eq. `(2.3)`): for any complex
constant $F \in \mathbb{C}$, $\mathcal{L}[F \cdot A](t, \varepsilon) = \|F\|^2\,\mathcal{L}[A](t,
\varepsilon)$. -/
theorem angularMomentum_const_mul (F : ℂ) (A : ℂ → ℂ) (t ε : ℝ) :
    angularMomentum (fun s ↦ F * A s) t ε = ‖F‖ ^ 2 * angularMomentum A t ε := by
  rw [angularMomentum_def, angularMomentum_def, map_mul, deriv_const_mul_field]
  have hmul : starRingEnd ℂ F * starRingEnd ℂ (A (stripPoint t ε)) *
      (F * deriv (fun τ : ℝ ↦ A (stripPoint τ ε)) t) =
      ((‖F‖ ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ (A (stripPoint t ε)) * deriv (fun τ : ℝ ↦ A (stripPoint τ ε)) t) := by
    calc _ = (starRingEnd ℂ F * F) *
            (starRingEnd ℂ (A (stripPoint t ε)) * deriv (fun τ : ℝ ↦ A (stripPoint τ ε)) t) := by
          ring
      _ = ((‖F‖ ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ (A (stripPoint t ε)) * deriv (fun τ : ℝ ↦ A (stripPoint τ ε)) t) := by
          rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [hmul, Complex.im_ofReal_mul]

/-- Application of Lemma 1 to $\xi(s, \chi_{\mathrm{primitive}})$ on the critical line
$\varepsilon = 0$: for every primitive Dirichlet character $\chi$,
$\mathcal{L}[\xi(\cdot, \chi)](t, 0) = 0$. -/
theorem angularMomentum_completedXi_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t : ℝ) :
    angularMomentum χ.completedXi t 0 = 0 := by
  rcases eq_or_ne q 1 with rfl | hq
  · have hmod : χ.completedXi = completedRiemannZeta :=
      funext (DirichletCharacter.completedXi_modOne χ)
    rw [hmod]
    have hd : Differentiable ℝ (fun τ : ℝ ↦ completedRiemannZeta (stripPoint τ 0)) := fun τ ↦ by
      have h0 : stripPoint τ 0 ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
      have h1 : stripPoint τ 0 ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this
      exact (hasDerivAt_comp_stripPoint_fst (differentiableAt_completedZeta h0 h1)).differentiableAt
    rw [angularMomentum_eq_det (hd t)]
    have him0 : ∀ τ : ℝ, (completedRiemannZeta (stripPoint τ 0)).im = 0 := fun τ ↦ by
      have hconj : conj (completedRiemannZeta (stripPoint τ 0)) =
          completedRiemannZeta (stripPoint τ 0) := by
        calc conj (completedRiemannZeta (stripPoint τ 0))
            = completedRiemannZeta (conj (stripPoint τ 0)) := (completedRiemannZeta_conj _).symm
          _ = completedRiemannZeta (1 - stripPoint τ 0) := by
              congr 1; apply Complex.ext <;> simp; norm_num
          _ = completedRiemannZeta (stripPoint τ 0) := completedRiemannZeta_one_sub _
      exact Complex.conj_eq_iff_im.mp hconj
    simp_rw [him0]
    simp
  · have hne : χ ≠ 1 := fun h1 ↦ hq (by rw [DirichletCharacter.IsPrimitive, h1,
      DirichletCharacter.conductor_one] at hχ; exact hχ.symm)
    let w : ℂ := χ.rootNumber ^ (-(1 / 2 : ℂ))
    have hnorm_ε : ‖χ.rootNumber‖ = 1 := by
      have hfe := TauCeti.LFunctions.dirichletData_hasFunctionalEquation χ hχ
      simpa [TauCeti.LFunctions.dirichletData_rootNumber] using hfe.norm_rootNumber
    have hw_norm : ‖w‖ = 1 := PaperLib.LSeries.norm_cpow_neg_half_of_norm_eq_one hnorm_ε
    have hw_mul : χ.rootNumber * w = conj w :=
      PaperLib.LSeries.mul_cpow_neg_half_eq_conj_of_norm_eq_one hnorm_ε
    have hrot : angularMomentum (fun s ↦ w * χ.completedXi s) t 0 =
        angularMomentum χ.completedXi t 0 := by
      rw [angularMomentum_const_mul, hw_norm, one_pow, one_mul]
    rw [← hrot]
    have hd : Differentiable ℝ (fun τ : ℝ ↦ w * χ.completedXi (stripPoint τ 0)) := fun τ ↦
      (hasDerivAt_comp_stripPoint_fst
        ((DirichletCharacter.differentiable_completedXi hne (stripPoint τ 0)).const_mul
          w)).differentiableAt
    rw [angularMomentum_eq_det (hd t)]
    have him0 : ∀ τ : ℝ, (w * χ.completedXi (stripPoint τ 0)).im = 0 := fun τ ↦ by
      have h0 : conj (stripPoint τ 0) ≠ 0 ∨ q ≠ 1 := Or.inr hq
      have h1 : conj (stripPoint τ 0) ≠ 1 ∨ χ ≠ 1 := Or.inr hne
      have hconj_s : conj (stripPoint τ 0) = 1 - stripPoint τ 0 := by
        apply Complex.ext <;> simp; norm_num
      have hconj : conj (w * χ.completedXi (stripPoint τ 0)) =
          w * χ.completedXi (stripPoint τ 0) := by
        calc conj (w * χ.completedXi (stripPoint τ 0))
            = conj w * conj (χ.completedXi (stripPoint τ 0)) := map_mul _ _ _
          _ = conj w * χ⁻¹.completedXi (conj (stripPoint τ 0)) := by
              rw [χ.completedXi_inv_conj h0 h1, Complex.conj_conj]
          _ = conj w * χ⁻¹.completedXi (1 - stripPoint τ 0) := by rw [hconj_s]
          _ = (χ.rootNumber * w) * χ⁻¹.completedXi (1 - stripPoint τ 0) := by rw [hw_mul]
          _ = w * (χ.rootNumber * χ⁻¹.completedXi (1 - stripPoint τ 0)) := by ring
          _ = w * χ.completedXi (stripPoint τ 0) := by
              rw [← DirichletCharacter.completedXi_eq_rootNumber_mul_one_sub hχ]
      exact Complex.conj_eq_iff_im.mp hconj
    simp_rw [him0]
    simp

/-! ### Second Lemma on angular momentum (`\label{Lemma2AngMom}`) -/

/-- **Second Lemma on angular momentum** (`\label{Lemma2AngMom}`, Eq. `(2.4)`): product rule
$$\mathcal{L}[F \cdot A](t, \varepsilon) = \|F(s)\|^2\,\mathcal{L}[A](t, \varepsilon)
+ \|A(s)\|^2\,\mathcal{L}[F](t, \varepsilon).$$ -/
theorem angularMomentum_mul {F A : ℂ → ℂ} {t ε : ℝ}
    (hF : DifferentiableAt ℝ (fun τ : ℝ ↦ F (stripPoint τ ε)) t)
    (hA : DifferentiableAt ℝ (fun τ : ℝ ↦ A (stripPoint τ ε)) t) :
    angularMomentum (fun s ↦ F s * A s) t ε =
      ‖F (stripPoint t ε)‖ ^ 2 * angularMomentum A t ε +
        ‖A (stripPoint t ε)‖ ^ 2 * angularMomentum F t ε := by
  have hd : deriv (fun τ : ℝ ↦ F (stripPoint τ ε) * A (stripPoint τ ε)) t =
      deriv (fun τ : ℝ ↦ F (stripPoint τ ε)) t * A (stripPoint t ε) +
        F (stripPoint t ε) * deriv (fun τ : ℝ ↦ A (stripPoint τ ε)) t :=
    (hF.hasDerivAt.mul hA.hasDerivAt).deriv
  rw [angularMomentum_def, angularMomentum_def, angularMomentum_def, hd, map_mul]
  set f₀ := F (stripPoint t ε)
  set a₀ := A (stripPoint t ε)
  set f' := deriv (fun τ : ℝ ↦ F (stripPoint τ ε)) t
  set a' := deriv (fun τ : ℝ ↦ A (stripPoint τ ε)) t
  have hsplit : starRingEnd ℂ f₀ * starRingEnd ℂ a₀ * (f' * a₀ + f₀ * a') =
      ((‖f₀‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ a₀ * a') +
        ((‖a₀‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ f₀ * f') := by
    calc _ = (starRingEnd ℂ f₀ * f₀) * (starRingEnd ℂ a₀ * a') +
            (starRingEnd ℂ a₀ * a₀) * (starRingEnd ℂ f₀ * f') := by ring
      _ = ((‖f₀‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ a₀ * a') +
            ((‖a₀‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ f₀ * f') := by
          rw [Complex.conj_mul', Complex.conj_mul', Complex.ofReal_pow, Complex.ofReal_pow]
  rw [hsplit, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]

/-- Angular momentum of a complex exponential $E(s) = \exp(A + c s)$ equals
$\|E(s)\|^2\,\mathrm{Re}(c)$ (Eqs. `(2.7)–(2.8)`). -/
theorem angularMomentum_cexp_linear (A c : ℂ) (t ε : ℝ) :
    angularMomentum (fun s ↦ Complex.exp (A + c * s)) t ε =
      ‖Complex.exp (A + c * stripPoint t ε)‖ ^ 2 * c.re := by
  have hd : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.exp (A + c * s)) (stripPoint t ε) :=
    ((differentiableAt_const A).add ((differentiableAt_const c).mul differentiableAt_id)).cexp
  rw [angularMomentum_of_differentiableAt hd]
  have hderiv : deriv (fun s : ℂ ↦ Complex.exp (A + c * s)) (stripPoint t ε) =
      Complex.exp (A + c * stripPoint t ε) * c := by
    have h1 : HasDerivAt (fun s : ℂ ↦ A + c * s) (c * 1) (stripPoint t ε) :=
      ((hasDerivAt_id (stripPoint t ε)).const_mul c).const_add A
    simpa using (h1.cexp).deriv
  rw [hderiv]
  have hmul : starRingEnd ℂ (Complex.exp (A + c * stripPoint t ε)) *
      (Complex.exp (A + c * stripPoint t ε) * c) =
      ((‖Complex.exp (A + c * stripPoint t ε)‖ ^ 2 : ℝ) : ℂ) * c := by
    rw [← mul_assoc, Complex.conj_mul', Complex.ofReal_pow]
  rw [hmul, Complex.re_ofReal_mul]

/-- Truncated Hadamard exponential factor $E^T(s) = \exp\!\left(A + \left(B + \sum_{\rho \in S}
\frac{1}{\rho}\right) s\right)$ over a finite zero set $S$ (Eq. `(2.6)`). -/
@[expose] noncomputable def hadamardExpTrunc (A B : ℂ) (S : Finset ℂ) (s : ℂ) : ℂ :=
  Complex.exp (A + (B + ∑ ρ ∈ S, ρ⁻¹) * s)

theorem hadamardExpTrunc_def (A B : ℂ) (S : Finset ℂ) (s : ℂ) :
    hadamardExpTrunc A B S s = Complex.exp (A + (B + ∑ ρ ∈ S, ρ⁻¹) * s) := rfl

/-- Exact angular momentum of the truncated Hadamard exponential factor $E^T(s)$:
$\mathcal{L}[E^T](t, \varepsilon) = \|E^T(s)\|^2\,\mathrm{Re}\!\left(B + \sum_{\rho \in S}
\rho^{-1}\right)$, vanishing in the limit $S \to \text{all zeros}$ when
$\mathrm{Re}(B) = -\sum_\rho \mathrm{Re}(\rho^{-1})$. -/
theorem angularMomentum_hadamardExpTrunc (A B : ℂ) (S : Finset ℂ) (t ε : ℝ) :
    angularMomentum (hadamardExpTrunc A B S) t ε =
      ‖hadamardExpTrunc A B S (stripPoint t ε)‖ ^ 2 * (B + ∑ ρ ∈ S, ρ⁻¹).re :=
  angularMomentum_cexp_linear A (B + ∑ ρ ∈ S, ρ⁻¹) t ε

/-- When $\mathrm{Re}(B) = -\sum' \rho, m(\rho)\,\mathrm{Re}(\rho^{-1})$ with non-negative
summands and infinitely many positive terms, for every finite set $S$ of zeros the truncated
exponential factor $E^T$ has strictly negative angular momentum $\mathcal{L}[E^T](t, \varepsilon)
< 0$ (whereas $\mathcal{L}[E^T] \to 0$ as $S$ exhausts all zeros). -/
theorem angularMomentum_hadamardExpTrunc_neg_of_infinite_pos {ι : Type*}
    {w : ι → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hsum : Summable w)
    (hinf : {i : ι | 0 < w i}.Infinite) (A B : ℂ) (S : Finset ι) (z : ι → ℂ)
    (hB : B.re = -∑' i, w i) (hS_re : (∑ i ∈ S, (z i)⁻¹).re = ∑ i ∈ S, w i)
    (t ε : ℝ) :
    angularMomentum (fun s ↦ Complex.exp (A + (B + ∑ i ∈ S, (z i)⁻¹) * s)) t ε < 0 := by
  classical
  rw [angularMomentum_cexp_linear]
  have hnorm_pos : 0 < ‖Complex.exp (A + (B + ∑ i ∈ S, (z i)⁻¹) * stripPoint t ε)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _))
  have hdiff_neg : (B + ∑ i ∈ S, (z i)⁻¹).re < 0 := by
    rw [Complex.add_re, hB, hS_re]
    obtain ⟨i₀, hi₀_pos, hi₀_notMem⟩ := hinf.exists_notMem_finset S
    have hi₀ : 0 < w i₀ := hi₀_pos
    have hsum_le : ∑ i ∈ S, w i < ∑' i, w i := by
      have hinsert : ∑ i ∈ insert i₀ S, w i ≤ ∑' i, w i :=
        hsum.sum_le_tsum (insert i₀ S) (fun i _ ↦ hw_nonneg i)
      rw [Finset.sum_insert hi₀_notMem] at hinsert
      linarith
    linarith
  exact mul_neg_of_pos_of_neg hnorm_pos hdiff_neg

end Papers.arxiv_2501_10826
