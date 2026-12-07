module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, "Dispersive equations with
   invariant measures", arXiv:2509.23466 (v1), https://arxiv.org/abs/2509.23466. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23466.Foundations
public import Papers.arxiv_2509_23466.OrnsteinUhlenbeck
public import Papers.arxiv_2509_23466.SemigroupIntertwining
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Section 3 Appendix: The Imaginary Harmonic Oscillator

This module formalizes the connection between the Ornstein–Uhlenbeck operator
$\mathscr{L} = \Delta - \langle x, \nabla \rangle$ and the quantum harmonic oscillator
$H = \Delta - \frac{|x|^2}{4}$ from the Appendix (Section 3) of Nicola Garofalo,
*Dispersive equations with invariant measures* (`arXiv:2509.23466v1`), under standard Lean
axioms:

1. **Harmonic oscillator operator $H = \Delta - \frac{|x|^2}{4}$ and Bargmann intertwining**:
   exact algebraic conjugation
   $e^{-|x|^2/4} (\mathscr{L} \varphi)(x) = H(e^{-|x|^2/4} \varphi)(x) + \frac{m}{2} e^{-|x|^2/4}
   \varphi(x)$.
2. **Riccati gauge conjugation (Lemma 3.1)**:
   the nonlinear Riccati gauge transformation $u(x, t) = e^{-h(x, t)} f(x, t)$ for
   $i h_t + \Delta h - |\nabla h|^2 = \Phi$, proving exact operator conjugation and equivalence
   between $i(\Delta u + \Phi u) - u_t = 0$ and $i(\Delta f - 2\langle \nabla h, \nabla f\rangle)
   - f_t = 0$.
3. **Cauchy problem equivalence (Proposition 3.2)**:
   specialization to $\Phi(x, t) = -\frac{|x|^2}{4}$ and $h(x, t) = \frac{|x|^2}{4} + i\frac{m}{2}
   t$, establishing exact equivalence between the harmonic oscillator Cauchy problem
   $\partial_t u - i H u = 0$, $u(x, 0) = u_0(x)$ and the Ornstein–Uhlenbeck Cauchy problem
   $\partial_t f - i \mathscr{L} f = 0$, $f(x, 0) = e^{|x|^2/4} u_0(x)$.
4. **Harmonic oscillator unitary group $e^{itH}$, Mehler-type kernel, and Fourier intertwining
   (Corollaries 3.3 and 3.4)**:
   construction of $e^{itH}$ on $L^2(\mathbb{R}^m)$ by conjugating $e^{it\mathscr{L}}$ with the
   Bargmann unitary equivalence and multiplying by $e^{-i \frac{m}{2} t}$, the oscillatory integral
   formula Eq. (3.10) on $J^+$, the chirped Fourier representation Eq. (3.11) on
   $J^+$, and a $2$-dimensional Gaussian ground-state eigenfunction witness.

## Main declarations

- `Papers.«arxiv-2509.23466».harmonicOscillatorOp`
- `Papers.«arxiv-2509.23466».complexSpatialGradSq`
- `Papers.«arxiv-2509.23466».riccatiSchrodingerPotential`
- `Papers.«arxiv-2509.23466».riccati_gauge_operator_identity`
- `Papers.«arxiv-2509.23466».riccati_gauge_pde_iff`
- `Papers.«arxiv-2509.23466».hoRiccatiPhase`
- `Papers.«arxiv-2509.23466».ho_cauchyProblem_iff_ou_cauchyProblem`
- `Papers.«arxiv-2509.23466».hoUnitaryGroup`
- `Papers.«arxiv-2509.23466».coeFn_hoUnitaryGroup`
- `Papers.«arxiv-2509.23466».coeFn_hoUnitaryGroup_schwartz`
- `Papers.«arxiv-2509.23466».coeFn_hoUnitaryGroup_schwartz_integral_of_mem_JPos`
- `Papers.«arxiv-2509.23466».coeFn_hoUnitaryGroup_schwartz_fourier_of_mem_JPos`
- `Papers.«arxiv-2509.23466».hoUnitaryGroup_two_groundState`

## Source correspondence

- `Schrodinger_OU.tex`, Section 3 Appendix, lines 838–934
  (Section 3, Eqs. (3.1)–(3.11), Lemma 3.1, Proposition 3.2, Corollaries 3.3–3.4).
-/

public section

open Filter MeasureTheory
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Laplacian
open scoped RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2509_23466

/-! ### 1. Harmonic Oscillator Operator and Bargmann Intertwining -/

/-- The quantum harmonic oscillator differential operator
$H u(x) = \Delta u(x) - \frac{|x|^2}{4} u(x)$ on $\mathbb{R}^m$ with Garofalo's $1/4$
normalization. -/
@[expose] noncomputable def harmonicOscillatorOp {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (u : EuclideanSpace ℝ (Fin m) → F)
    (x : EuclideanSpace ℝ (Fin m)) : F :=
  Δ u x - (‖x‖ ^ 2 / 4) • u x

/-- Function-level definitional equation for `harmonicOscillatorOp`. -/
theorem harmonicOscillatorOp_def {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : EuclideanSpace ℝ (Fin m) → F) :
    harmonicOscillatorOp u = fun x ↦ Δ u x - (‖x‖ ^ 2 / 4) • u x :=
  rfl

/-- Pointwise evaluation of `harmonicOscillatorOp`. -/
@[simp, grind =]
theorem harmonicOscillatorOp_apply {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : EuclideanSpace ℝ (Fin m) → F) (x : EuclideanSpace ℝ (Fin m)) :
    harmonicOscillatorOp u x = Δ u x - (‖x‖ ^ 2 / 4) • u x :=
  rfl

/-- Bargmann conjugation intertwining the Ornstein–Uhlenbeck operator $\mathscr{L}$ with the
harmonic oscillator $H = \Delta - \frac{|x|^2}{4}$:
$e^{-|x|^2/4} (\mathscr{L}\varphi)(x) = H(e^{-|x|^2/4}\varphi)(x) +
\frac{m}{2} e^{-|x|^2/4}\varphi(x)$. -/
theorem bargmannPsi_ouOperator_eq_harmonicOscillatorOp {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : EuclideanSpace ℝ (Fin m) → F}
    (hφ : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin m)) :
    bargmannPsi (ouOperator φ) x =
      harmonicOscillatorOp (bargmannPsi φ) x + ((m : ℝ) / 2) • bargmannPsi φ x := by
  rw [bargmannPsi_ouOperator hφ x, harmonicOscillatorOp_apply, sub_smul]
  abel

/-- Inverse-Bargmann conjugation formula expressing $e^{-|x|^2/4} \mathscr{L}(e^{|x|^2/4} u)(x)$
directly in terms of $H u(x)$:
$e^{-|x|^2/4} \mathscr{L}(e^{|\cdot|^2/4} u)(x) = H u(x) + \frac{m}{2} u(x)$. -/
theorem bargmannPsi_ouOperator_bargmannPhi {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : EuclideanSpace ℝ (Fin m) → F} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin m)) :
    bargmannPsi (ouOperator (bargmannPhi u)) x =
      harmonicOscillatorOp u x + ((m : ℝ) / 2) • u x := by
  have hexp : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin m) ↦ Real.exp (‖y‖ ^ 2 / 4)) :=
    Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).div_const 4)
  have hφ : ContDiff ℝ 2 (bargmannPhi u) := hexp.smul hu
  rw [bargmannPsi_ouOperator_eq_harmonicOscillatorOp hφ x, bargmannPsi_bargmannPhi]

/-! ### 2. Riccati Gauge Transformation (Lemma 3.1) -/

/-- Complex bilinear spatial gradient dot-square
$\langle \nabla h(x, t), \nabla h(x, t) \rangle = \sum_{j=1}^m (\partial_{x_j} h(x, t))^2$
appearing in the Riccati Schr\"odinger equation. -/
@[expose] noncomputable def complexSpatialGradSq {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℂ :=
  ∑ j : Fin m, (fderiv ℝ (fun y ↦ h y t) x (EuclideanSpace.single j 1)) ^ 2

/-- Function-level definitional equation for `complexSpatialGradSq`. -/
theorem complexSpatialGradSq_def {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ → ℂ) :
    complexSpatialGradSq h = fun x t ↦
      ∑ j : Fin m, (fderiv ℝ (fun y ↦ h y t) x (EuclideanSpace.single j 1)) ^ 2 :=
  rfl

/-- Pointwise evaluation of `complexSpatialGradSq`. -/
@[simp, grind =]
theorem complexSpatialGradSq_apply {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    complexSpatialGradSq h x t =
      ∑ j : Fin m, (fderiv ℝ (fun y ↦ h y t) x (EuclideanSpace.single j 1)) ^ 2 :=
  rfl

/-- Left-hand side $i h_t + \Delta h - \langle \nabla h, \nabla h \rangle$ of Garofalo's
complex Riccati Schr\"odinger equation. -/
@[expose] noncomputable def riccatiSchrodingerPotential {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℂ :=
  Complex.I * deriv (fun s ↦ h x s) t + Δ (fun y ↦ h y t) x - complexSpatialGradSq h x t

/-- Function-level definitional equation for `riccatiSchrodingerPotential`. -/
theorem riccatiSchrodingerPotential_def {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ → ℂ) :
    riccatiSchrodingerPotential h = fun x t ↦
      Complex.I * deriv (fun s ↦ h x s) t + Δ (fun y ↦ h y t) x - complexSpatialGradSq h x t :=
  rfl

/-- Pointwise evaluation of `riccatiSchrodingerPotential`. -/
@[simp, grind =]
theorem riccatiSchrodingerPotential_apply {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    riccatiSchrodingerPotential h x t =
      Complex.I * deriv (fun s ↦ h x s) t + Δ (fun y ↦ h y t) x - complexSpatialGradSq h x t :=
  rfl

private lemma fderiv_complex_mul_apply {m : ℕ} {a b : EuclideanSpace ℝ (Fin m) → ℂ}
    {x v : EuclideanSpace ℝ (Fin m)} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    fderiv ℝ (fun y ↦ a y * b y) x v = fderiv ℝ a x v * b x + a x * fderiv ℝ b x v := by
  have h := (ha.hasFDerivAt.mul hb.hasFDerivAt).fderiv
  change fderiv ℝ (a * b) x v = _
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma laplacian_complex_mul {m : ℕ} {a b : EuclideanSpace ℝ (Fin m) → ℂ}
    {x : EuclideanSpace ℝ (Fin m)} (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    Δ (fun y ↦ a y * b y) x =
      Δ a x * b x +
        2 * ∑ j : Fin m,
          fderiv ℝ a x (EuclideanSpace.single j 1) * fderiv ℝ b x (EuclideanSpace.single j 1) +
        a x * Δ b x := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have he : ∀ j : Fin m, e j = EuclideanSpace.single j 1 := fun j ↦ by
    ext i
    simp [e, EuclideanSpace.basisFun_apply]
  have ha1 : DifferentiableAt ℝ (fderiv ℝ a) x :=
    (ha.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have hb1 : DifferentiableAt ℝ (fderiv ℝ b) x :=
    (hb.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have hab : ContDiffAt ℝ 2 (fun y ↦ a y * b y) x := ha.mul hb
  have hab1 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ a y * b y)) x :=
    (hab.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have ha_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ a y :=
    (ha.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hb_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ b y :=
    (hb.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hab1,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e ha1,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hb1]
  simp_rw [he]
  have hterm : ∀ j : Fin m,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z * b z) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ a y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) * b x +
      2 * (fderiv ℝ a x (EuclideanSpace.single j 1) * fderiv ℝ b x (EuclideanSpace.single j 1)) +
      a x * fderiv ℝ (fun y ↦ fderiv ℝ b y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
    intro j
    have hev : (fun y ↦ fderiv ℝ (fun z ↦ a z * b z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ a y (EuclideanSpace.single j 1) * b y +
          a y * fderiv ℝ b y (EuclideanSpace.single j 1) := by
      filter_upwards [ha_ev, hb_ev] with y hay hby
      exact fderiv_complex_mul_apply hay hby
    rw [Filter.EventuallyEq.fderiv_eq hev]
    have hda_j : DifferentiableAt ℝ (fun y ↦ fderiv ℝ a y (EuclideanSpace.single j 1)) x :=
      ha1.clm_apply (differentiableAt_const _)
    have hdb_j : DifferentiableAt ℝ (fun y ↦ fderiv ℝ b y (EuclideanSpace.single j 1)) x :=
      hb1.clm_apply (differentiableAt_const _)
    have ha0 : DifferentiableAt ℝ a x := ha.differentiableAt (by norm_num)
    have hb0 : DifferentiableAt ℝ b x := hb.differentiableAt (by norm_num)
    have hd1 : DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ a y (EuclideanSpace.single j 1) * b y) x :=
      hda_j.mul hb0
    have hd2 : DifferentiableAt ℝ
        (fun y ↦ a y * fderiv ℝ b y (EuclideanSpace.single j 1)) x :=
      ha0.mul hdb_j
    rw [fderiv_fun_add hd1 hd2, add_apply,
      fderiv_complex_mul_apply hda_j hb0, fderiv_complex_mul_apply ha0 hdb_j]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma fderiv_cexp_neg_apply {m : ℕ} {q : EuclideanSpace ℝ (Fin m) → ℂ}
    {x v : EuclideanSpace ℝ (Fin m)} (hq : DifferentiableAt ℝ q x) :
    fderiv ℝ (fun y ↦ Complex.exp (-q y)) x v =
      Complex.exp (-q x) * (-fderiv ℝ q x v) := by
  have h : fderiv ℝ (fun y ↦ Complex.exp (-q y)) x =
      Complex.exp (-q x) • fderiv ℝ (fun y ↦ -q y) x :=
    ((Complex.hasDerivAt_exp (-q x)).comp_hasFDerivAt x hq.neg.hasFDerivAt).fderiv
  rw [h, smul_apply, fderiv_fun_neg, neg_apply, smul_eq_mul]

private lemma laplacian_cexp_neg {m : ℕ} {q : EuclideanSpace ℝ (Fin m) → ℂ}
    {x : EuclideanSpace ℝ (Fin m)} (hq : ContDiffAt ℝ 2 q x) :
    Δ (fun y ↦ Complex.exp (-q y)) x =
      Complex.exp (-q x) *
        ((∑ j : Fin m, (fderiv ℝ q x (EuclideanSpace.single j 1)) ^ 2) - Δ q x) := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have he : ∀ j : Fin m, e j = EuclideanSpace.single j 1 := fun j ↦ by
    ext i
    simp [e, EuclideanSpace.basisFun_apply]
  have hq1 : DifferentiableAt ℝ (fderiv ℝ q) x :=
    (hq.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have hexp : ContDiffAt ℝ 2 (fun y ↦ Complex.exp (-q y)) x :=
    Complex.contDiff_exp.contDiffAt.comp x hq.neg
  have hexp1 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ Complex.exp (-q y))) x :=
    (hexp.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have hq_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ q y :=
    (hq.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hexp1,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hq1]
  simp_rw [he]
  have hterm : ∀ j : Fin m,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ Complex.exp (-q z)) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) =
      Complex.exp (-q x) *
        ((fderiv ℝ q x (EuclideanSpace.single j 1)) ^ 2 -
          fderiv ℝ (fun y ↦ fderiv ℝ q y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single j 1)) := by
    intro j
    have hev : (fun y ↦ fderiv ℝ (fun z ↦ Complex.exp (-q z)) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ Complex.exp (-q y) * (-fderiv ℝ q y (EuclideanSpace.single j 1)) := by
      filter_upwards [hq_ev] with y hy
      exact fderiv_cexp_neg_apply hy
    rw [Filter.EventuallyEq.fderiv_eq hev]
    have hexp0 : DifferentiableAt ℝ (fun y ↦ Complex.exp (-q y)) x :=
      hexp.differentiableAt (by norm_num)
    have hdq_j : DifferentiableAt ℝ (fun y ↦ -fderiv ℝ q y (EuclideanSpace.single j 1)) x :=
      (hq1.clm_apply (differentiableAt_const _)).neg
    rw [fderiv_complex_mul_apply hexp0 hdq_j,
      fderiv_cexp_neg_apply (hq.differentiableAt (by norm_num)),
      fderiv_fun_neg, neg_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Riccati gauge operator conjugation identity: if $h(x, t)$ solves the complex Riccati
Schr\"odinger equation $i h_t + \Delta h - \langle \nabla h, \nabla h \rangle = \Phi$ at
$(x, t)$, then $u(x, t) = e^{-h(x, t)} f(x, t)$ satisfies
$i(\Delta u + \Phi u) - u_t = e^{-h} (i(\Delta f - 2\langle \nabla h, \nabla f\rangle) - f_t)$. -/
theorem riccati_gauge_operator_identity {m : ℕ}
    {h f Φ : EuclideanSpace ℝ (Fin m) → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hh_space : ContDiffAt ℝ 2 (fun y ↦ h y t) x)
    (hf_space : ContDiffAt ℝ 2 (fun y ↦ f y t) x)
    (hh_time : DifferentiableAt ℝ (fun s ↦ h x s) t)
    (hf_time : DifferentiableAt ℝ (fun s ↦ f x s) t)
    (hriccati : riccatiSchrodingerPotential h x t = Φ x t) :
    let u : EuclideanSpace ℝ (Fin m) → ℝ → ℂ := fun y s ↦ Complex.exp (-h y s) * f y s
    Complex.I * (Δ (fun y ↦ u y t) x + Φ x t * u x t) - deriv (fun s ↦ u x s) t =
      Complex.exp (-h x t) *
        (Complex.I * (Δ (fun y ↦ f y t) x -
          2 * ∑ j : Fin m,
            fderiv ℝ (fun y ↦ h y t) x (EuclideanSpace.single j 1) *
              fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single j 1)) -
          deriv (fun s ↦ f x s) t) := by
  intro u
  have hexp_space : ContDiffAt ℝ 2 (fun y ↦ Complex.exp (-h y t)) x :=
    Complex.contDiff_exp.contDiffAt.comp x hh_space.neg
  have hlap_u : Δ (fun y ↦ u y t) x =
      Complex.exp (-h x t) *
        ((complexSpatialGradSq h x t - Δ (fun y ↦ h y t) x) * f x t -
          2 * ∑ j : Fin m,
            fderiv ℝ (fun y ↦ h y t) x (EuclideanSpace.single j 1) *
              fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single j 1) +
          Δ (fun y ↦ f y t) x) := by
    change Δ (fun y ↦ Complex.exp (-h y t) * f y t) x = _
    rw [laplacian_complex_mul hexp_space hf_space, laplacian_cexp_neg hh_space,
      complexSpatialGradSq_apply]
    have hgrad : ∑ j : Fin m,
        fderiv ℝ (fun y ↦ Complex.exp (-h y t)) x (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single j 1) =
        -(Complex.exp (-h x t) * ∑ j : Fin m,
          fderiv ℝ (fun y ↦ h y t) x (EuclideanSpace.single j 1) *
            fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single j 1)) := by
      have hterm : ∀ j : Fin m,
          fderiv ℝ (fun y ↦ Complex.exp (-h y t)) x (EuclideanSpace.single j 1) *
            fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single j 1) =
          -(Complex.exp (-h x t) *
            (fderiv ℝ (fun y ↦ h y t) x (EuclideanSpace.single j 1) *
              fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single j 1))) := by
        intro j
        rw [fderiv_cexp_neg_apply (hh_space.differentiableAt (by norm_num))]
        ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hgrad]
    ring
  have hexp_time : HasDerivAt (fun s ↦ Complex.exp (-h x s))
      (Complex.exp (-h x t) * (-deriv (fun s ↦ h x s) t)) t := by
    have h1 := ((Complex.hasDerivAt_exp (-h x t)).comp t hh_time.neg.hasDerivAt)
    simpa [Function.comp_def, mul_comm] using h1
  have hderiv_u : deriv (fun s ↦ u x s) t =
      Complex.exp (-h x t) *
        (-deriv (fun s ↦ h x s) t * f x t + deriv (fun s ↦ f x s) t) := by
    change deriv ((fun s ↦ Complex.exp (-h x s)) * fun s ↦ f x s) t = _
    rw [(hexp_time.mul hf_time.hasDerivAt).deriv]
    ring
  have hΦ : Φ x t =
      Complex.I * deriv (fun s ↦ h x s) t + Δ (fun y ↦ h y t) x - complexSpatialGradSq h x t :=
    hriccati.symm
  rw [hlap_u, hderiv_u, hΦ]
  dsimp [u]
  calc Complex.I *
        (Complex.exp (-h x t) *
            ((complexSpatialGradSq h x t - Δ (fun y ↦ h y t) x) * f x t -
              2 *
                ∑ j,
                  fderiv ℝ (fun y ↦ h y t) x (EuclideanSpace.single j 1) *
                    fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single j 1) +
              Δ (fun y ↦ f y t) x) +
          (Complex.I * deriv (fun s ↦ h x s) t + Δ (fun y ↦ h y t) x -
              complexSpatialGradSq h x t) *
            (Complex.exp (-h x t) * f x t)) -
      Complex.exp (-h x t) * (-deriv (fun s ↦ h x s) t * f x t + deriv (fun s ↦ f x s) t)
      = Complex.I ^ 2 * Complex.exp (-h x t) * deriv (fun s ↦ h x s) t * f x t +
          Complex.exp (-h x t) * deriv (fun s ↦ h x s) t * f x t +
          Complex.exp (-h x t) *
            (Complex.I *
                (Δ (fun y ↦ f y t) x -
                  2 *
                    ∑ j,
                      fderiv ℝ (fun y ↦ h y t) x (EuclideanSpace.single j 1) *
                        fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single j 1)) -
              deriv (fun s ↦ f x s) t) := by ring
    _ = Complex.exp (-h x t) *
          (Complex.I *
              (Δ (fun y ↦ f y t) x -
                2 *
                  ∑ j,
                    fderiv ℝ (fun y ↦ h y t) x (EuclideanSpace.single j 1) *
                      fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single j 1)) -
            deriv (fun s ↦ f x s) t) := by
        rw [Complex.I_sq]
        ring

/-- Equivalence of Riccati-gauged Schr\"odinger PDEs: if $\Phi$ and $h$ satisfy
$i h_t + \Delta h - \langle \nabla h, \nabla h \rangle = \Phi$, then $u(x, t) = e^{-h(x, t)}
f(x, t)$ solves $i(\Delta u + \Phi u) - u_t = 0$ if and only if $f$ solves
$i(\Delta f - 2\langle \nabla h, \nabla f \rangle) - f_t = 0$. -/
theorem riccati_gauge_pde_iff {m : ℕ}
    {h f Φ : EuclideanSpace ℝ (Fin m) → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hh_space : ContDiffAt ℝ 2 (fun y ↦ h y t) x)
    (hf_space : ContDiffAt ℝ 2 (fun y ↦ f y t) x)
    (hh_time : DifferentiableAt ℝ (fun s ↦ h x s) t)
    (hf_time : DifferentiableAt ℝ (fun s ↦ f x s) t)
    (hriccati : riccatiSchrodingerPotential h x t = Φ x t) :
    let u : EuclideanSpace ℝ (Fin m) → ℝ → ℂ := fun y s ↦ Complex.exp (-h y s) * f y s
    (Complex.I * (Δ (fun y ↦ u y t) x + Φ x t * u x t) - deriv (fun s ↦ u x s) t = 0) ↔
      (Complex.I * (Δ (fun y ↦ f y t) x -
        2 * ∑ j : Fin m,
          fderiv ℝ (fun y ↦ h y t) x (EuclideanSpace.single j 1) *
            fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single j 1)) -
        deriv (fun s ↦ f x s) t = 0) := by
  intro u
  rw [riccati_gauge_operator_identity hh_space hf_space hh_time hf_time hriccati, mul_eq_zero,
    or_iff_right (Complex.exp_ne_zero _)]

/-! ### 3. Equivalence of the Harmonic Oscillator and Ornstein–Uhlenbeck Cauchy Problems
(Proposition 3.2) -/

/-- Garofalo's explicit Riccati gauge phase
$h(x, t) = \frac{|x|^2}{4} + i\frac{m}{2} t$ connecting the harmonic oscillator
$H = \Delta - \frac{|x|^2}{4}$ to the Ornstein–Uhlenbeck operator
$\mathscr{L} = \Delta - \langle x, \nabla \rangle$. -/
@[expose] noncomputable def hoRiccatiPhase (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℂ :=
  ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) + Complex.I * ((m : ℂ) / 2) * (t : ℂ)

/-- Function-level definitional equation for `hoRiccatiPhase`. -/
theorem hoRiccatiPhase_def (m : ℕ) :
    hoRiccatiPhase m = fun (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) ↦
      ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) + Complex.I * ((m : ℂ) / 2) * (t : ℂ) :=
  rfl

/-- Pointwise evaluation of `hoRiccatiPhase`. -/
@[simp, grind =]
theorem hoRiccatiPhase_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    hoRiccatiPhase m x t =
      ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) + Complex.I * ((m : ℂ) / 2) * (t : ℂ) :=
  rfl

private lemma contDiff_hoRiccatiPhase_space (m : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin m) ↦ hoRiccatiPhase m y t) := by
  have h1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin m) ↦ ((‖y‖ ^ 2 / 4 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_norm_sq ℝ).div_const 4)
  exact h1.add contDiff_const

private lemma hasDerivAt_hoRiccatiPhase_time (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ hoRiccatiPhase m x s) (Complex.I * ((m : ℂ) / 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((m : ℂ) / 2) * (s : ℂ))
      (Complex.I * ((m : ℂ) / 2)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * ((m : ℂ) / 2))
  simpa [hoRiccatiPhase_apply] using h1.const_add ((‖x‖ ^ 2 / 4 : ℝ) : ℂ)

private lemma fderiv_hoRiccatiPhase_space_single (m : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (t : ℝ) (j : Fin m) :
    fderiv ℝ (fun y ↦ hoRiccatiPhase m y t) x (EuclideanSpace.single j 1) =
      (((x j : ℝ) / 2 : ℝ) : ℂ) := by
  have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ ^ 2 / 4)
      ((1 / 2 : ℝ) • innerSL ℝ x) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ x) x := by
      simpa [ContinuousLinearMap.comp_id] using (hasFDerivAt_id x).norm_sq
    convert h1.mul_const (1 / 4 : ℝ) using 1
    · ext y; simp [div_eq_mul_inv]
    · ext v
      simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
      ring
  have hof : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ((‖y‖ ^ 2 / 4 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((1 / 2 : ℝ) • innerSL ℝ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hnsq
  have htot : HasFDerivAt (fun y ↦ hoRiccatiPhase m y t)
      (Complex.ofRealCLM.comp ((1 / 2 : ℝ) • innerSL ℝ x)) x := by
    simpa [hoRiccatiPhase_apply] using hof.add_const (Complex.I * ((m : ℂ) / 2) * (t : ℂ))
  rw [htot.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul, smul_eq_mul,
    Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  ring

/-- Explicit computation of `complexSpatialGradSq` for `hoRiccatiPhase m`:
$\langle \nabla h, \nabla h \rangle = \frac{|x|^2}{4}$. -/
theorem complexSpatialGradSq_hoRiccatiPhase (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    complexSpatialGradSq (hoRiccatiPhase m) x t = ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) := by
  simp_rw [complexSpatialGradSq_apply, fderiv_hoRiccatiPhase_space_single]
  have hsq : ∀ j : Fin m, ((((x j : ℝ) / 2 : ℝ) : ℂ)) ^ 2 = ((((x j) ^ 2 / 4 : ℝ) : ℂ)) :=
    fun j ↦ by push_cast; ring
  simp_rw [hsq, ← Complex.ofReal_sum, ← Finset.sum_div,
    ← EuclideanSpace.real_norm_sq_eq]

/-- Explicit spatial Laplacian $\Delta h(x, t) = \frac{m}{2}$ for `hoRiccatiPhase m`. -/
theorem laplacian_hoRiccatiPhase_space (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    Δ (fun y ↦ hoRiccatiPhase m y t) x = ((m : ℂ) / 2) := by
  let ρ : ℝ → ℝ := fun r ↦ r / 4
  have hρ : ContDiff ℝ 2 ρ := contDiff_id.div_const 4
  have hρ1 : deriv ρ = fun _ : ℝ ↦ (1 / 4 : ℝ) := funext fun r ↦ by
    simp [ρ]
  have hρ2 : deriv (deriv ρ) (‖x‖ ^ 2) = 0 := by
    rw [hρ1]
    exact (hasDerivAt_const (‖x‖ ^ 2) (1 / 4 : ℝ)).deriv
  have hreal_lap : Δ (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ ^ 2 / (4 : ℝ)) x = (m : ℝ) / 2 := by
    change Δ (fun y : EuclideanSpace ℝ (Fin m) ↦ ρ (‖y‖ ^ 2)) x = (m : ℝ) / 2
    rw [hρ.laplacian_comp_norm_sq x, hρ2, hρ1, finrank_euclideanSpace, Fintype.card_fin]
    ring
  have hf : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ ^ 2 / (4 : ℝ)) x :=
    ((contDiff_norm_sq ℝ).div_const 4).contDiffAt.of_le le_top
  have h1 : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin m) ↦ Complex.ofRealCLM (‖y‖ ^ 2 / (4 : ℝ))) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hf
  have h2 : ContDiffAt ℝ 2
      (fun _ : EuclideanSpace ℝ (Fin m) ↦ Complex.I * ((m : ℂ) / 2) * (t : ℂ)) x :=
    contDiff_const.contDiffAt
  have hfun : (fun y : EuclideanSpace ℝ (Fin m) ↦ hoRiccatiPhase m y t) =
      (fun y : EuclideanSpace ℝ (Fin m) ↦ Complex.ofRealCLM (‖y‖ ^ 2 / (4 : ℝ))) +
        fun _ : EuclideanSpace ℝ (Fin m) ↦ Complex.I * ((m : ℂ) / 2) * (t : ℂ) := by
    ext y
    simp [hoRiccatiPhase_apply]
  rw [hfun, h1.laplacian_add h2]
  change Δ (Complex.ofRealCLM ∘ fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ ^ 2 / (4 : ℝ)) x +
      Δ (fun _ : EuclideanSpace ℝ (Fin m) ↦ Complex.I * ((m : ℂ) / 2) * (t : ℂ)) x =
    ((m : ℂ) / 2)
  rw [hf.laplacian_CLM_comp_left (l := Complex.ofRealCLM), Function.comp_apply, hreal_lap]
  simp

/-- Verification that $h(x, t) = \frac{|x|^2}{4} + i\frac{m}{2}t$ satisfies Garofalo's Riccati
Schr\"odinger equation with potential $\Phi(x, t) = -\frac{|x|^2}{4}$:
$i h_t + \Delta h - \langle \nabla h, \nabla h \rangle = -\frac{|x|^2}{4}$. -/
theorem riccatiSchrodingerPotential_hoRiccatiPhase (m : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    riccatiSchrodingerPotential (hoRiccatiPhase m) x t = -((‖x‖ ^ 2 / 4 : ℝ) : ℂ) := by
  rw [riccatiSchrodingerPotential_apply, (hasDerivAt_hoRiccatiPhase_time m x t).deriv,
    laplacian_hoRiccatiPhase_space, complexSpatialGradSq_hoRiccatiPhase]
  have hi : Complex.I * (Complex.I * ((m : ℂ) / 2)) = -((m : ℂ) / 2) := by
    calc Complex.I * (Complex.I * ((m : ℂ) / 2))
        = (Complex.I * Complex.I) * ((m : ℂ) / 2) := by ring
      _ = (-1) * ((m : ℂ) / 2) := by rw [Complex.I_mul_I]
      _ = -((m : ℂ) / 2) := by ring
  rw [hi]
  ring

private lemma two_mul_sum_fderiv_hoRiccatiPhase_eq {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    2 * ∑ j : Fin m,
        fderiv ℝ (fun y ↦ hoRiccatiPhase m y t) x (EuclideanSpace.single j 1) *
          fderiv ℝ g x (EuclideanSpace.single j 1) =
      fderiv ℝ g x x := by
  simp_rw [fderiv_hoRiccatiPhase_space_single]
  have hterm : ∀ j : Fin m,
      2 * ((((x j : ℝ) / 2 : ℝ) : ℂ) * fderiv ℝ g x (EuclideanSpace.single j 1)) =
        (x j : ℝ) • fderiv ℝ g x (EuclideanSpace.single j 1) := fun j ↦ by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [Finset.mul_sum]
  simp_rw [hterm, ← map_smul, ← map_sum]
  congr 1
  ext i
  simp [EuclideanSpace.single, Pi.single_apply]

/-- Initial condition equivalence under the Bargmann–Riccati gauge transformation:
$u(x, 0) = u_0(x)$ if and only if $f(x, 0) = u(x, 0) e^{|x|^2/4} = e^{|x|^2/4} u_0(x)$. -/
theorem ho_initial_iff_ou_initial {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ → ℂ)
    (u₀ : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    u x 0 = u₀ x ↔
      u x 0 * Complex.exp (hoRiccatiPhase m x 0) = bargmannPhi u₀ x := by
  have hphi : bargmannPhi u₀ x = u₀ x * Complex.exp (hoRiccatiPhase m x 0) := by
    rw [bargmannPhi_apply, hoRiccatiPhase_apply, Complex.real_smul, Complex.ofReal_exp]
    simp [mul_comm]
  rw [hphi]
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_right_cancel₀ (Complex.exp_ne_zero _) h⟩

/-- Pointwise PDE equivalence under the gauge transformation
$f(x, t) = u(x, t) e^{|x|^2/4 + i \frac{m}{2} t}$: $u$ satisfies $\partial_t u - i H u = 0$ at
$(x, t)$ if and only if $f$ satisfies $\partial_t f - i \mathscr{L} f = 0$ at $(x, t)$. -/
theorem ho_pde_iff_ou_pde {m : ℕ} {u : EuclideanSpace ℝ (Fin m) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hu_space : ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : DifferentiableAt ℝ (fun s ↦ u x s) t) :
    let f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ :=
      fun y s ↦ u y s * Complex.exp (hoRiccatiPhase m y s)
    (deriv (fun s ↦ u x s) t - Complex.I * harmonicOscillatorOp (fun y ↦ u y t) x = 0) ↔
      (deriv (fun s ↦ f x s) t - Complex.I * ouOperator (fun y ↦ f y t) x = 0) := by
  intro f
  have hh_space : ContDiffAt ℝ 2 (fun y ↦ hoRiccatiPhase m y t) x :=
    (contDiff_hoRiccatiPhase_space m t).contDiffAt.of_le (by simp)
  have hh_time : DifferentiableAt ℝ (fun s ↦ hoRiccatiPhase m x s) t :=
    (hasDerivAt_hoRiccatiPhase_time m x t).differentiableAt
  have hexp_space : ContDiffAt ℝ 2 (fun y ↦ Complex.exp (hoRiccatiPhase m y t)) x :=
    Complex.contDiff_exp.contDiffAt.comp x hh_space
  have hf_space : ContDiffAt ℝ 2 (fun y ↦ f y t) x := hu_space.mul hexp_space
  have hexp_time : DifferentiableAt ℝ (fun s ↦ Complex.exp (hoRiccatiPhase m x s)) t :=
    ((Complex.hasDerivAt_exp (hoRiccatiPhase m x t)).comp t hh_time.hasDerivAt).differentiableAt
  have hf_time : DifferentiableAt ℝ (fun s ↦ f x s) t := hu_time.mul hexp_time
  have hu_eq : ∀ y s, u y s = Complex.exp (-hoRiccatiPhase m y s) * f y s := fun y s ↦ by
    dsimp only [f]
    rw [mul_comm (Complex.exp (-hoRiccatiPhase m y s)), mul_assoc, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, mul_one]
  have hriccati := riccatiSchrodingerPotential_hoRiccatiPhase m x t
  have hlemma := riccati_gauge_pde_iff (f := f) (Φ := fun y _ ↦ -((‖y‖ ^ 2 / 4 : ℝ) : ℂ))
    hh_space hf_space hh_time hf_time hriccati
  dsimp only at hlemma
  have hu_fun_space : (fun y ↦ Complex.exp (-hoRiccatiPhase m y t) * f y t) = fun y ↦ u y t :=
    funext fun y ↦ (hu_eq y t).symm
  have hu_fun_time : (fun s ↦ Complex.exp (-hoRiccatiPhase m x s) * f x s) = fun s ↦ u x s :=
    funext fun s ↦ (hu_eq x s).symm
  rw [hu_fun_space, hu_fun_time, ← hu_eq x t] at hlemma
  have hlhs :
      (deriv (fun s ↦ u x s) t - Complex.I * harmonicOscillatorOp (fun y ↦ u y t) x = 0) ↔
      (Complex.I * (Δ (fun y ↦ u y t) x + (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ)) * u x t) -
        deriv (fun s ↦ u x s) t = 0) := by
    have heq : deriv (fun s ↦ u x s) t - Complex.I * harmonicOscillatorOp (fun y ↦ u y t) x =
        -(Complex.I * (Δ (fun y ↦ u y t) x + (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ)) * u x t) -
          deriv (fun s ↦ u x s) t) := by
      rw [harmonicOscillatorOp_apply, Complex.real_smul]
      ring
    rw [heq, neg_eq_zero]
  have hrhs :
      (Complex.I * (Δ (fun y ↦ f y t) x -
        2 * ∑ j : Fin m,
          fderiv ℝ (fun y ↦ hoRiccatiPhase m y t) x (EuclideanSpace.single j 1) *
            fderiv ℝ (fun y ↦ f y t) x (EuclideanSpace.single j 1)) -
        deriv (fun s ↦ f x s) t = 0) ↔
      (deriv (fun s ↦ f x s) t - Complex.I * ouOperator (fun y ↦ f y t) x = 0) := by
    rw [two_mul_sum_fderiv_hoRiccatiPhase_eq]
    have heq : Complex.I * (Δ (fun y ↦ f y t) x - fderiv ℝ (fun y ↦ f y t) x x) -
        deriv (fun s ↦ f x s) t =
        -(deriv (fun s ↦ f x s) t - Complex.I * ouOperator (fun y ↦ f y t) x) := by
      rw [ouOperator_apply]
      ring
    rw [heq, neg_eq_zero]
  exact hlhs.trans (hlemma.trans hrhs)

/-- Equivalence between the harmonic oscillator and Ornstein–Uhlenbeck Schr\"odinger Cauchy
problems: a function $u : \mathbb{R}^m \times \mathbb{R} \to \mathbb{C}$ (with spatial $C^2$ and
temporal differentiability on $\mathbb{R}^m \times (0, \infty)$) solves $\partial_t u - i H u = 0$,
$u(x, 0) = u_0(x)$ if and only if $f(x, t) = u(x, t) e^{|x|^2/4 + i \frac{m}{2} t}$ solves
$\partial_t f - i \mathscr{L} f = 0$, $f(x, 0) = e^{|x|^2/4} u_0(x)$. -/
theorem ho_cauchyProblem_iff_ou_cauchyProblem {m : ℕ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ → ℂ} {u₀ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hu_space : ∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ), 0 < t →
      ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ), 0 < t →
      DifferentiableAt ℝ (fun s ↦ u x s) t) :
    let f : EuclideanSpace ℝ (Fin m) → ℝ → ℂ :=
      fun x t ↦ u x t * Complex.exp (hoRiccatiPhase m x t)
    ((∀ x t, 0 < t →
        deriv (fun s ↦ u x s) t - Complex.I * harmonicOscillatorOp (fun y ↦ u y t) x = 0) ∧
      ∀ x, u x 0 = u₀ x) ↔
    ((∀ x t, 0 < t →
        deriv (fun s ↦ f x s) t - Complex.I * ouOperator (fun y ↦ f y t) x = 0) ∧
      ∀ x, f x 0 = bargmannPhi u₀ x) := by
  intro f
  refine ⟨?_, ?_⟩
  · rintro ⟨hpde, hinit⟩
    refine ⟨fun x t ht ↦ ?_, fun x ↦ ?_⟩
    · exact (ho_pde_iff_ou_pde (hu_space x t ht) (hu_time x t ht)).mp (hpde x t ht)
    · exact (ho_initial_iff_ou_initial u u₀ x).mp (hinit x)
  · rintro ⟨hpde, hinit⟩
    refine ⟨fun x t ht ↦ ?_, fun x ↦ ?_⟩
    · exact (ho_pde_iff_ou_pde (hu_space x t ht) (hu_time x t ht)).mpr (hpde x t ht)
    · exact (ho_initial_iff_ou_initial u u₀ x).mpr (hinit x)

/-! ### 4. Harmonic Oscillator Unitary Group $e^{itH}$ and 2D Ground-State Witness -/

private lemma norm_exp_neg_I_mul_half_dim (m : ℕ) (t : ℝ) :
    ‖Complex.exp (-Complex.I * ((m : ℂ) / 2) * (t : ℂ))‖ = 1 := by
  have harg : -Complex.I * ((m : ℂ) / 2) * (t : ℂ) =
      ((-((m : ℝ) / 2 * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private noncomputable def unitComplexSmulL2 (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) where
  toFun u := z • u
  invFun u := z⁻¹ • u
  map_add' u v := smul_add z u v
  map_smul' c u := smul_comm z c u
  left_inv u := by
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; norm_num at hz
    dsimp only
    rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
  right_inv u := by
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; norm_num at hz
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
  norm_map' u := by
    change ‖z • u‖ = ‖u‖
    rw [norm_smul, hz, one_mul]

/-- The strongly continuous unitary group $e^{itH}$ generated by $i H = i(\Delta - \frac{|x|^2}{4})$
on $L^2(\mathbb{R}^m)$, constructed by conjugating $e^{it\mathscr{L}}$ with the Bargmann unitary
equivalence and multiplying by the zero-point phase $e^{-i \frac{m}{2} t}$. -/
noncomputable def hoUnitaryGroup (m : ℕ) (t : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  (bargmannL2Equiv ℂ m).symm.trans
    ((ouUnitaryGroup m t).trans
      ((bargmannL2Equiv ℂ m).trans
        (unitComplexSmulL2 m (Complex.exp (-Complex.I * ((m : ℂ) / 2) * (t : ℂ)))
          (norm_exp_neg_I_mul_half_dim m t))))

/-- Norm preservation $\|e^{itH} u\|_{L^2(\mathbb{R}^m)} = \|u\|_{L^2(\mathbb{R}^m)}$. -/
theorem norm_hoUnitaryGroup (m : ℕ) (t : ℝ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ‖hoUnitaryGroup m t u‖ = ‖u‖ :=
  (hoUnitaryGroup m t).norm_map u

/-- Identity at $t = 0$: $e^{i \cdot 0 \cdot H} = I$. -/
@[simp]
theorem hoUnitaryGroup_zero (m : ℕ) :
    hoUnitaryGroup m 0 =
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) := by
  apply LinearIsometryEquiv.ext
  intro u
  simp [hoUnitaryGroup, unitComplexSmulL2]

/-- One-parameter group composition law:
$e^{i(t + s)H} u = e^{itH} (e^{isH} u)$. -/
theorem hoUnitaryGroup_add (m : ℕ) (t s : ℝ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    hoUnitaryGroup m (t + s) u = hoUnitaryGroup m t (hoUnitaryGroup m s u) := by
  simp only [hoUnitaryGroup, LinearIsometryEquiv.trans_apply, ouUnitaryGroup_add]
  change Complex.exp (-Complex.I * ((m : ℂ) / 2) * ((t + s : ℝ) : ℂ)) •
      bargmannL2Equiv ℂ m _ =
    Complex.exp (-Complex.I * ((m : ℂ) / 2) * (t : ℂ)) •
      bargmannL2Equiv ℂ m
        (ouUnitaryGroup m t
          ((bargmannL2Equiv ℂ m).symm
            (Complex.exp (-Complex.I * ((m : ℂ) / 2) * (s : ℂ)) •
              bargmannL2Equiv ℂ m _)))
  rw [map_smul, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Inverse law $(e^{itH})^{-1} = e^{-itH}$. -/
@[simp]
theorem hoUnitaryGroup_symm (m : ℕ) (t : ℝ) :
    (hoUnitaryGroup m t).symm = hoUnitaryGroup m (-t) := by
  apply LinearIsometryEquiv.ext
  intro u
  apply (hoUnitaryGroup m t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← hoUnitaryGroup_add, add_neg_cancel,
    hoUnitaryGroup_zero, LinearIsometryEquiv.coe_refl, id_eq]

/-- Strong continuity of the harmonic oscillator unitary group: for every
$u \in L^2(\mathbb{R}^m)$, the orbit $t \mapsto e^{itH} u$ is continuous on $\mathbb{R}$. -/
theorem continuous_hoUnitaryGroup_apply (m : ℕ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    Continuous fun t : ℝ ↦ hoUnitaryGroup m t u := by
  have hphase : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * ((m : ℂ) / 2) * (t : ℂ)) := by
    fun_prop
  have horbit : Continuous fun t : ℝ ↦
      bargmannL2Equiv ℂ m (ouUnitaryGroup m t ((bargmannL2Equiv ℂ m).symm u)) :=
    (bargmannL2Equiv ℂ m).continuous.comp
      (continuous_ouUnitaryGroup_apply m ((bargmannL2Equiv ℂ m).symm u))
  exact hphase.smul horbit

/-- Pointwise representative formula for the harmonic oscillator unitary group:
for every $u \in L^2(\mathbb{R}^m)$ and $t \in \mathbb{R}$, almost everywhere with respect to
Lebesgue measure,
$(e^{itH} u)(x) = (2\pi)^{-m/4} e^{-|x|^2/4 - i \frac{m}{2} t}
(e^{it\mathscr{L}} (\mathcal{B}^{-1} u))(x)$. -/
theorem coeFn_hoUnitaryGroup (m : ℕ) (t : ℝ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ⇑(hoUnitaryGroup m t u) =ᵐ[volume]
      fun x ↦
        (((2 * Real.pi) ^ (-(m : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((m : ℂ) / 2) * (t : ℂ)) *
          (ouUnitaryGroup m t ((bargmannL2Equiv ℂ m).symm u) :
            EuclideanSpace ℝ (Fin m) → ℂ) x := by
  let g := ouUnitaryGroup m t ((bargmannL2Equiv ℂ m).symm u)
  have h1 := Lp.coeFn_smul (Complex.exp (-Complex.I * ((m : ℂ) / 2) * (t : ℂ)))
    (bargmannL2Equiv ℂ m g)
  have h2 := coeFn_bargmannL2Equiv ℂ (E := ℂ) m g
  filter_upwards [h1, h2] with x hx1 hx2
  have hval : (hoUnitaryGroup m t u : EuclideanSpace ℝ (Fin m) → ℂ) x =
      ((Complex.exp (-Complex.I * ((m : ℂ) / 2) * (t : ℂ)) • bargmannL2Equiv ℂ m g :
        Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin m) → ℂ) x := rfl
  rw [hval, hx1, Pi.smul_apply, hx2, smul_eq_mul, bargmannPsi_apply, Complex.real_smul,
    Complex.real_smul, Complex.ofReal_exp]
  have hsub : -((‖x‖ ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((m : ℂ) / 2) * (t : ℂ) =
      (-Complex.I * ((m : ℂ) / 2) * (t : ℂ)) + ((-‖x‖ ^ 2 / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsub, Complex.exp_add]
  ring

/-- Pointwise representative formula Eq. (3.9) on Schwartz initial data
$u_0 \in \mathscr{S}(\mathbb{R}^m)$: letting $\varphi_0(x) = e^{|x|^2/4} u_0(x) \in
\mathscr{K}(\mathbb{R}^m)$, almost everywhere with respect to Lebesgue measure,
$(e^{itH} u_0)(x) = e^{-|x|^2/4 - i \frac{m}{2} t} (e^{it\mathscr{L}} \varphi_0)(x)$. -/
theorem coeFn_hoUnitaryGroup_schwartz {m : ℕ}
    (u₀ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) (t : ℝ) :
    ⇑(hoUnitaryGroup m t (u₀.toLp 2 volume)) =ᵐ[volume]
      fun x ↦
        Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((m : ℂ) / 2) * (t : ℂ)) *
          (ouUnitaryGroup m t
            ((isInClassK_bargmannPhi u₀).memLp_two_ouGaussianMeasure.toLp
              (bargmannPhi (u₀ : EuclideanSpace ℝ (Fin m) → ℂ))) :
            EuclideanSpace ℝ (Fin m) → ℂ) x := by
  let φ₀_lp := (isInClassK_bargmannPhi u₀).memLp_two_ouGaussianMeasure.toLp
    (bargmannPhi (u₀ : EuclideanSpace ℝ (Fin m) → ℂ))
  have hsymm : (bargmannL2Equiv ℂ m).symm (u₀.toLp 2 volume) =
      (((2 * Real.pi) ^ ((m : ℝ) / 4) : ℝ) : ℂ) • φ₀_lp := by
    apply Lp.ext
    have ha := coeFn_bargmannL2Equiv_symm ℂ (E := ℂ) m (u₀.toLp 2 volume)
    have hb := Lp.coeFn_smul (((2 * Real.pi) ^ ((m : ℝ) / 4) : ℝ) : ℂ) φ₀_lp
    have hc := (isInClassK_bargmannPhi u₀).memLp_two_ouGaussianMeasure.coeFn_toLp
    have hd : ((u₀.toLp 2 volume : EuclideanSpace ℝ (Fin m) → ℂ)) =ᵐ[ouGaussianMeasure m] u₀ := by
      rw [ouGaussianMeasure_eq_withDensity]
      exact (u₀.coeFn_toLp 2 volume).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ha, hb, hc, hd] with x hxa hxb hxc hxd
    rw [hxa, hxb, Pi.smul_apply, hxc, smul_eq_mul, Complex.real_smul, bargmannPhi_apply,
      bargmannPhi_apply, hxd]
  have hou_eq :
      ouUnitaryGroup m t ((bargmannL2Equiv ℂ m).symm (u₀.toLp 2 volume)) =
        (((2 * Real.pi) ^ ((m : ℝ) / 4) : ℝ) : ℂ) • ouUnitaryGroup m t φ₀_lp := by
    rw [hsymm, map_smul]
  have h_ac : (volume : Measure (EuclideanSpace ℝ (Fin m))) ≪ ouGaussianMeasure m := by
    rw [ouGaussianMeasure_eq_withDensity]
    exact MeasureTheory.absolutelyContinuous_withDensity_ofReal
      (measurable_ouGaussianDensity m).aemeasurable
      (Filter.Eventually.of_forall (ouGaussianDensity_pos m))
  have hae_scale :
      (ouUnitaryGroup m t ((bargmannL2Equiv ℂ m).symm (u₀.toLp 2 volume)) :
        EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume]
      fun x ↦ (((2 * Real.pi) ^ ((m : ℝ) / 4) : ℝ) : ℂ) *
        (ouUnitaryGroup m t φ₀_lp : EuclideanSpace ℝ (Fin m) → ℂ) x := by
    rw [hou_eq]
    refine (Lp.coeFn_smul (((2 * Real.pi) ^ ((m : ℝ) / 4) : ℝ) : ℂ)
      (ouUnitaryGroup m t φ₀_lp)).filter_mono h_ac.ae_le |>.mono fun x hx ↦ ?_
    rw [hx, Pi.smul_apply, smul_eq_mul]
  have hcancel :
      (((2 * Real.pi) ^ (-(m : ℝ) / 4) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ ((m : ℝ) / 4) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
    have h0 : -(m : ℝ) / 4 + (m : ℝ) / 4 = 0 := by ring
    rw [h0, Real.rpow_zero, Complex.ofReal_one]
  filter_upwards [coeFn_hoUnitaryGroup m t (u₀.toLp 2 volume), hae_scale] with x hx1 hx2
  rw [hx1, hx2]
  calc (((2 * Real.pi) ^ (-(m : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((m : ℂ) / 2) * (t : ℂ)) *
        ((((2 * Real.pi) ^ ((m : ℝ) / 4) : ℝ) : ℂ) *
          (ouUnitaryGroup m t φ₀_lp : EuclideanSpace ℝ (Fin m) → ℂ) x)
      = ((((2 * Real.pi) ^ (-(m : ℝ) / 4) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ ((m : ℝ) / 4) : ℝ) : ℂ)) *
          (Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((m : ℂ) / 2) * (t : ℂ)) *
            (ouUnitaryGroup m t φ₀_lp : EuclideanSpace ℝ (Fin m) → ℂ) x) := by ring
    _ = Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((m : ℂ) / 2) * (t : ℂ)) *
          (ouUnitaryGroup m t φ₀_lp : EuclideanSpace ℝ (Fin m) → ℂ) x := by
        rw [hcancel, one_mul]

/-- Mehler-type oscillatory integral representation of the harmonic oscillator unitary group
$e^{itH}$ on Schwartz initial data $u_0 \in \mathscr{S}(\mathbb{R}^m)$ for $t \in J^+ = (0, \pi)$:
almost everywhere with respect to Lebesgue measure,
$(e^{itH} u_0)(x) = \frac{(4\pi)^{-m/2} e^{-|x|^2/4}}{e^{i\pi m/4} (\sin t)^{m/2}}
\int_{\mathbb{R}^m} e^{i \frac{|e^{it/2} y - e^{-it/2} x|^2}{4 \sin t}} e^{|y|^2/4} u_0(y)\,dy$. -/
theorem coeFn_hoUnitaryGroup_schwartz_integral_of_mem_JPos {m : ℕ}
    (u₀ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) {t : ℝ} (ht : t ∈ timeIntervalJPos) :
    ⇑(hoUnitaryGroup m t (u₀.toLp 2 volume)) =ᵐ[volume]
      fun x ↦
        ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ)) /
            (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
              ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
          ∫ y : EuclideanSpace ℝ (Fin m),
            Complex.exp (Complex.I * ouPhaseQuad t x y / (4 * (Real.sin t : ℂ))) *
              (Complex.exp ((‖y‖ ^ 2 / 4 : ℝ) : ℂ) * u₀ y) := by
  filter_upwards [coeFn_hoUnitaryGroup_schwartz u₀ t,
    coeFn_ouUnitaryGroup_eq_ouSchrodingerKernel_volume
      (isInClassK_bargmannPhi u₀) (Or.inl ht)] with x hx1 hx2
  rw [hx1, hx2, ouSchrodingerKernel_of_mem_JPos _ x ht]
  have hint_eq :
      (∫ y : EuclideanSpace ℝ (Fin m),
        Complex.exp (Complex.I * ouPhaseQuad t x y / (4 * (Real.sin t : ℂ))) *
          bargmannPhi (u₀ : EuclideanSpace ℝ (Fin m) → ℂ) y) =
      ∫ y : EuclideanSpace ℝ (Fin m),
        Complex.exp (Complex.I * ouPhaseQuad t x y / (4 * (Real.sin t : ℂ))) *
          (Complex.exp ((‖y‖ ^ 2 / 4 : ℝ) : ℂ) * u₀ y) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      rw [bargmannPhi_apply, Complex.real_smul, Complex.ofReal_exp])
  have hexp_cancel :
      Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((m : ℂ) / 2) * (t : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) =
      Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hint_eq]
  set I_val := ∫ y : EuclideanSpace ℝ (Fin m),
    Complex.exp (Complex.I * ouPhaseQuad t x y / (4 * (Real.sin t : ℂ))) *
      (Complex.exp ((‖y‖ ^ 2 / 4 : ℝ) : ℂ) * u₀ y)
  calc Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((m : ℂ) / 2) * (t : ℂ)) *
          (((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
              (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
                ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) * I_val)
      = ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((m : ℂ) / 2) * (t : ℂ)) *
              Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2)) /
            (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
              ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) * I_val := by ring
    _ = _ := by rw [hexp_cancel]

/-- Chirped Fourier representation of the harmonic oscillator unitary group $e^{itH}$ on Schwartz
initial data $u_0 \in \mathscr{S}(\mathbb{R}^m)$ for $t \in J^+ = (0, \pi)$: almost everywhere with
respect to Lebesgue measure,
$(e^{itH} u_0)(x) = \frac{(4\pi)^{-m/2}}{e^{i\pi m/4} (\sin t)^{m/2}}
e^{i \frac{\cot t |x|^2}{4}}
\mathscr{F}\left(e^{i \frac{\cot t |\cdot|^2}{4}} u_0\right)\left(\frac{x}{4\pi \sin t}\right)$. -/
theorem coeFn_hoUnitaryGroup_schwartz_fourier_of_mem_JPos {m : ℕ}
    (u₀ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) {t : ℝ} (ht : t ∈ timeIntervalJPos) :
    ⇑(hoUnitaryGroup m t (u₀.toLp 2 volume)) =ᵐ[volume]
      fun x ↦
        ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) /
            (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
              ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
          𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
            Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) * u₀ z)
            ((1 / (4 * Real.pi * Real.sin t)) • x) := by
  filter_upwards [coeFn_hoUnitaryGroup_schwartz u₀ t,
    bargmannPsi_ouUnitaryGroup_of_mem_JPos (isInClassK_bargmannPhi u₀) ht] with x hx1 hx2
  let g := ouUnitaryGroup m t
    ((isInClassK_bargmannPhi u₀).memLp_two_ouGaussianMeasure.toLp
      (bargmannPhi (u₀ : EuclideanSpace ℝ (Fin m) → ℂ)))
  have hlhs :
      Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((m : ℂ) / 2) * (t : ℂ)) *
        (g : EuclideanSpace ℝ (Fin m) → ℂ) x =
      Complex.exp (-Complex.I * ((m : ℂ) / 2) * (t : ℂ)) * bargmannPsi g x := by
    have hsplit : -((‖x‖ ^ 2 / 4 : ℝ) : ℂ) - Complex.I * ((m : ℂ) / 2) * (t : ℂ) =
        (-Complex.I * ((m : ℂ) / 2) * (t : ℂ)) + ((-‖x‖ ^ 2 / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, bargmannPsi_apply, Complex.real_smul,
      mul_assoc]
  have hexp_one :
      Complex.exp (-Complex.I * ((m : ℂ) / 2) * (t : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add,
      show -Complex.I * ((m : ℂ) / 2) * (t : ℂ) + Complex.I * (m : ℂ) * (t : ℂ) / 2 = 0 by ring,
      Complex.exp_zero]
  rw [hx1, hlhs, hx2, bargmannPsi_bargmannPhi]
  set F_val := 𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
    Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) * u₀ z)
      ((1 / (4 * Real.pi * Real.sin t)) • x)
  calc Complex.exp (-Complex.I * ((m : ℂ) / 2) * (t : ℂ)) *
          (((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2) /
              (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
                ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) * F_val)
      = ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ((m : ℂ) / 2) * (t : ℂ)) *
              Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2)) /
            (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
              ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) * F_val := by ring
    _ = _ := by rw [hexp_one, mul_one]

/-- Non-degenerate $2$-dimensional ground-state witness for $e^{itH}$: on $\mathbb{R}^2$, the
Schwartz Gaussian $u_0(x) = e^{-|x|^2/4}$ corresponds under the inverse Bargmann transform to the
zeroth Hermite mode $\Phi_{(0,0)} \equiv 1$, and therefore evolves purely by the zero-point
phase $e^{itH} u_0 = e^{-it} u_0$. -/
theorem hoUnitaryGroup_two_groundState (t : ℝ) :
    let hb : (0 : ℝ) < ((1 / 4 : ℂ)).re := by norm_num
    let u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
      (SchwartzMap.gaussian hb).toLp 2 volume
    hoUnitaryGroup 2 t u₀ = Complex.exp (-Complex.I * (t : ℂ)) • u₀ := by
  intro hb u₀
  let g : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ := SchwartzMap.gaussian hb
  have hphi_g : bargmannPhi (g : EuclideanSpace ℝ (Fin 2) → ℂ) = ouHermitePoly (0 : Fin 2 → ℕ) := by
    ext x
    rw [bargmannPhi_apply, SchwartzMap.gaussian_apply, Complex.real_smul, Complex.ofReal_exp,
      ← Complex.exp_add, ouHermitePoly_apply]
    have h0 : ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) + -(1 / 4 : ℂ) * (‖x‖ : ℂ) ^ 2 = 0 := by
      push_cast
      ring
    rw [h0, Complex.exp_zero]
    simp
  have hsymm : (bargmannL2Equiv ℂ 2).symm u₀ =
      (((2 * Real.pi) ^ (((2 : ℕ) : ℝ) / 4) : ℝ) : ℂ) • ouHermiteBasis 2 0 := by
    apply Lp.ext
    have ha := coeFn_bargmannL2Equiv_symm ℂ (E := ℂ) 2 u₀
    have hb_smul := Lp.coeFn_smul (((2 * Real.pi) ^ (((2 : ℕ) : ℝ) / 4) : ℝ) : ℂ)
      (ouHermiteBasis 2 0)
    have hc := coeFn_ouHermiteBasis 2 (0 : Fin 2 → ℕ)
    have hd : (u₀ : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[ouGaussianMeasure 2] g := by
      dsimp only [u₀]
      rw [ouGaussianMeasure_eq_withDensity]
      exact (g.coeFn_toLp 2 volume).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ha, hb_smul, hc, hd] with x hxa hxb hxc hxd
    rw [hxa, hxb, Pi.smul_apply, hxc, smul_eq_mul, ← hphi_g, Complex.real_smul,
      bargmannPhi_apply, bargmannPhi_apply, hxd]
  have hfwd : bargmannL2Equiv ℂ 2
      ((((2 * Real.pi) ^ (((2 : ℕ) : ℝ) / 4) : ℝ) : ℂ) • ouHermiteBasis 2 0) = u₀ := by
    rw [← hsymm, LinearIsometryEquiv.apply_symm_apply]
  have hou : ouUnitaryGroup 2 t ((bargmannL2Equiv ℂ 2).symm u₀) =
      (((2 * Real.pi) ^ (((2 : ℕ) : ℝ) / 4) : ℝ) : ℂ) • ouHermiteBasis 2 0 := by
    rw [hsymm, map_smul, ouUnitaryGroup_ouHermiteBasis]
    simp
  simp only [hoUnitaryGroup, LinearIsometryEquiv.trans_apply, hou, hfwd, unitComplexSmulL2]
  change Complex.exp (-Complex.I * ((2 : ℂ) / 2) * (t : ℂ)) • u₀ =
    Complex.exp (-Complex.I * (t : ℂ)) • u₀
  congr 2
  ring

end Papers.arxiv_2509_23466
