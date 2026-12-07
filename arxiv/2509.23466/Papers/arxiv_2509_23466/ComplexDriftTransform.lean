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

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2509_23466.Foundations

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Complex Non-Commutative Group Invariance and Drift-Removing Time Change

This module formalizes the complex Lie group invariance and the drift-removing change of
variables from Sections 1 and 2 of Nicola Garofalo, *Dispersive equations with invariant measures*
(`arXiv:2509.23466v1`), under standard Lean axioms:

1. **Complex non-commutative group invariance (Eq. (1.9), lines 380–386)**:
   left-translation $\tau_{(x, s)}(y, t) = (y + e^{-itB} x, t + s)$ on
   $\mathbb{C}^m \times \mathbb{R}$, its non-commutative group composition law, and commutation
   $(\partial_t - i\mathscr{L})(\tau_{(x, s)} f) = \tau_{(x, s)}[(\partial_t - i\mathscr{L}) f]$.
2. **Complex time function $U(t)$ and drift-free PDE equivalence (Eqs. (2.1)–(2.7),
   lines 594–652)**:
   $U(t) = \int_0^t e^{-2is} \, ds = \frac{1 - e^{-2it}}{2i} = e^{-it} \sin t$, the complex
   covariance $i Q(t) = (\sin^2 t + i \frac{\sin(2t)}{2}) I_m$, and the chain-rule equivalence
   between $\partial_t f - i \mathscr{L} f = 0$ and $\partial_t v - i U'(t) \Delta v = 0$ under
   $v(x, t) = f(e^{it} x, t)$.

## Main declarations

- `Papers.«arxiv-2509.23466».complexKolmogorovOp`,
  `Papers.«arxiv-2509.23466».complexSchrodingerOp`,
  `Papers.«arxiv-2509.23466».complexSchrodingerTranslation`,
  `Papers.«arxiv-2509.23466».complexSchrodingerTranslation_comp`,
  `Papers.«arxiv-2509.23466».complexSchrodingerOp_comp_complexSchrodingerTranslation`
- `Papers.«arxiv-2509.23466».ouComplexTime`,
  `Papers.«arxiv-2509.23466».ouComplexTime_eq_sub_div`,
  `Papers.«arxiv-2509.23466».ouComplexTime_eq_integral`,
  `Papers.«arxiv-2509.23466».I_mul_ouComplexTime_eq`,
  `Papers.«arxiv-2509.23466».ouDriftTransform`,
  `Papers.«arxiv-2509.23466».ouDriftFreeSchrodingerOp`,
  `Papers.«arxiv-2509.23466».ouDriftFreeSchrodingerOp_ouDriftTransform`,
  `Papers.«arxiv-2509.23466».ouDriftFreeSchrodingerOp_ouDriftTransform_eq_zero_iff`

## Source correspondence

- `Schrodinger_OU.tex`, Sections 1 and 2, lines 380–386 and
  594–652 (Eq. (1.9), Eqs. (2.1)–(2.3), Eq. (2.7)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ContDiff ENNReal InnerProductSpace Laplacian Matrix.Norms.Operator
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2509_23466

/-! ### 1. Complex Non-Commutative Group Invariance -/

/-- Complex-spatial Kolmogorov–Hörmander operator
$\mathscr{L} f(y) = \mathrm{tr}(Q \nabla^2 f(y)) + \langle B y, \nabla f(y) \rangle$ on
$\mathbb{C}^m$. -/
@[expose] def complexKolmogorovOp {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℂ (Fin m) → ℂ) (y : EuclideanSpace ℂ (Fin m)) : ℂ :=
  ∑ i : Fin m, ∑ j : Fin m, (Q i j : ℂ) *
    fderiv ℂ (fderiv ℂ f) y (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
    fderiv ℂ f y (Matrix.toEuclideanLin (B.map Complex.ofReal) y)

/-- Definitional equation for `complexKolmogorovOp`. -/
theorem complexKolmogorovOp_def {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℂ (Fin m) → ℂ) :
    complexKolmogorovOp Q B f = fun y ↦
      ∑ i : Fin m, ∑ j : Fin m, (Q i j : ℂ) *
        fderiv ℂ (fderiv ℂ f) y (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
        fderiv ℂ f y (Matrix.toEuclideanLin (B.map Complex.ofReal) y) :=
  rfl

/-- Pointwise evaluation of `complexKolmogorovOp`. -/
@[simp, grind =]
theorem complexKolmogorovOp_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℂ (Fin m) → ℂ) (y : EuclideanSpace ℂ (Fin m)) :
    complexKolmogorovOp Q B f y =
      ∑ i : Fin m, ∑ j : Fin m, (Q i j : ℂ) *
        fderiv ℂ (fderiv ℂ f) y (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
        fderiv ℂ f y (Matrix.toEuclideanLin (B.map Complex.ofReal) y) :=
  rfl

/-- Complex Schrödinger evolution operator $(\partial_t - i \mathscr{L}) f(y, t)$ on
$\mathbb{C}^m \times \mathbb{R}$. -/
@[expose] def complexSchrodingerOp {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℂ (Fin m) × ℝ → ℂ) (yt : EuclideanSpace ℂ (Fin m) × ℝ) : ℂ :=
  deriv (fun t ↦ f (yt.1, t)) yt.2 -
    Complex.I * complexKolmogorovOp Q B (fun y ↦ f (y, yt.2)) yt.1

/-- Definitional equation for `complexSchrodingerOp`. -/
theorem complexSchrodingerOp_def {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℂ (Fin m) × ℝ → ℂ) :
    complexSchrodingerOp Q B f = fun yt ↦
      deriv (fun t ↦ f (yt.1, t)) yt.2 -
        Complex.I * complexKolmogorovOp Q B (fun y ↦ f (y, yt.2)) yt.1 :=
  rfl

/-- Pointwise evaluation of `complexSchrodingerOp`. -/
@[simp, grind =]
theorem complexSchrodingerOp_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℂ (Fin m) × ℝ → ℂ) (yt : EuclideanSpace ℂ (Fin m) × ℝ) :
    complexSchrodingerOp Q B f yt =
      deriv (fun t ↦ f (yt.1, t)) yt.2 -
        Complex.I * complexKolmogorovOp Q B (fun y ↦ f (y, yt.2)) yt.1 :=
  rfl

/-- Complex non-commutative left-translation
$\tau_{(x_0, s_0)}(y, t) = (x_0, s_0) \circ (y, t) = (y + e^{-itB} x_0, t + s_0)$ on
$\mathbb{C}^m \times \mathbb{R}$. -/
@[expose] def complexSchrodingerTranslation {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℂ (Fin m)) (s₀ : ℝ)
    (yt : EuclideanSpace ℂ (Fin m) × ℝ) : EuclideanSpace ℂ (Fin m) × ℝ :=
  (yt.1 +
    Matrix.toEuclideanLin (NormedSpace.exp ((-Complex.I * (yt.2 : ℂ)) • B.map Complex.ofReal)) x₀,
    yt.2 + s₀)

/-- Definitional equation for `complexSchrodingerTranslation`. -/
theorem complexSchrodingerTranslation_def {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℂ (Fin m)) (s₀ : ℝ) :
    complexSchrodingerTranslation B x₀ s₀ = fun yt ↦
      (yt.1 +
        Matrix.toEuclideanLin
          (NormedSpace.exp ((-Complex.I * (yt.2 : ℂ)) • B.map Complex.ofReal)) x₀,
        yt.2 + s₀) :=
  rfl

/-- Pointwise evaluation of `complexSchrodingerTranslation`. -/
@[simp, grind =]
theorem complexSchrodingerTranslation_apply {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℂ (Fin m)) (s₀ : ℝ) (yt : EuclideanSpace ℂ (Fin m) × ℝ) :
    complexSchrodingerTranslation B x₀ s₀ yt =
      (yt.1 +
        Matrix.toEuclideanLin
          (NormedSpace.exp ((-Complex.I * (yt.2 : ℂ)) • B.map Complex.ofReal)) x₀,
        yt.2 + s₀) :=
  rfl

/-- Non-commutative group composition law
$\tau_{(x_1, s_1)} \circ \tau_{(x_2, s_2)} = \tau_{(x_2 + e^{-is_2 B} x_1, s_1 + s_2)}$. -/
theorem complexSchrodingerTranslation_comp {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (x₁ x₂ : EuclideanSpace ℂ (Fin m)) (s₁ s₂ : ℝ) :
    complexSchrodingerTranslation B x₁ s₁ ∘ complexSchrodingerTranslation B x₂ s₂ =
      complexSchrodingerTranslation B
        (x₂ +
          Matrix.toEuclideanLin
            (NormedSpace.exp ((-Complex.I * (s₂ : ℂ)) • B.map Complex.ofReal)) x₁)
        (s₁ + s₂) := by
  ext ⟨y, t⟩
  · simp only [Function.comp_apply, complexSchrodingerTranslation_apply, map_add]
    set Bℂ : Matrix (Fin m) (Fin m) ℂ := B.map Complex.ofReal
    have hexp : NormedSpace.exp ((-Complex.I * ((t + s₂ : ℝ) : ℂ)) • Bℂ) =
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • Bℂ) *
          NormedSpace.exp ((-Complex.I * (s₂ : ℂ)) • Bℂ) := by
      rw [show (-Complex.I * ((t + s₂ : ℝ) : ℂ)) • Bℂ =
          (-Complex.I * (t : ℂ)) • Bℂ + (-Complex.I * (s₂ : ℂ)) • Bℂ by
        rw [← add_smul]; congr 1; push_cast; ring,
        Matrix.exp_add_of_commute _ _ (((Commute.refl Bℂ).smul_left _).smul_right _)]
    rw [hexp]
    simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec, add_assoc]
  · simp only [Function.comp_apply, complexSchrodingerTranslation_apply]; ring

private lemma hasDerivAt_toEuclideanLin_exp_neg_I_smul {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ) (x₀ : EuclideanSpace ℂ (Fin m)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        Matrix.toEuclideanLin
          (NormedSpace.exp ((-Complex.I * (s : ℂ)) • B.map Complex.ofReal)) x₀)
      (-Complex.I •
        Matrix.toEuclideanLin (B.map Complex.ofReal)
          (Matrix.toEuclideanLin
            (NormedSpace.exp ((-Complex.I * (t : ℂ)) • B.map Complex.ofReal)) x₀)) t := by
  set Bℂ : Matrix (Fin m) (Fin m) ℂ := B.map Complex.ofReal
  let L : Matrix (Fin m) (Fin m) ℂ →L[ℝ] EuclideanSpace ℂ (Fin m) :=
    (((LinearMap.applyₗ x₀).comp Matrix.toEuclideanLin.toLinearMap).restrictScalars
      ℝ).toContinuousLinearMap
  have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)
  have hexp' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-Complex.I * (s : ℂ)) • Bℂ))
      (-Complex.I • (Bℂ * NormedSpace.exp ((-Complex.I * (t : ℂ)) • Bℂ))) t := by
    refine ((hasDerivAt_exp_smul_const' Bℂ (-Complex.I * (t : ℂ))).scomp t hlin).congr_deriv ?_
    congr 1
  refine (L.hasFDerivAt.comp_hasDerivAt t hexp').congr_deriv ?_
  change Matrix.toEuclideanLin
      (-Complex.I • (Bℂ * NormedSpace.exp ((-Complex.I * (t : ℂ)) • Bℂ))) x₀ = _
  rw [map_smul, LinearMap.smul_apply]
  congr 1
  refine PiLp.ext fun i ↦ ?_
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Complex non-commutative translation commutation law:
$(\partial_t - i \mathscr{L})(f \circ \tau_{(x_0, s_0)}) =
((\partial_t - i \mathscr{L}) f) \circ \tau_{(x_0, s_0)}$ for every differentiable space-time
function $f$ holomorphic in the spatial variable. -/
theorem complexSchrodingerOp_comp_complexSchrodingerTranslation {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (x₀ : EuclideanSpace ℂ (Fin m)) (s₀ : ℝ)
    {f : EuclideanSpace ℂ (Fin m) × ℝ → ℂ} (hf : Differentiable ℝ f)
    (hf_holo : ∀ t : ℝ, Differentiable ℂ (fun y ↦ f (y, t))) :
    complexSchrodingerOp Q B (f ∘ complexSchrodingerTranslation B x₀ s₀) =
      (complexSchrodingerOp Q B f) ∘ complexSchrodingerTranslation B x₀ s₀ := by
  ext ⟨y, t⟩
  set Bℂ : Matrix (Fin m) (Fin m) ℂ := B.map Complex.ofReal
  set c := Matrix.toEuclideanLin (NormedSpace.exp ((-Complex.I * (t : ℂ)) • Bℂ)) x₀
  set z := y + c
  set τ := t + s₀
  have hy1 : fderiv ℂ (fun y' ↦ f (y' + c, τ)) y = fderiv ℂ (fun y' ↦ f (y', τ)) z :=
    fderiv_comp_add_right (𝕜 := ℂ) (f := fun y' ↦ f (y', τ)) (x := y) c
  have hy2 : fderiv ℂ (fderiv ℂ (fun y' ↦ f (y' + c, τ))) y =
      fderiv ℂ (fderiv ℂ (fun y' ↦ f (y', τ))) z := by
    have hall : fderiv ℂ (fun y' ↦ f (y' + c, τ)) =
        fun y' ↦ fderiv ℂ (fun w ↦ f (w, τ)) (y' + c) :=
      funext fun y' ↦ fderiv_comp_add_right (𝕜 := ℂ) (f := fun w ↦ f (w, τ)) (x := y') c
    rw [hall]
    exact fderiv_comp_add_right (𝕜 := ℂ) (f := fderiv ℂ (fun w ↦ f (w, τ))) (x := y) c
  have hcurve : HasDerivAt (fun s : ℝ ↦ complexSchrodingerTranslation B x₀ s₀ (y, s))
      (-Complex.I • Matrix.toEuclideanLin Bℂ c, 1) t :=
    ((hasDerivAt_toEuclideanLin_exp_neg_I_smul B x₀ t).const_add y).prodMk
      ((hasDerivAt_id t).add_const s₀)
  have ht_comp : deriv (fun s : ℝ ↦ f (complexSchrodingerTranslation B x₀ s₀ (y, s))) t =
      fderiv ℝ f (z, τ) (-Complex.I • Matrix.toEuclideanLin Bℂ c, 1) :=
    ((hf (z, τ)).hasFDerivAt.comp_hasDerivAt t hcurve).deriv
  have ht_orig : deriv (fun s : ℝ ↦ f (z, s)) τ = fderiv ℝ f (z, τ) (0, 1) := by
    have hcurve0 : HasDerivAt (fun s : ℝ ↦ (z, s)) ((0 : EuclideanSpace ℂ (Fin m)), (1 : ℝ)) τ :=
      (hasDerivAt_const τ z).prodMk (hasDerivAt_id τ)
    exact ((hf (z, τ)).hasFDerivAt.comp_hasDerivAt τ hcurve0).deriv
  have h_slice : ∀ v : EuclideanSpace ℂ (Fin m),
      fderiv ℂ (fun w ↦ f (w, τ)) z v = fderiv ℝ f (z, τ) (v, 0) := fun v ↦ by
    have hreal : fderiv ℝ (fun w ↦ f (w, τ)) z v = fderiv ℝ f (z, τ) (v, 0) := by
      have hmap : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin m) ↦ (w, τ))
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin m))).prod
            (0 : EuclideanSpace ℂ (Fin m) →L[ℝ] ℝ)) z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const τ z)
      have h1 := ((hf (z, τ)).hasFDerivAt.comp z hmap).fderiv
      exact DFunLike.congr_fun h1 v
    have hholo : fderiv ℝ (fun w ↦ f (w, τ)) z =
        (fderiv ℂ (fun w ↦ f (w, τ)) z).restrictScalars ℝ :=
      ((hf_holo τ z).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [← hreal, hholo]; rfl
  have hsplit : (-Complex.I • Matrix.toEuclideanLin Bℂ c, (1 : ℝ)) =
      (-Complex.I • Matrix.toEuclideanLin Bℂ c, (0 : ℝ)) +
        ((0 : EuclideanSpace ℂ (Fin m)), (1 : ℝ)) := by ext <;> simp
  simp only [Function.comp_apply, complexSchrodingerOp_apply, complexKolmogorovOp_apply]
  change deriv (fun s ↦ f (complexSchrodingerTranslation B x₀ s₀ (y, s))) t -
      Complex.I * (∑ i : Fin m, ∑ j : Fin m, (Q i j : ℂ) *
        fderiv ℂ (fderiv ℂ (fun y' ↦ f (y' + c, τ))) y
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
        fderiv ℂ (fun y' ↦ f (y' + c, τ)) y (Matrix.toEuclideanLin Bℂ y)) =
    deriv (fun s ↦ f (z, s)) τ -
      Complex.I * (∑ i : Fin m, ∑ j : Fin m, (Q i j : ℂ) *
        fderiv ℂ (fderiv ℂ (fun y' ↦ f (y', τ))) z
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
        fderiv ℂ (fun y' ↦ f (y', τ)) z (Matrix.toEuclideanLin Bℂ z))
  rw [hy1, hy2, ht_comp, ht_orig, hsplit, map_add,
    show Matrix.toEuclideanLin Bℂ z = Matrix.toEuclideanLin Bℂ y + Matrix.toEuclideanLin Bℂ c from
      map_add _ y c, map_add,
    ← h_slice (-Complex.I • Matrix.toEuclideanLin Bℂ c), map_smul, smul_eq_mul,
    h_slice (Matrix.toEuclideanLin Bℂ c)]
  ring

/-! ### 2. Complex Time Function $U(t)$ and Drift-Free PDE Equivalence -/

/-- Complex time function $U(t) = e^{-it} \sin t = \frac{1 - e^{-2it}}{2i}$ appearing in the
complex covariance matrix $Q(t) = U(t) I_m$. -/
@[expose] def ouComplexTime (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * t) * Real.sin t

/-- Definitional equation for `ouComplexTime`. -/
theorem ouComplexTime_def (t : ℝ) :
    ouComplexTime t = Complex.exp (-Complex.I * t) * Real.sin t :=
  rfl

/-- Pointwise evaluation of `ouComplexTime`. -/
@[simp, grind =]
theorem ouComplexTime_apply (t : ℝ) :
    ouComplexTime t = Complex.exp (-Complex.I * t) * Real.sin t :=
  rfl

/-- At $t = 0$, $U(0) = 0$. -/
theorem ouComplexTime_zero : ouComplexTime 0 = 0 := by
  simp [ouComplexTime]

/-- Exponential quotient representation $U(t) = \frac{1 - e^{-2it}}{2i}$. -/
theorem ouComplexTime_eq_sub_div (t : ℝ) :
    ouComplexTime t = (1 - Complex.exp (-2 * Complex.I * t)) / (2 * Complex.I) := by
  rw [ouComplexTime_apply, Complex.ofReal_sin, Complex.sin]
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hI]
  rw [mul_sub, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  have h1 : -(Complex.I * (t : ℂ)) + -(Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ) * 2) := by ring
  have h2 : -(Complex.I * (t : ℂ)) + Complex.I * (t : ℂ) = 0 := by ring
  rw [h1, h2, Complex.exp_zero]
  linear_combination (Complex.exp (-(Complex.I * (t : ℂ) * 2)) - 1) * Complex.I_sq

/-- Derivative of $U(t)$: $U'(t) = e^{-2it}$. -/
theorem hasDerivAt_ouComplexTime (t : ℝ) :
    HasDerivAt ouComplexTime (Complex.exp (-2 * Complex.I * t)) t := by
  rw [show ouComplexTime = fun s : ℝ ↦ (1 - Complex.exp (-2 * Complex.I * s)) / (2 * Complex.I) from
    funext ouComplexTime_eq_sub_div]
  have hlin : HasDerivAt (fun s : ℝ ↦ -2 * Complex.I * (s : ℂ)) (-2 * Complex.I) t := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-2 * Complex.I)
  refine (((hasDerivAt_const t (1 : ℂ)).sub
    ((Complex.hasDerivAt_exp _).comp t hlin)).div_const (2 * Complex.I)).congr_deriv ?_
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hI]; ring

/-- Pointwise derivative `deriv ouComplexTime t = Complex.exp (-2 * Complex.I * t)`. -/
@[simp]
theorem deriv_ouComplexTime (t : ℝ) :
    deriv ouComplexTime t = Complex.exp (-2 * Complex.I * t) :=
  (hasDerivAt_ouComplexTime t).deriv

/-- Integral representation $U(t) = \int_0^t e^{-2is} \, ds$. -/
theorem ouComplexTime_eq_integral (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Complex.exp (-2 * Complex.I * s) = ouComplexTime t := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (-2 * Complex.I * (s : ℂ)))
      MeasureTheory.volume 0 t :=
    (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-2 * Complex.I * (s : ℂ))).intervalIntegrable
      0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_ouComplexTime s) hint, ouComplexTime_zero, sub_zero]

/-- Invertibility of $U(t)$ for every $t \in J = (0, \pi) \cup (\pi, 2\pi)$. -/
theorem ouComplexTime_ne_zero_of_mem_timeIntervalJ {t : ℝ} (ht : t ∈ timeIntervalJ) :
    ouComplexTime t ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _)
    (Complex.ofReal_ne_zero.mpr (mem_timeIntervalJ_iff_sin_ne_zero.mp ht).2)

/-- Real and imaginary decomposition $i U(t) = \sin^2 t + i \frac{\sin(2t)}{2}$. -/
theorem I_mul_ouComplexTime_eq (t : ℝ) :
    Complex.I * ouComplexTime t =
      ((Real.sin t ^ 2 : ℝ) : ℂ) + Complex.I * ((Real.sin (2 * t) / 2 : ℝ) : ℂ) := by
  rw [ouComplexTime_apply, show (-Complex.I * (t : ℂ)) = (-(t : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_two_mul]
  push_cast
  linear_combination -(Complex.sin (t : ℂ) ^ 2) * Complex.I_sq

/-- Canonical real-to-complex coordinate embedding $\mathbb{R}^m \hookrightarrow \mathbb{C}^m$. -/
@[expose] def complexifyEuclidean {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℂ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℂ)).symm fun j ↦ (x j : ℂ)

/-- Coordinate evaluation of `complexifyEuclidean`. -/
@[simp]
theorem complexifyEuclidean_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    complexifyEuclidean x j = (x j : ℂ) :=
  rfl

/-- Complex-analytic Laplacian $\Delta_{\mathbb{C}} g(z) = \sum_{j=1}^m \partial_{z_j}^2 g(z)$ on
$\mathbb{C}^m$. -/
def ouComplexLaplacian {m : ℕ} (g : EuclideanSpace ℂ (Fin m) → ℂ)
    (z : EuclideanSpace ℂ (Fin m)) : ℂ :=
  ∑ j : Fin m, fderiv ℂ (fderiv ℂ g) z (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)

/-- Complex-analytic Ornstein–Uhlenbeck operator
$\mathscr{L}_{\mathbb{C}} g(z) = \Delta_{\mathbb{C}} g(z) - D_{\mathbb{C}} g(z)(z)$ on
$\mathbb{C}^m$. -/
def ouComplexOperator {m : ℕ} (g : EuclideanSpace ℂ (Fin m) → ℂ)
    (z : EuclideanSpace ℂ (Fin m)) : ℂ :=
  ouComplexLaplacian g z - fderiv ℂ g z z

/-- Complex-spatial Ornstein–Uhlenbeck Schrödinger operator
$(\partial_t - i \mathscr{L}_{\mathbb{C}}) f(z, t)$ on $\mathbb{C}^m \times \mathbb{R}$. -/
@[expose] def ouComplexSchrodingerOp {m : ℕ} (f : EuclideanSpace ℂ (Fin m) × ℝ → ℂ)
    (zt : EuclideanSpace ℂ (Fin m) × ℝ) : ℂ :=
  deriv (fun t ↦ f (zt.1, t)) zt.2 - Complex.I * ouComplexOperator (fun z ↦ f (z, zt.2)) zt.1

/-- Pointwise evaluation of `ouComplexSchrodingerOp`. -/
@[simp, grind =]
theorem ouComplexSchrodingerOp_apply {m : ℕ} (f : EuclideanSpace ℂ (Fin m) × ℝ → ℂ)
    (zt : EuclideanSpace ℂ (Fin m) × ℝ) :
    ouComplexSchrodingerOp f zt =
      deriv (fun t ↦ f (zt.1, t)) zt.2 - Complex.I * ouComplexOperator (fun z ↦ f (z, zt.2)) zt.1 :=
  rfl

/-- Drift-removing change of variables $v(x, t) = f(e^{it} x, t)$ connecting
$\partial_t f - i \mathscr{L} f = 0$ with $\partial_t v - i U'(t) \Delta v = 0$. -/
@[expose] def ouDriftTransform {m : ℕ} (f : EuclideanSpace ℂ (Fin m) × ℝ → ℂ)
    (xt : EuclideanSpace ℝ (Fin m) × ℝ) : ℂ :=
  f (Complex.exp (Complex.I * xt.2) • complexifyEuclidean xt.1, xt.2)

/-- Definitional equation for `ouDriftTransform`. -/
theorem ouDriftTransform_def {m : ℕ} (f : EuclideanSpace ℂ (Fin m) × ℝ → ℂ) :
    ouDriftTransform f = fun xt ↦
      f (Complex.exp (Complex.I * xt.2) • complexifyEuclidean xt.1, xt.2) :=
  rfl

/-- Pointwise evaluation of `ouDriftTransform`. -/
@[simp, grind =]
theorem ouDriftTransform_apply {m : ℕ} (f : EuclideanSpace ℂ (Fin m) × ℝ → ℂ)
    (xt : EuclideanSpace ℝ (Fin m) × ℝ) :
    ouDriftTransform f xt =
      f (Complex.exp (Complex.I * xt.2) • complexifyEuclidean xt.1, xt.2) :=
  rfl

/-- Drift-free time-rescaled Schrödinger operator
$(\partial_t - i U'(t) \Delta_x) v(x, t)$ on $\mathbb{R}^m \times \mathbb{R}$. -/
@[expose] def ouDriftFreeSchrodingerOp {m : ℕ} (v : EuclideanSpace ℝ (Fin m) × ℝ → ℂ)
    (xt : EuclideanSpace ℝ (Fin m) × ℝ) : ℂ :=
  deriv (fun t ↦ v (xt.1, t)) xt.2 -
    Complex.I * deriv ouComplexTime xt.2 * Δ (fun y ↦ v (y, xt.2)) xt.1

/-- Definitional equation for `ouDriftFreeSchrodingerOp`. -/
theorem ouDriftFreeSchrodingerOp_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m) × ℝ → ℂ) :
    ouDriftFreeSchrodingerOp v = fun xt ↦
      deriv (fun t ↦ v (xt.1, t)) xt.2 -
        Complex.I * deriv ouComplexTime xt.2 * Δ (fun y ↦ v (y, xt.2)) xt.1 :=
  rfl

/-- Pointwise evaluation of `ouDriftFreeSchrodingerOp`. -/
@[simp, grind =]
theorem ouDriftFreeSchrodingerOp_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m) × ℝ → ℂ)
    (xt : EuclideanSpace ℝ (Fin m) × ℝ) :
    ouDriftFreeSchrodingerOp v xt =
      deriv (fun t ↦ v (xt.1, t)) xt.2 -
        Complex.I * deriv ouComplexTime xt.2 * Δ (fun y ↦ v (y, xt.2)) xt.1 :=
  rfl

private def complexifyEuclideanCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := complexifyEuclidean
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

private lemma complexifyEuclideanCLM_single {m : ℕ} (j : Fin m) :
    complexifyEuclideanCLM m (EuclideanSpace.single j 1) = EuclideanSpace.single j 1 := by
  ext i
  change (((EuclideanSpace.single j (1 : ℝ)) i : ℝ) : ℂ) = (EuclideanSpace.single j (1 : ℂ)) i
  by_cases hij : i = j <;> simp [hij]

/-- Chain-rule identity relating the drift-free evolution $\partial_t v - i U'(t) \Delta v$ of
$v(x, t) = f(e^{it} x, t)$ to the Ornstein–Uhlenbeck Schrödinger evolution
$\partial_t f - i \mathscr{L} f$:
$(\partial_t - i U'(t) \Delta)(f(e^{it}\cdot, t))(x, t) =
((\partial_t - i \mathscr{L}_{\mathbb{C}}) f)(e^{it} x, t)$. -/
theorem ouDriftFreeSchrodingerOp_ouDriftTransform {m : ℕ}
    {f : EuclideanSpace ℂ (Fin m) × ℝ → ℂ} (hf : Differentiable ℝ f)
    (hf_holo : ∀ t : ℝ, ContDiff ℂ 2 (fun z ↦ f (z, t)))
    (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ouDriftFreeSchrodingerOp (ouDriftTransform f) (x, t) =
      ouComplexSchrodingerOp f (Complex.exp (Complex.I * t) • complexifyEuclidean x, t) := by
  set α : ℂ := Complex.exp (Complex.I * t)
  set z : EuclideanSpace ℂ (Fin m) := α • complexifyEuclidean x
  set g : EuclideanSpace ℂ (Fin m) → ℂ := fun w ↦ f (w, t)
  have hg_diff : ∀ w, DifferentiableAt ℂ g w := fun w ↦
    (hf_holo t).differentiable (by norm_num) w
  have hg1_diff : DifferentiableAt ℂ (fderiv ℂ g) z :=
    ((hf_holo t).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have hcurve : HasDerivAt
      (fun s : ℝ ↦ (Complex.exp (Complex.I * s) • complexifyEuclidean x, s))
      (Complex.I • z, 1) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) (Complex.I * α) t := by
      have hc := (Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).comp t hlin
      exact hc.congr_deriv (by dsimp [α]; ring)
    have hexp_vec : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * s) • complexifyEuclidean x)
        (Complex.I • z) t := by
      simpa [z, mul_smul] using hexp.smul_const (complexifyEuclidean x)
    exact hexp_vec.prodMk (hasDerivAt_id t)
  have ht_comp : deriv (fun s : ℝ ↦ ouDriftTransform f (x, s)) t =
      fderiv ℝ f (z, t) (Complex.I • z, 1) :=
    ((hf (z, t)).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ ↦ (Complex.exp (Complex.I * s) • complexifyEuclidean x, s)) t hcurve).deriv
  have ht_orig : deriv (fun s : ℝ ↦ f (z, s)) t = fderiv ℝ f (z, t) (0, 1) := by
    have hcurve0 : HasDerivAt (fun s : ℝ ↦ (z, s)) ((0 : EuclideanSpace ℂ (Fin m)), (1 : ℝ)) t :=
      (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
    exact ((hf (z, t)).hasFDerivAt.comp_hasDerivAt t hcurve0).deriv
  have hz_holo : fderiv ℝ f (z, t) (Complex.I • z, 0) = Complex.I * fderiv ℂ g z z := by
    have hreal : fderiv ℝ g z (Complex.I • z) = fderiv ℝ f (z, t) (Complex.I • z, 0) := by
      have hmap : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin m) ↦ (w, t))
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin m))).prod
            (0 : EuclideanSpace ℂ (Fin m) →L[ℝ] ℝ)) z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
      have h1 := ((hf (z, t)).hasFDerivAt.comp z hmap).fderiv
      exact DFunLike.congr_fun h1 (Complex.I • z)
    have hholo : fderiv ℝ g z = (fderiv ℂ g z).restrictScalars ℝ :=
      ((hg_diff z).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [← hreal, hholo]; change fderiv ℂ g z (Complex.I • z) = _; rw [map_smul, smul_eq_mul]
  have hsplit : (Complex.I • z, (1 : ℝ)) =
      (Complex.I • z, (0 : ℝ)) + ((0 : EuclideanSpace ℂ (Fin m)), (1 : ℝ)) := by ext <;> simp
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m) := α • complexifyEuclideanCLM m
  have hL_single : ∀ j : Fin m, L (EuclideanSpace.single j 1) = α • EuclideanSpace.single j 1 :=
    fun j ↦ by
      change α • complexifyEuclideanCLM m (EuclideanSpace.single j 1) = _
      rw [complexifyEuclideanCLM_single j]
  have hgL_smooth : ContDiff ℝ 2 (g ∘ L) := ((hf_holo t).restrict_scalars ℝ).comp L.contDiff
  have hlap_v : Δ (fun y ↦ ouDriftTransform f (y, t)) x = α ^ 2 * ouComplexLaplacian g z := by
    change Δ (g ∘ L) x = α ^ 2 * ouComplexLaplacian g z
    rw [ouComplexLaplacian,
      congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (g ∘ L)
        (EuclideanSpace.basisFun (Fin m) ℝ)) x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    set v := EuclideanSpace.single j (1 : ℝ)
    have happ : fderiv ℝ (fderiv ℝ (g ∘ L)) x v v =
        fderiv ℝ (fun y ↦ fderiv ℝ (g ∘ L) y v) x v := by
      have hd1 := ((hgL_smooth.fderiv_right (m := 1) le_rfl).differentiable
        one_ne_zero x).hasFDerivAt
      have hd2 := ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x hd1).fderiv
      exact (DFunLike.congr_fun hd2 v).symm
    have hdir : (fun y ↦ fderiv ℝ (g ∘ L) y v) =
        (fun w ↦ fderiv ℂ g w (α • EuclideanSpace.single j 1)) ∘ L := funext fun y ↦ by
      have hfd1 : fderiv ℝ (g ∘ L) y = ((fderiv ℂ g (L y)).restrictScalars ℝ).comp L :=
        (((hg_diff (L y)).hasFDerivAt.restrictScalars ℝ).comp y L.hasFDerivAt).fderiv
      rw [Function.comp_apply, hfd1, ContinuousLinearMap.comp_apply]
      change fderiv ℂ g (L y) (L v) = _; rw [hL_single j]
    rw [happ, hdir]
    let E_j : (EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ (α • EuclideanSpace.single j 1)
    have h2 : HasFDerivAt (fun w ↦ fderiv ℂ g w (α • EuclideanSpace.single j 1))
        ((E_j.comp (fderiv ℂ (fderiv ℂ g) (L x))).restrictScalars ℝ) (L x) :=
      (E_j.hasFDerivAt.comp (L x) hg1_diff.hasFDerivAt).restrictScalars ℝ
    rw [(h2.comp x L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℂ (fderiv ℂ g) (L x) (L v) (α • EuclideanSpace.single j 1) = _
    rw [hL_single j]
    change fderiv ℂ (fderiv ℂ g) z (α • EuclideanSpace.single j 1)
      (α • EuclideanSpace.single j 1) = _
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hexp_cancel : Complex.exp (-2 * Complex.I * t) * α ^ 2 = 1 := by
    dsimp [α]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have h0 : -2 * Complex.I * (t : ℂ) + (2 : ℕ) * (Complex.I * (t : ℂ)) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  simp only [ouDriftFreeSchrodingerOp_apply, ouComplexSchrodingerOp_apply,
    ouComplexOperator, deriv_ouComplexTime]
  change deriv (fun s ↦ ouDriftTransform f (x, s)) t -
      Complex.I * Complex.exp (-2 * Complex.I * t) * Δ (fun y ↦ ouDriftTransform f (y, t)) x =
    deriv (fun s ↦ f (z, s)) t - Complex.I * (ouComplexLaplacian g z - fderiv ℂ g z z)
  rw [ht_comp, hsplit, map_add, hz_holo, ht_orig, hlap_v]
  calc Complex.I * fderiv ℂ g z z + fderiv ℝ f (z, t) (0, 1) -
        Complex.I * Complex.exp (-2 * Complex.I * t) * (α ^ 2 * ouComplexLaplacian g z)
      = fderiv ℝ f (z, t) (0, 1) + Complex.I * fderiv ℂ g z z -
          Complex.I * (Complex.exp (-2 * Complex.I * t) * α ^ 2) * ouComplexLaplacian g z := by ring
    _ = fderiv ℝ f (z, t) (0, 1) - Complex.I * (ouComplexLaplacian g z - fderiv ℂ g z z) := by
        rw [hexp_cancel]; ring

/-- Equivalence of PDE solutions under the drift-removing transform $v(x, t) = f(e^{it} x, t)$. -/
theorem ouDriftFreeSchrodingerOp_ouDriftTransform_eq_zero_iff {m : ℕ}
    {f : EuclideanSpace ℂ (Fin m) × ℝ → ℂ} (hf : Differentiable ℝ f)
    (hf_holo : ∀ t : ℝ, ContDiff ℂ 2 (fun z ↦ f (z, t)))
    (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ouDriftFreeSchrodingerOp (ouDriftTransform f) (x, t) = 0 ↔
      ouComplexSchrodingerOp f (Complex.exp (Complex.I * t) • complexifyEuclidean x, t) = 0 := by
  rw [ouDriftFreeSchrodingerOp_ouDriftTransform hf hf_holo x t]

end Papers.arxiv_2509_23466
