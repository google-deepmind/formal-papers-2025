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
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Papers.arxiv_2509_23466.Foundations
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Section 1 Ornstein–Uhlenbeck Operator, Hermite Basis, and Unitary Group $e^{it\mathscr{L}}$

This module formalizes the Ornstein–Uhlenbeck operator
$\mathscr{L} = \Delta - \langle x, \nabla \rangle$, its Bargmann intertwining with the harmonic
oscillator $-\Delta + \frac{|x|^2}{4} - \frac{m}{2}$, its symmetry in $L^2(\mathbb{R}^m, d\gamma)$,
the multivariate Gaussian Hermite Hilbert basis, the strongly continuous unitary group
$e^{it\mathscr{L}}$, and its infinitesimal generator and Cauchy problem from Section 1 of Nicola
Garofalo, *Dispersive equations with invariant measures* (`arXiv:2509.23466v1`), under standard
Lean axioms:

1. **Ornstein–Uhlenbeck differential operator $\mathscr{L} = \Delta - \langle x, \nabla \rangle$**:
   equivalence with `kolmogorovOp 1 (-1)`, Bargmann conjugation identity
   $e^{-|x|^2/4} (\mathscr{L} \varphi)(x) =
   \Delta \psi(x) + (\frac{m}{2} - \frac{|x|^2}{4}) \psi(x)$ for $\psi = e^{-|x|^2/4} \varphi$,
   closure of $\mathscr{K}(\mathbb{R}^m)$ under $\mathscr{L}$, and symmetry
   $\langle \mathscr{L} \varphi_1, \varphi_2 \rangle_{L^2(d\gamma)} =
   \langle \varphi_1, \mathscr{L} \varphi_2 \rangle_{L^2(d\gamma)}$ on $\mathscr{K}(\mathbb{R}^m)$.
2. **Multivariate Gaussian Hermite Hilbert basis of $L^2(\mathbb{R}^m, d\gamma)$**:
   normalized multi-index Hermite polynomials
   $\Phi_\alpha(x) = \prod_j H_{\alpha_j}(x_j) / \sqrt{\alpha_j!}$, inclusion in
   $\mathscr{K}(\mathbb{R}^m)$, exact eigenfunction equation
   $\mathscr{L} \Phi_\alpha = -|\alpha| \Phi_\alpha$, and transport of
   `TauCeti.gaussianHermitePiBasis` along `MeasurableEquiv.toLp` to a genuine
   `HilbertBasis (Fin m → ℕ) ℂ (Lp ℂ 2 (ouGaussianMeasure m))`.
3. **Strongly continuous unitary group $e^{it\mathscr{L}}$ and Cauchy problem**:
   spectral diagonal construction $e^{it\mathscr{L}} \Phi_\alpha = e^{-it|\alpha|} \Phi_\alpha$,
   isometry and group laws ($t = 0$, $t + s$, inverse $-t$), $2\pi$-periodicity, parity reflection
   $(e^{\pm i\pi\mathscr{L}} f)(x) = f(-x)$ almost everywhere, strong continuity
   $t \mapsto e^{it\mathscr{L}} f$, strong $L^2(d\gamma)$ differentiability at $t = 0$ with
   generator $i\mathscr{L}$ on $\mathscr{K}(\mathbb{R}^m)$, and Hilbert-coordinate ODE uniqueness
   for the homogeneous Cauchy problem $\partial_t u - i\mathscr{L} u = 0$.

## Main declarations

- `Papers.«arxiv-2509.23466».ouOperator`
- `Papers.«arxiv-2509.23466».bargmannPsi_ouOperator`
- `Papers.«arxiv-2509.23466».inner_ouOperator_eq_of_isInClassK`
- `Papers.«arxiv-2509.23466».ouHermitePoly`
- `Papers.«arxiv-2509.23466».ouOperator_ouHermitePoly`
- `Papers.«arxiv-2509.23466».ouHermiteBasis`
- `Papers.«arxiv-2509.23466».ouUnitaryGroup`
- `Papers.«arxiv-2509.23466».coeFn_ouUnitaryGroup_pi`
- `Papers.«arxiv-2509.23466».continuous_ouUnitaryGroup_apply`
- `Papers.«arxiv-2509.23466».hasDerivAt_ouUnitaryGroup_zero`
- `Papers.«arxiv-2509.23466».eq_ouUnitaryGroup_of_repr_ode`

## Source correspondence

- `Schrodinger_OU.tex`, Section 1, lines 450–510 (Eqs. (1.19)–(1.22)).
-/

public section

open Filter MeasureTheory ProbabilityTheory Polynomial
open scoped ContDiff ENNReal InnerProductSpace Laplacian Topology

namespace Papers.arxiv_2509_23466

/-! ### 1. Ornstein–Uhlenbeck Differential Operator and Bargmann Intertwining -/

/-- The Ornstein–Uhlenbeck differential operator
$\mathscr{L} f(x) = \Delta f(x) - Df(x)(x) = \Delta f(x) - \langle x, \nabla f(x) \rangle$ on
$\mathbb{R}^m$. -/
@[expose] noncomputable def ouOperator {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin m) → F) (x : EuclideanSpace ℝ (Fin m)) : F :=
  Δ f x - fderiv ℝ f x x

/-- Function-level unfolding of `ouOperator`. -/
theorem ouOperator_def {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin m) → F) :
    ouOperator f = fun x ↦ Δ f x - fderiv ℝ f x x :=
  rfl

/-- Unfolding formula for `ouOperator`. -/
@[simp, grind =]
theorem ouOperator_apply {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin m) → F) (x : EuclideanSpace ℝ (Fin m)) :
    ouOperator f x = Δ f x - fderiv ℝ f x x :=
  rfl

/-- Agreement between `ouOperator` and `kolmogorovOp 1 (-1)` for $C^2$ complex-valued functions. -/
theorem ouOperator_eq_kolmogorovOp {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℂ}
    {x : EuclideanSpace ℝ (Fin m)} (_hf : ContDiffAt ℝ 2 f x) :
    ouOperator f x =
      kolmogorovOp (1 : Matrix (Fin m) (Fin m) ℝ) (-1 : Matrix (Fin m) (Fin m) ℝ) f x := by
  rw [ouOperator_apply, kolmogorovOp_apply]
  have hlap : Δ f x = ∑ i : Fin m,
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin m) ℝ)) x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    simp [EuclideanSpace.basisFun_apply]
  have hsum : (∑ i : Fin m, ∑ j : Fin m,
      ((1 : Matrix (Fin m) (Fin m) ℝ) i j : ℂ) *
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) =
      Δ f x := by
    rw [hlap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hdrift : Matrix.toEuclideanLin (-1 : Matrix (Fin m) (Fin m) ℝ) x = -x := by
    ext i
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simp
  rw [hsum, hdrift, map_neg, sub_eq_add_neg]

/-- Bargmann conjugation formula intertwining the Ornstein–Uhlenbeck operator $\mathscr{L}$ on
$\varphi(x) = e^{|x|^2/4} \psi(x)$ with the shifted harmonic oscillator
$\Delta + \frac{m}{2} - \frac{|x|^2}{4}$ on $\psi$:
$e^{-|x|^2/4} (\mathscr{L} \varphi)(x) =
\Delta \psi(x) + \left(\frac{m}{2} - \frac{\|x\|^2}{4}\right) \psi(x)$. -/
theorem bargmannPsi_ouOperator {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : EuclideanSpace ℝ (Fin m) → F} (hφ : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin m)) :
    bargmannPsi (ouOperator φ) x =
      Δ (bargmannPsi φ) x + ((m : ℝ) / 2 - ‖x‖ ^ 2 / 4) • bargmannPsi φ x := by
  set ψ := bargmannPsi φ
  have hφ_eq : φ = fun y ↦ Real.exp (‖y‖ ^ 2 / 4) • ψ y := (bargmannPhi_bargmannPsi φ).symm
  have hψ : ContDiff ℝ 2 ψ := by
    have hexp : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-‖y‖ ^ 2 / 4)) := by
      have harg : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin m) ↦ -‖y‖ ^ 2 / 4) :=
        ((contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin m))).neg).div_const 4
      exact Real.contDiff_exp.comp harg
    exact hexp.smul hφ
  set w : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ Real.exp (‖y‖ ^ 2 / 4)
  have hw_smooth : ContDiff ℝ ∞ w :=
    Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).div_const 4)
  have hw_fderiv : ∀ y : EuclideanSpace ℝ (Fin m),
      HasFDerivAt w ((w y / 2) • innerSL ℝ y) y := fun y ↦ by
    have hnsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2 / 4)
        ((1 / 2 : ℝ) • innerSL ℝ y) y := by
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2)
          ((2 : ℕ) • innerSL ℝ y) y := by
        simpa [ContinuousLinearMap.comp_id] using (hasFDerivAt_id y).norm_sq
      have h2 := h1.mul_const (1 / 4 : ℝ)
      convert h2 using 1
      · ext z; simp [div_eq_mul_inv]
      · ext v
        simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
        ring
    have hcomp := (Real.hasDerivAt_exp (‖y‖ ^ 2 / 4)).comp_hasFDerivAt y hnsq
    have hfun : (Real.exp ∘ fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2 / 4) = w := rfl
    rw [hfun] at hcomp
    convert hcomp using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, w]
    ring
  have hw_grad : gradient w x = (w x / 2) • x := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, (hw_fderiv x).fderiv]
    simp [inner_smul_left]
  have hw_lap : Δ w x = (‖x‖ ^ 2 / 4 + (m : ℝ) / 2) * w x := by
    let ρ : ℝ → ℝ := fun r ↦ Real.exp (r / 4)
    have hρ : ContDiff ℝ 2 ρ := Real.contDiff_exp.comp (contDiff_id.div_const 4)
    have hw_ρ : w = fun y ↦ ρ (‖y‖ ^ 2) := rfl
    have hρ1 : ∀ r : ℝ, HasDerivAt ρ (Real.exp (r / 4) / 4) r := fun r ↦ by
      have hr : HasDerivAt (fun s : ℝ ↦ s / 4) (1 / 4) r := (hasDerivAt_id r).div_const 4
      have hc := (Real.hasDerivAt_exp (r / 4)).comp r hr
      have hfun : (Real.exp ∘ fun s : ℝ ↦ s / 4) = ρ := rfl
      rw [hfun] at hc
      convert hc using 1
      ring
    have hρ1_eq : deriv ρ = fun r ↦ Real.exp (r / 4) / 4 := funext fun r ↦ (hρ1 r).deriv
    have hρ2 : deriv (deriv ρ) (‖x‖ ^ 2) = Real.exp (‖x‖ ^ 2 / 4) / 16 := by
      rw [hρ1_eq]
      exact (((hρ1 (‖x‖ ^ 2)).div_const 4).congr_deriv (by ring)).deriv
    rw [hw_ρ, hρ.laplacian_comp_norm_sq x, hρ2, hρ1_eq,
      finrank_euclideanSpace, Fintype.card_fin]
    dsimp [w]
    ring
  have hlap_φ : Δ φ x =
      w x • Δ ψ x + w x • fderiv ℝ ψ x x + (‖x‖ ^ 2 / 4 + (m : ℝ) / 2) • (w x • ψ x) := by
    have hleib := (hw_smooth.contDiffAt.of_le (by simp)).laplacian_fun_smul hψ.contDiffAt (x := x)
    rw [hφ_eq] at *
    rw [hleib, hw_grad, hw_lap, map_smul, smul_smul, smul_smul]
    congr 1
    · congr 1
      have h2 : (2 : ℝ) * (w x / 2) = w x := by ring
      rw [h2]
  have hfderiv_φ : fderiv ℝ φ x x = (‖x‖ ^ 2 / 2) • (w x • ψ x) + w x • fderiv ℝ ψ x x := by
    have hd : fderiv ℝ (fun y ↦ w y • ψ y) x =
        w x • fderiv ℝ ψ x + (fderiv ℝ w x).smulRight (ψ x) :=
      fderiv_fun_smul (hw_smooth.differentiable (by simp) x) (hψ.differentiable (by norm_num) x)
    rw [hφ_eq, hd, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      (hw_fderiv x).fderiv, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      smul_eq_mul, add_comm, smul_smul]
    have hcoeff : w x / 2 * ‖x‖ ^ 2 = ‖x‖ ^ 2 / 2 * w x := by ring
    rw [hcoeff]
  have hprod_one : Real.exp (-‖x‖ ^ 2 / 4) * w x = 1 := by
    dsimp [w]
    rw [← Real.exp_add]
    have h0 : -‖x‖ ^ 2 / 4 + ‖x‖ ^ 2 / 4 = 0 := by ring
    rw [h0, Real.exp_zero]
  rw [bargmannPsi_apply, ouOperator_apply, hlap_φ, hfderiv_φ]
  have hsub :
      (w x • Δ ψ x + w x • fderiv ℝ ψ x x + (‖x‖ ^ 2 / 4 + (m : ℝ) / 2) • (w x • ψ x)) -
        ((‖x‖ ^ 2 / 2) • (w x • ψ x) + w x • fderiv ℝ ψ x x) =
      w x • (Δ ψ x + ((m : ℝ) / 2 - ‖x‖ ^ 2 / 4) • ψ x) := by
    have hcancel : (w x • Δ ψ x + w x • fderiv ℝ ψ x x +
          (‖x‖ ^ 2 / 4 + (m : ℝ) / 2) • (w x • ψ x)) -
        ((‖x‖ ^ 2 / 2) • (w x • ψ x) + w x • fderiv ℝ ψ x x) =
        w x • Δ ψ x +
          ((‖x‖ ^ 2 / 4 + (m : ℝ) / 2) • (w x • ψ x) - (‖x‖ ^ 2 / 2) • (w x • ψ x)) := by
      abel
    rw [hcancel, ← sub_smul, smul_add, smul_comm (w x)]
    congr 2
    ring
  rw [hsub, smul_smul, hprod_one, one_smul]

/-- The class $\mathscr{K}(\mathbb{R}^m)$ is invariant under the Ornstein–Uhlenbeck operator
$\mathscr{L}$: if $\varphi \in \mathscr{K}(\mathbb{R}^m)$, then
$\mathscr{L}\varphi \in \mathscr{K}(\mathbb{R}^m)$. -/
theorem IsInClassK.ouOperator {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : EuclideanSpace ℝ (Fin m) → F} (hφ : IsInClassK φ) :
    IsInClassK (Papers.arxiv_2509_23466.ouOperator φ) := by
  obtain ⟨hφ_smooth, ψ, hψ⟩ := hφ
  have hψ_eq : (ψ : EuclideanSpace ℝ (Fin m) → F) = bargmannPsi φ := funext hψ
  have hou_smooth : ContDiff ℝ ∞ (Papers.arxiv_2509_23466.ouOperator φ) := by
    have h1 : ContDiff ℝ ∞ (Δ φ) := hφ_smooth.laplacian (m := (⊤ : ℕ∞)) (by simp)
    have h2 : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ φ x x) :=
      (hφ_smooth.fderiv_right (by simp)).clm_apply contDiff_id
    exact h1.sub h2
  have hpoly :
      (fun x : EuclideanSpace ℝ (Fin m) ↦ (m : ℝ) / 2 - ‖x‖ ^ 2 / 4).HasTemperateGrowth := by
    have hsub := (Function.HasTemperateGrowth.const ((m : ℝ) / 2)).sub
      ((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin m))).mul
        (Function.HasTemperateGrowth.const (1 / 4 : ℝ)))
    have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ (m : ℝ) / 2 - ‖x‖ ^ 2 / 4) =
        (fun _ ↦ (m : ℝ) / 2) - (fun x ↦ ‖x‖ ^ 2) * (fun _ ↦ 1 / 4) := by
      ext x; simp [div_eq_mul_inv]
    simpa only [← heq] using hsub
  let ψ' : SchwartzMap (EuclideanSpace ℝ (Fin m)) F :=
    Δ ψ + SchwartzMap.smulLeftCLM F (fun x ↦ (m : ℝ) / 2 - ‖x‖ ^ 2 / 4) ψ
  refine ⟨hou_smooth, ψ', fun x ↦ ?_⟩
  have hlap_eq : (Δ ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) F) x = Δ (bargmannPsi φ) x := by
    rw [← hψ_eq, SchwartzMap.laplacian_apply]
  simp only [ψ', add_apply, hlap_eq, SchwartzMap.smulLeftCLM_apply_apply hpoly, hψ x]
  exact (bargmannPsi_ouOperator (hφ_smooth.of_le (by simp)) x).symm

/-- Symmetry (integration by parts) of the Ornstein–Uhlenbeck operator $\mathscr{L}$ in
$L^2(\mathbb{R}^m, d\gamma)$ for functions $\varphi_1, \varphi_2 \in \mathscr{K}(\mathbb{R}^m)$:
$\int_{\mathbb{R}^m} \overline{(\mathscr{L}\varphi_1)(x)} \varphi_2(x) \, d\gamma(x) =
\int_{\mathbb{R}^m} \overline{\varphi_1(x)} (\mathscr{L}\varphi_2)(x) \, d\gamma(x)$. -/
theorem inner_ouOperator_eq_of_isInClassK {m : ℕ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ₁ : IsInClassK φ₁) (hφ₂ : IsInClassK φ₂) :
    ⟪(hφ₁.ouOperator.memLp_two_ouGaussianMeasure).toLp (ouOperator φ₁),
      (hφ₂.memLp_two_ouGaussianMeasure).toLp φ₂⟫_ℂ =
    ⟪(hφ₁.memLp_two_ouGaussianMeasure).toLp φ₁,
      (hφ₂.ouOperator.memLp_two_ouGaussianMeasure).toLp (ouOperator φ₂)⟫_ℂ := by
  let U := bargmannL2Equiv ℂ (E := ℂ) m
  rw [← U.inner_map_map, ← U.inner_map_map]
  obtain ⟨hφ₁_sm, ψ₁, hψ₁⟩ := hφ₁
  obtain ⟨hφ₂_sm, ψ₂, hψ₂⟩ := hφ₂
  set c : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 4)
  have hpoly :
      (fun x : EuclideanSpace ℝ (Fin m) ↦ (m : ℝ) / 2 - ‖x‖ ^ 2 / 4).HasTemperateGrowth := by
    have hsub := (Function.HasTemperateGrowth.const ((m : ℝ) / 2)).sub
      ((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin m))).mul
        (Function.HasTemperateGrowth.const (1 / 4 : ℝ)))
    have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ (m : ℝ) / 2 - ‖x‖ ^ 2 / 4) =
        (fun _ ↦ (m : ℝ) / 2) - (fun x ↦ ‖x‖ ^ 2) * (fun _ ↦ 1 / 4) := by
      ext x; simp [div_eq_mul_inv]
    simpa only [← heq] using hsub
  let Hψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ → SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ :=
    fun ψ ↦ Δ ψ + SchwartzMap.smulLeftCLM ℂ (fun x ↦ (m : ℝ) / 2 - ‖x‖ ^ 2 / 4) ψ
  have hH_apply : ∀ (φ : EuclideanSpace ℝ (Fin m) → ℂ) (hsm : ContDiff ℝ ∞ φ)
      (ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ),
      (∀ x, ψ x = bargmannPsi φ x) → ∀ x, Hψ ψ x = bargmannPsi (ouOperator φ) x := by
    intro φ hsm ψ hψ_pt x
    have hψ_fn : (ψ : EuclideanSpace ℝ (Fin m) → ℂ) = bargmannPsi φ := funext hψ_pt
    have hlap_eq : (Δ ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) x = Δ (bargmannPsi φ) x := by
      rw [← hψ_fn, SchwartzMap.laplacian_apply]
    simp only [Hψ, add_apply, hlap_eq, SchwartzMap.smulLeftCLM_apply_apply hpoly, hψ_pt x]
    exact (bargmannPsi_ouOperator (hsm.of_le (by simp)) x).symm
  have hU_eq : ∀ (φ : EuclideanSpace ℝ (Fin m) → ℂ) (hK : IsInClassK φ)
      (ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ),
      (∀ x, ψ x = bargmannPsi φ x) →
      U ((hK.memLp_two_ouGaussianMeasure).toLp φ) = (c • ψ).toLp 2 volume := by
    intro φ hK ψ hψ_pt
    apply Lp.ext
    have h1 := coeFn_bargmannL2Equiv ℂ (E := ℂ) m ((hK.memLp_two_ouGaussianMeasure).toLp φ)
    have h2 : ((hK.memLp_two_ouGaussianMeasure).toLp φ : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume]
        φ := by
      have h_ac : (volume : Measure (EuclideanSpace ℝ (Fin m))) ≪ ouGaussianMeasure m := by
        rw [ouGaussianMeasure_eq_withDensity]
        exact MeasureTheory.absolutelyContinuous_withDensity_ofReal
          (measurable_ouGaussianDensity m).aemeasurable
          (Filter.Eventually.of_forall (ouGaussianDensity_pos m))
      exact (hK.memLp_two_ouGaussianMeasure).coeFn_toLp.filter_mono h_ac.ae_le
    have h3 := (c • ψ).coeFn_toLp 2 volume
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx3]
    simp only [smul_apply, hψ_pt x, bargmannPsi_apply, hx2, c]
  have hK₁ : IsInClassK φ₁ := ⟨hφ₁_sm, ψ₁, hψ₁⟩
  have hK₂ : IsInClassK φ₂ := ⟨hφ₂_sm, ψ₂, hψ₂⟩
  rw [hU_eq (ouOperator φ₁) hK₁.ouOperator (Hψ ψ₁) (hH_apply φ₁ hφ₁_sm ψ₁ hψ₁),
    hU_eq φ₂ hK₂ ψ₂ hψ₂,
    hU_eq φ₁ hK₁ ψ₁ hψ₁,
    hU_eq (ouOperator φ₂) hK₂.ouOperator (Hψ ψ₂) (hH_apply φ₂ hφ₂_sm ψ₂ hψ₂)]
  rw [L2.inner_def, L2.inner_def]
  have hint_eq1 : ∫ x, ⟪((c • Hψ ψ₁).toLp 2 volume : EuclideanSpace ℝ (Fin m) → ℂ) x,
      ((c • ψ₂).toLp 2 volume : EuclideanSpace ℝ (Fin m) → ℂ) x⟫_ℂ =
      c ^ 2 * ∫ x, ⟪Hψ ψ₁ x, ψ₂ x⟫_ℂ := by
    have hae : (fun x ↦ ⟪((c • Hψ ψ₁).toLp 2 volume : EuclideanSpace ℝ (Fin m) → ℂ) x,
        ((c • ψ₂).toLp 2 volume : EuclideanSpace ℝ (Fin m) → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x ↦ c ^ 2 * ⟪Hψ ψ₁ x, ψ₂ x⟫_ℂ := by
      filter_upwards [(c • Hψ ψ₁).coeFn_toLp 2 volume, (c • ψ₂).coeFn_toLp 2 volume] with
        x hx1 hx2
      rw [hx1, hx2]
      simp only [smul_apply, Complex.real_smul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    rw [integral_congr_ae hae, integral_const_mul]
  have hint_eq2 : ∫ x, ⟪((c • ψ₁).toLp 2 volume : EuclideanSpace ℝ (Fin m) → ℂ) x,
      ((c • Hψ ψ₂).toLp 2 volume : EuclideanSpace ℝ (Fin m) → ℂ) x⟫_ℂ =
      c ^ 2 * ∫ x, ⟪ψ₁ x, Hψ ψ₂ x⟫_ℂ := by
    have hae : (fun x ↦ ⟪((c • ψ₁).toLp 2 volume : EuclideanSpace ℝ (Fin m) → ℂ) x,
        ((c • Hψ ψ₂).toLp 2 volume : EuclideanSpace ℝ (Fin m) → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x ↦ c ^ 2 * ⟪ψ₁ x, Hψ ψ₂ x⟫_ℂ := by
      filter_upwards [(c • ψ₁).coeFn_toLp 2 volume, (c • Hψ ψ₂).coeFn_toLp 2 volume] with
        x hx1 hx2
      rw [hx1, hx2]
      simp only [smul_apply, Complex.real_smul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    rw [integral_congr_ae hae, integral_const_mul]
  rw [hint_eq1, hint_eq2]
  congr 1
  let B2 : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  let B1 : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := B2.flip
  have hB2_apply : ∀ u v : ℂ, B2 u v = ⟪u, v⟫_ℂ := fun u v ↦ by
    change (Complex.conjCLE u) * v = ⟪u, v⟫_ℂ
    simp only [Complex.conjCLE_apply, RCLike.inner_apply, mul_comm]
  let V : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ (m : ℝ) / 2 - ‖x‖ ^ 2 / 4
  have h1_int1 : Integrable (fun x ↦ ⟪(Δ ψ₁ : SchwartzMap _ ℂ) x, ψ₂ x⟫_ℂ) volume := by
    simpa only [SchwartzMap.pairing_apply, hB2_apply] using
      (SchwartzMap.pairing B2 (Δ ψ₁) ψ₂).integrable
  have h1_int2 : Integrable (fun x ↦
      ⟪(SchwartzMap.smulLeftCLM ℂ V ψ₁) x, ψ₂ x⟫_ℂ) volume := by
    simpa only [SchwartzMap.pairing_apply, hB2_apply] using
      (SchwartzMap.pairing B2 (SchwartzMap.smulLeftCLM ℂ V ψ₁) ψ₂).integrable
  have h2_int1 : Integrable (fun x ↦ ⟪ψ₁ x, (Δ ψ₂ : SchwartzMap _ ℂ) x⟫_ℂ) volume := by
    simpa only [SchwartzMap.pairing_apply, hB2_apply] using
      (SchwartzMap.pairing B2 ψ₁ (Δ ψ₂)).integrable
  have h2_int2 : Integrable (fun x ↦
      ⟪ψ₁ x, (SchwartzMap.smulLeftCLM ℂ V ψ₂) x⟫_ℂ) volume := by
    simpa only [SchwartzMap.pairing_apply, hB2_apply] using
      (SchwartzMap.pairing B2 ψ₁ (SchwartzMap.smulLeftCLM ℂ V ψ₂)).integrable
  have hadd1 : (fun x ↦ ⟪Hψ ψ₁ x, ψ₂ x⟫_ℂ) =
      (fun x ↦ ⟪(Δ ψ₁ : SchwartzMap _ ℂ) x, ψ₂ x⟫_ℂ +
        ⟪(SchwartzMap.smulLeftCLM ℂ V ψ₁) x, ψ₂ x⟫_ℂ) := by
    ext x
    change ⟪(Δ ψ₁ + SchwartzMap.smulLeftCLM ℂ V ψ₁) x, ψ₂ x⟫_ℂ = _
    rw [add_apply, inner_add_left]
  have hadd2 : (fun x ↦ ⟪ψ₁ x, Hψ ψ₂ x⟫_ℂ) =
      (fun x ↦ ⟪ψ₁ x, (Δ ψ₂ : SchwartzMap _ ℂ) x⟫_ℂ +
        ⟪ψ₁ x, (SchwartzMap.smulLeftCLM ℂ V ψ₂) x⟫_ℂ) := by
    ext x
    change ⟪ψ₁ x, (Δ ψ₂ + SchwartzMap.smulLeftCLM ℂ V ψ₂) x⟫_ℂ = _
    rw [add_apply, inner_add_right]
  rw [hadd1, hadd2, integral_add h1_int1 h1_int2, integral_add h2_int1 h2_int2]
  congr 1
  · have hg1 := SchwartzMap.integral_bilinear_laplacian_right_eq_neg_sum
      (μ := volume) (EuclideanSpace.basisFun (Fin m) ℝ) ψ₂ ψ₁ B1
    have hg2 := SchwartzMap.integral_bilinear_laplacian_right_eq_neg_sum
      (μ := volume) (EuclideanSpace.basisFun (Fin m) ℝ) ψ₁ ψ₂ B2
    simpa only [B1, ContinuousLinearMap.flip_apply, hB2_apply] using hg1.trans hg2.symm
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply hpoly, SchwartzMap.smulLeftCLM_apply_apply hpoly]
    simp only [Complex.real_smul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring

/-! ### 2. Multivariate Gaussian Hermite Polynomials and Spectral Basis -/

/-- Normalized multivariate probabilists' Hermite polynomial
$\Phi_\alpha(x) = \prod_{j=1}^m \frac{H_{\alpha_j}(x_j)}{\sqrt{\alpha_j!}}$ on $\mathbb{R}^m$. -/
@[expose] noncomputable def ouHermitePoly {m : ℕ} (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  ∏ j : Fin m, (((aeval (x j) (hermite (α j)) : ℝ) / Real.sqrt ((α j).factorial : ℝ) : ℝ) : ℂ)

/-- Unfolding formula for `ouHermitePoly`. -/
@[simp, grind =]
theorem ouHermitePoly_apply {m : ℕ} (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ouHermitePoly α x =
      ∏ j : Fin m,
        (((aeval (x j) (hermite (α j)) : ℝ) / Real.sqrt ((α j).factorial : ℝ) : ℝ) : ℂ) :=
  rfl

/-- Parity of the multivariate Hermite polynomial:
$\Phi_\alpha(-x) = (-1)^{|\alpha|} \Phi_\alpha(x)$. -/
theorem ouHermitePoly_neg {m : ℕ} (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ouHermitePoly α (-x) = (-1 : ℂ) ^ (∑ j, α j) * ouHermitePoly α x := by
  simp only [ouHermitePoly_apply, PiLp.neg_apply, Polynomial.hermite_aeval_neg]
  have hfactor : ∀ j : Fin m,
      ((((-1 : ℝ) ^ α j * aeval (x j) (hermite (α j))) /
          Real.sqrt ((α j).factorial : ℝ) : ℝ) : ℂ) =
      (-1 : ℂ) ^ α j *
        (((aeval (x j) (hermite (α j)) : ℝ) / Real.sqrt ((α j).factorial : ℝ) : ℝ) : ℂ) :=
    fun j ↦ by push_cast; ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma hasTemperateGrowth_aeval_hermite_coord {m : ℕ} (n : ℕ) (j : Fin m) :
    (fun x : EuclideanSpace ℝ (Fin m) ↦ (aeval (x j) (hermite n) : ℝ)).HasTemperateGrowth := by
  let p : ℝ[X] := Polynomial.map (algebraMap ℤ ℝ) (hermite n)
  have hp_eq : ∀ r : ℝ, p.eval r = aeval r (hermite n) := fun r ↦ by
    simp [p, aeval_def, eval₂_eq_eval_map]
  have hp : (fun r : ℝ ↦ p.eval r).HasTemperateGrowth := by
    induction p using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      convert hq₁.add hq₂ using 1
      ext r; simp
    | monomial k c =>
      convert (Function.HasTemperateGrowth.const c).mul (Function.HasTemperateGrowth.id'.pow k)
        using 1
      ext r; simp
  have hproj : (fun x : EuclideanSpace ℝ (Fin m) ↦ x j).HasTemperateGrowth :=
    (EuclideanSpace.proj j).hasTemperateGrowth
  simpa only [Function.comp_def, hp_eq] using hp.comp hproj

/-- Every normalized multivariate Hermite polynomial $\Phi_\alpha$ has temperate growth. -/
theorem hasTemperateGrowth_ouHermitePoly {m : ℕ} (α : Fin m → ℕ) :
    (ouHermitePoly α).HasTemperateGrowth := by
  have hfactor : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        (((aeval (x j) (hermite (α j)) : ℝ) / Real.sqrt ((α j).factorial : ℝ) : ℝ) : ℂ)
          ).HasTemperateGrowth := by
    intro j _
    have hreal : (fun x : EuclideanSpace ℝ (Fin m) ↦
        (aeval (x j) (hermite (α j)) : ℝ) * (Real.sqrt ((α j).factorial : ℝ))⁻¹
          ).HasTemperateGrowth :=
      (hasTemperateGrowth_aeval_hermite_coord (α j) j).mul
        (Function.HasTemperateGrowth.const _)
    simpa [div_eq_mul_inv, Function.comp_def] using
      Complex.hasTemperateGrowth_ofReal.comp hreal
  have hprod : ∀ s : Finset (Fin m),
      (∀ j ∈ s, (fun x : EuclideanSpace ℝ (Fin m) ↦
        (((aeval (x j) (hermite (α j)) : ℝ) / Real.sqrt ((α j).factorial : ℝ) : ℝ) : ℂ)
          ).HasTemperateGrowth) →
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        ∏ j ∈ s,
          (((aeval (x j) (hermite (α j)) : ℝ) / Real.sqrt ((α j).factorial : ℝ) : ℝ) : ℂ)
          ).HasTemperateGrowth := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp [Function.HasTemperateGrowth.const]
    | @insert a s has ih =>
      have ha := hs a (Finset.mem_insert_self a s)
      have hrest := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      convert ha.mul hrest using 1
      ext x
      exact Finset.prod_insert has
  exact hprod Finset.univ hfactor

/-- Every normalized multivariate Hermite polynomial $\Phi_\alpha$ belongs to Garofalo's class
$\mathscr{K}(\mathbb{R}^m)$. -/
theorem isInClassK_ouHermitePoly {m : ℕ} (α : Fin m → ℕ) :
    IsInClassK (ouHermitePoly α) :=
  isInClassK_of_hasTemperateGrowth (hasTemperateGrowth_ouHermitePoly α)

private lemma hermite_ode_one_dim (n : ℕ) (r : ℝ) :
    deriv (deriv fun t : ℝ ↦ (aeval t (hermite n) : ℝ)) r -
      r * deriv (fun t : ℝ ↦ (aeval t (hermite n) : ℝ)) r =
      -(n : ℝ) * aeval r (hermite n) := by
  let p : ℕ → ℝ[X] := fun k ↦ Polynomial.map (algebraMap ℤ ℝ) (hermite k)
  have hp_eval : ∀ k t, (p k).eval t = aeval t (hermite k) := fun k t ↦ by
    simp [p, aeval_def, eval₂_eq_eval_map]
  have hp_deriv : ∀ q : ℝ[X],
      deriv (fun t : ℝ ↦ q.eval t) = fun t ↦ (Polynomial.derivative q).eval t :=
    fun q ↦ funext fun t ↦ (q.hasDerivAt t).deriv
  have hp_d1 : Polynomial.derivative (p n) = n • p (n - 1) := by
    simp [p, Polynomial.derivative_map, Polynomial.derivative_hermite]
  have hp_d2 : Polynomial.derivative (Polynomial.derivative (p n)) =
      (n * (n - 1)) • p (n - 2) := by
    have h := Polynomial.iterate_derivative_hermite n 2
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one] at h
    have hmap := congrArg (Polynomial.map (algebraMap ℤ ℝ)) h
    simpa [p, Polynomial.derivative_map, mul_comm] using hmap
  simp_rw [← hp_eval n]
  rw [hp_deriv (p n), hp_deriv (Polynomial.derivative (p n))]
  change (Polynomial.derivative (Polynomial.derivative (p n))).eval r -
      r * (Polynomial.derivative (p n)).eval r = -(n : ℝ) * (p n).eval r
  rw [hp_d2, hp_d1]
  rcases n with _ | _ | k
  · simp [p]
  · simp [p]
  · have hrec := congrArg (fun q ↦ (aeval r) q) (Polynomial.hermite_add_two k)
    simp only [map_sub, map_mul, aeval_X, nsmul_eq_mul, map_natCast] at hrec
    rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega]
    simp only [nsmul_eq_mul, eval_mul, eval_natCast, hp_eval,
      show k + 1 + 1 = k + 2 by ring]
    push_cast at hrec ⊢
    linear_combination (k + 2 : ℝ) * hrec

/-- Exact eigenfunction identity for the Ornstein–Uhlenbeck operator on multivariate Hermite
polynomials:
$\mathscr{L} \Phi_\alpha(x) = -|\alpha| \Phi_\alpha(x)$, where
$|\alpha| = \sum_{j=1}^m \alpha_j$. -/
theorem ouOperator_ouHermitePoly {m : ℕ} (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ouOperator (ouHermitePoly α) x = -((∑ j, α j : ℕ) : ℂ) * ouHermitePoly α x := by
  let φ : Fin m → ℝ → ℝ := fun j t ↦
    (aeval t (hermite (α j)) : ℝ) / Real.sqrt ((α j).factorial : ℝ)
  let Φℝ : (Fin m → ℝ) → ℝ := fun y ↦ ∏ j, φ j (y j)
  have hφ_smooth : ∀ j, ContDiff ℝ ∞ (φ j) := fun j ↦ by
    let p : ℝ[X] := Polynomial.map (algebraMap ℤ ℝ) (hermite (α j))
    have hp_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ p.eval t) := by
      induction p using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        simpa only [eval_add] using hq₁.add hq₂
      | monomial k c =>
        have hc : ContDiff ℝ ∞ (fun _ : ℝ ↦ c) := contDiff_const
        have hid : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ k) := contDiff_id.pow k
        simpa only [eval_monomial] using hc.mul hid
    have hp_eq : φ j = fun t ↦ p.eval t / Real.sqrt ((α j).factorial : ℝ) := by
      ext t; simp [φ, p, aeval_def, eval₂_eq_eval_map]
    rw [hp_eq]
    exact hp_smooth.div_const _
  have hΦℝ_smooth : ContDiff ℝ ∞ Φℝ :=
    contDiff_prod fun j _ ↦ (hφ_smooth j).comp (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j)
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ) :=
    (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
  have h_eq : ouHermitePoly α = Complex.ofRealCLM ∘ Φℝ ∘ L := by
    ext y
    simp [ouHermitePoly_apply, Φℝ, φ, L, Complex.ofReal_prod]
  set G : EuclideanSpace ℝ (Fin m) → ℝ := Φℝ ∘ L
  have hG_smooth : ContDiff ℝ ∞ G := hΦℝ_smooth.comp L.contDiff
  have h_ofReal_ou : ouOperator (ouHermitePoly α) x = Complex.ofRealCLM (ouOperator G x) := by
    rw [h_eq, ouOperator_apply, ouOperator_apply]
    have hlap : Δ (Complex.ofRealCLM ∘ G) x = Complex.ofRealCLM (Δ G x) :=
      (hG_smooth.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left
    have hfd : fderiv ℝ (Complex.ofRealCLM ∘ G) x x = Complex.ofRealCLM (fderiv ℝ G x x) := by
      rw [(Complex.ofRealCLM.hasFDerivAt.comp x
        (hG_smooth.differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    rw [hlap, hfd, map_sub]
  rw [h_ofReal_ou]
  have hL_single : ∀ i : Fin m, L (EuclideanSpace.single i 1) = Pi.single i 1 := fun i ↦ by
    ext j
    simp [L, Pi.single_apply]
  have hG_fderiv : ∀ y : EuclideanSpace ℝ (Fin m),
      fderiv ℝ G y = (fderiv ℝ Φℝ (L y)).comp L := fun y ↦
    ((hΦℝ_smooth.differentiable (by simp) (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have hG_lap : Δ G x = ∑ i : Fin m,
      fderiv ℝ (fderiv ℝ Φℝ) (L x) (Pi.single i 1) (Pi.single i 1) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin m) ℝ)
      ((hG_smooth.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdir : (fun y ↦ fderiv ℝ G y (EuclideanSpace.basisFun (Fin m) ℝ i)) =
        (fun z : Fin m → ℝ ↦ fderiv ℝ Φℝ z (Pi.single i 1)) ∘ L := by
      ext y
      rw [Function.comp_apply, hG_fderiv y, ContinuousLinearMap.comp_apply,
        EuclideanSpace.basisFun_apply, hL_single i]
    rw [hdir, EuclideanSpace.basisFun_apply]
    have hd2 : HasFDerivAt (fun z : Fin m → ℝ ↦ fderiv ℝ Φℝ z (Pi.single i 1))
        ((fderiv ℝ (fderiv ℝ Φℝ) (L x)).flip (Pi.single i 1)) (L x) :=
      (hΦℝ_smooth.contDiffAt.hasFDerivAt_fderiv_apply (by simp) (Pi.single i 1))
    rw [(hd2.comp x L.hasFDerivAt).fderiv]
    simp [hL_single i]
  have hG_drift : fderiv ℝ G x x = ∑ i : Fin m, x i * fderiv ℝ Φℝ (L x) (Pi.single i 1) := by
    have hx_sum : L x = ∑ i : Fin m, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [L, Pi.single_apply]
    rw [hG_fderiv x, ContinuousLinearMap.comp_apply, hx_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hφ_ode : ∀ i : Fin m,
      deriv (deriv (φ i)) (x i) - x i * deriv (φ i) (x i) = -(α i : ℝ) * φ i (x i) := by
    intro i
    have hd1 : deriv (φ i) = fun t ↦
        deriv (fun s : ℝ ↦ (aeval s (hermite (α i)) : ℝ)) t / Real.sqrt ((α i).factorial : ℝ) :=
      funext fun t ↦ deriv_div_const _
    have hd2 : deriv (deriv (φ i)) (x i) =
        deriv (deriv fun s : ℝ ↦ (aeval s (hermite (α i)) : ℝ)) (x i) /
          Real.sqrt ((α i).factorial : ℝ) := by
      rw [hd1, deriv_div_const]
    rw [hd2, hd1]
    dsimp [φ]
    have h1 := hermite_ode_one_dim (α i) (x i)
    have hpos : Real.sqrt ((α i).factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (α i).factorial_pos)).ne'
    field_simp [hpos]
    linarith
  have hterm : ∀ i : Fin m,
      fderiv ℝ (fderiv ℝ Φℝ) (L x) (Pi.single i 1) (Pi.single i 1) -
        x i * fderiv ℝ Φℝ (L x) (Pi.single i 1) =
      -(α i : ℝ) * Φℝ (L x) := by
    intro i
    have h2nd := TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_single
      (φ := φ) (y := L x) (fun j ↦ (hφ_smooth j).contDiffAt.of_le (by simp)) i
    have h1st := TauCeti.fderiv_prod_comp_eval_apply_single
      (φ := φ) (y := L x) (fun j ↦ (hφ_smooth j).differentiable (by simp) (L x j)) i
    have hΦ_prod : Φℝ (L x) = φ i (L x i) * ∏ j ∈ Finset.univ.erase i, φ j (L x j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ φ j (L x j)) (Finset.mem_univ i)).symm
    change fderiv ℝ (fderiv ℝ (fun z ↦ ∏ j, φ j (z j))) (L x) (Pi.single i 1) (Pi.single i 1) -
        x i * fderiv ℝ (fun z ↦ ∏ j, φ j (z j)) (L x) (Pi.single i 1) = _
    rw [h2nd, h1st, hΦ_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update φ i (deriv (φ i)) j (L x j))
        (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hprod_eq : ∀ f' : ℝ → ℝ,
        (∏ j ∈ Finset.univ.erase i, Function.update φ i f' j (L x j)) =
        ∏ j ∈ Finset.univ.erase i, φ j (L x j) := fun f' ↦
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod_eq, hprod_eq]
    have hLx : L x i = x i := rfl
    rw [hLx]
    linear_combination (∏ j ∈ Finset.univ.erase i, φ j (L x j)) * hφ_ode i
  have hG_ou : ouOperator G x = -((∑ i : Fin m, α i : ℕ) : ℝ) * G x := by
    change ouOperator G x = -((∑ i : Fin m, α i : ℕ) : ℝ) * Φℝ (L x)
    rw [ouOperator_apply, hG_lap, hG_drift, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul]
    simp [Finset.sum_neg_distrib]
  rw [hG_ou, h_eq]
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_natCast]

/-- The canonical Hilbert basis $\{\Phi_\alpha\}_{\alpha \in \mathbb{N}^m}$ of
$L^2(\mathbb{R}^m, d\gamma)$ consisting of normalized multivariate Hermite polynomials. -/
noncomputable def ouHermiteBasis (m : ℕ) :
    HilbertBasis (Fin m → ℕ) ℂ (Lp ℂ 2 (ouGaussianMeasure m)) :=
  let e := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have hmp_toLp : MeasurePreserving e
      (Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ))
      (ouGaussianMeasure m) :=
    ⟨e.measurable, map_pi_eq_stdGaussian⟩
  have hmp_ofLp : MeasurePreserving e.symm
      (ouGaussianMeasure m)
      (Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    refine ⟨e.symm.measurable, ?_⟩
    rw [← hmp_toLp.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp
  (TauCeti.gaussianHermitePiBasis ℂ (Fin m)).mapₗᵢ
    (Lp.compMeasurePreservingₗᵢEquiv ℂ hmp_ofLp hmp_toLp
      (Filter.Eventually.of_forall fun _ ↦ rfl))

/-- Pointwise representative formula for `ouHermiteBasis`: almost everywhere with respect to
`ouGaussianMeasure m`, the $\alpha$-th basis element is `ouHermitePoly α`. -/
theorem coeFn_ouHermiteBasis (m : ℕ) (α : Fin m → ℕ) :
    ⇑(ouHermiteBasis m α) =ᵐ[ouGaussianMeasure m] ouHermitePoly α := by
  rw [ouHermiteBasis, HilbertBasis.mapₗᵢ_apply]
  let e := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have hmp_toLp : MeasurePreserving e
      (Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ))
      (ouGaussianMeasure m) :=
    ⟨e.measurable, map_pi_eq_stdGaussian⟩
  have hmp_ofLp : MeasurePreserving e.symm
      (ouGaussianMeasure m)
      (Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    refine ⟨e.symm.measurable, ?_⟩
    rw [← hmp_toLp.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp
  have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp_ofLp hmp_toLp
    (Filter.Eventually.of_forall fun _ ↦ rfl) (TauCeti.gaussianHermitePiBasis ℂ (Fin m) α)
  have h2 := hmp_ofLp.quasiMeasurePreserving.ae_eq_comp
    (TauCeti.coeFn_gaussianHermitePiBasis ℂ (Fin m) α)
  refine h1.trans (h2.trans ?_)
  filter_upwards with x
  simp [ouHermitePoly_apply, e]

/-- Equality in $L^2(\mathbb{R}^m, d\gamma)$ between `ouHermiteBasis m α` and the $L^2$ class of
`ouHermitePoly α`. -/
theorem ouHermiteBasis_eq_toLp (m : ℕ) (α : Fin m → ℕ) :
    ouHermiteBasis m α =
      ((isInClassK_ouHermitePoly α).memLp_two_ouGaussianMeasure).toLp (ouHermitePoly α) := by
  apply Lp.ext
  exact (coeFn_ouHermiteBasis m α).trans
    ((isInClassK_ouHermitePoly α).memLp_two_ouGaussianMeasure).coeFn_toLp.symm

/-- Spectral action of the Ornstein–Uhlenbeck operator on the Hermite coefficients of any
$\varphi \in \mathscr{K}(\mathbb{R}^m)$:
$\langle \Phi_\alpha, \mathscr{L} \varphi \rangle_{L^2(d\gamma)} =
-|\alpha| \langle \Phi_\alpha, \varphi \rangle_{L^2(d\gamma)}$. -/
theorem ouHermiteBasis_repr_ouOperator {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hφ : IsInClassK φ) (α : Fin m → ℕ) :
    (ouHermiteBasis m).repr
        ((hφ.ouOperator.memLp_two_ouGaussianMeasure).toLp (ouOperator φ)) α =
      -((∑ j, α j : ℕ) : ℂ) *
        (ouHermiteBasis m).repr ((hφ.memLp_two_ouGaussianMeasure).toLp φ) α := by
  rw [(ouHermiteBasis m).repr_apply_apply, (ouHermiteBasis m).repr_apply_apply,
    ouHermiteBasis_eq_toLp m α,
    ← inner_ouOperator_eq_of_isInClassK (isInClassK_ouHermitePoly α) hφ]
  have heig : (((isInClassK_ouHermitePoly α).ouOperator.memLp_two_ouGaussianMeasure).toLp
      (ouOperator (ouHermitePoly α))) =
      (-((∑ j, α j : ℕ) : ℂ)) •
        ((isInClassK_ouHermitePoly α).memLp_two_ouGaussianMeasure).toLp (ouHermitePoly α) := by
    apply Lp.ext
    have hc1 :=
      ((isInClassK_ouHermitePoly α).ouOperator.memLp_two_ouGaussianMeasure).coeFn_toLp
    have hc2 := Lp.coeFn_smul (-((∑ j, α j : ℕ) : ℂ))
      (((isInClassK_ouHermitePoly α).memLp_two_ouGaussianMeasure).toLp (ouHermitePoly α))
    have hc3 := ((isInClassK_ouHermitePoly α).memLp_two_ouGaussianMeasure).coeFn_toLp
    filter_upwards [hc1, hc2, hc3] with x hx1 hx2 hx3
    rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul, ouOperator_ouHermitePoly]
  rw [heig, inner_smul_left]
  simp

/-- Invariance of the standard Gaussian measure $d\gamma$ under the Ornstein–Uhlenbeck operator
$\mathscr{L}$: for every $\varphi \in \mathscr{K}(\mathbb{R}^m)$,
$\int_{\mathbb{R}^m} \mathscr{L} \varphi(x) \, d\gamma(x) = 0$. -/
theorem integral_ouOperator_eq_zero {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hφ : IsInClassK φ) :
    ∫ x : EuclideanSpace ℝ (Fin m), ouOperator φ x ∂(ouGaussianMeasure m) = 0 := by
  have hrepr := ouHermiteBasis_repr_ouOperator hφ (0 : Fin m → ℕ)
  simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, neg_zero, zero_mul,
    (ouHermiteBasis m).repr_apply_apply, L2.inner_def] at hrepr
  have hae : (fun x ↦ ⟪(ouHermiteBasis m 0 : EuclideanSpace ℝ (Fin m) → ℂ) x,
      ((hφ.ouOperator.memLp_two_ouGaussianMeasure).toLp (ouOperator φ) :
        EuclideanSpace ℝ (Fin m) → ℂ) x⟫_ℂ) =ᵐ[ouGaussianMeasure m]
      ouOperator φ := by
    filter_upwards [coeFn_ouHermiteBasis m 0,
      hφ.ouOperator.memLp_two_ouGaussianMeasure.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, show ouHermitePoly (0 : Fin m → ℕ) x = 1 by simp [ouHermitePoly_apply],
      RCLike.inner_apply, map_one, mul_one]
  rwa [integral_congr_ae hae] at hrepr

/-! ### 3. Strongly Continuous Unitary Group $e^{it\mathscr{L}}$ and Cauchy Problem -/

private lemma norm_exp_neg_I_mul_natSum (m : ℕ) (t : ℝ) (α : Fin m → ℕ) :
    ‖Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ))‖ = 1 := by
  have harg : -Complex.I * (t : ℂ) * ((∑ j, α j : ℕ) : ℂ) =
      ((-t * (∑ j, α j : ℕ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- The Ornstein–Uhlenbeck unitary group $e^{it\mathscr{L}}$ on $L^2(\mathbb{R}^m, d\gamma)$,
constructed spectrally via the multivariate Hermite Hilbert basis `ouHermiteBasis m` as the
linear isometric equivalence multiplying the $\alpha$-th Hermite mode by $e^{-it|\alpha|}$. -/
noncomputable def ouUnitaryGroup (m : ℕ) (t : ℝ) :
    Lp ℂ 2 (ouGaussianMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (ouGaussianMeasure m) :=
  let d_pos : lp (fun _ : Fin m → ℕ ↦ ℂ) ∞ :=
    ⟨fun α ↦ Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ)),
      memℓp_infty ⟨1, by
        rintro _ ⟨α, rfl⟩
        exact (norm_exp_neg_I_mul_natSum m t α).le⟩⟩
  let d_neg : lp (fun _ : Fin m → ℕ ↦ ℂ) ∞ :=
    ⟨fun α ↦ Complex.exp (-Complex.I * (-t : ℝ) * ((∑ j, α j : ℕ) : ℂ)),
      memℓp_infty ⟨1, by
        rintro _ ⟨α, rfl⟩
        exact (norm_exp_neg_I_mul_natSum m (-t) α).le⟩⟩
  let E_diag : lp (fun _ : Fin m → ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Fin m → ℕ ↦ ℂ) 2 :=
    { toLinearEquiv := LinearEquiv.ofLinearMap
        (lp.diagonalCLM (p := 2) d_pos).toLinearMap
        (lp.diagonalCLM (p := 2) d_neg).toLinearMap
        (by
          ext c α
          change lp.diagonalCLM (p := 2) d_pos (lp.diagonalCLM (p := 2) d_neg c) α = c α
          rw [lp.diagonalCLM_apply, lp.diagonalCLM_apply, ← mul_assoc]
          have h1 : d_pos α * d_neg α = 1 := by
            change Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ)) *
              Complex.exp (-Complex.I * (-t : ℝ) * ((∑ j, α j : ℕ) : ℂ)) = 1
            rw [← Complex.exp_add]
            have h0 : -Complex.I * (t : ℂ) * ((∑ j, α j : ℕ) : ℂ) +
                -Complex.I * ((-t : ℝ) : ℂ) * ((∑ j, α j : ℕ) : ℂ) = 0 := by
              push_cast; ring
            rw [h0, Complex.exp_zero]
          rw [h1, one_mul])
        (by
          ext c α
          change lp.diagonalCLM (p := 2) d_neg (lp.diagonalCLM (p := 2) d_pos c) α = c α
          rw [lp.diagonalCLM_apply, lp.diagonalCLM_apply, ← mul_assoc]
          have h1 : d_neg α * d_pos α = 1 := by
            change Complex.exp (-Complex.I * (-t : ℝ) * ((∑ j, α j : ℕ) : ℂ)) *
              Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ)) = 1
            rw [← Complex.exp_add]
            have h0 : -Complex.I * ((-t : ℝ) : ℂ) * ((∑ j, α j : ℕ) : ℂ) +
                -Complex.I * (t : ℂ) * ((∑ j, α j : ℕ) : ℂ) = 0 := by
              push_cast; ring
            rw [h0, Complex.exp_zero]
          rw [h1, one_mul])
      norm_map' := by
        intro c
        have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
        congr 1
        refine tsum_congr fun α ↦ ?_
        change ‖lp.diagonalCLM (p := 2) d_pos c α‖ ^ (2 : ℝ≥0∞).toReal = _
        rw [lp.diagonalCLM_apply, norm_mul]
        have hd : ‖d_pos α‖ = 1 := norm_exp_neg_I_mul_natSum m t α
        rw [hd, one_mul] }
  (ouHermiteBasis m).repr.trans (E_diag.trans (ouHermiteBasis m).repr.symm)

/-- Spectral action of `ouUnitaryGroup` in Hermite coordinates:
$\langle \Phi_\alpha, e^{it\mathscr{L}} f \rangle_{L^2(d\gamma)} =
e^{-it|\alpha|} \langle \Phi_\alpha, f \rangle_{L^2(d\gamma)}$. -/
@[simp, grind =]
theorem ouHermiteBasis_repr_ouUnitaryGroup (m : ℕ) (t : ℝ)
    (f : Lp ℂ 2 (ouGaussianMeasure m)) (α : Fin m → ℕ) :
    (ouHermiteBasis m).repr (ouUnitaryGroup m t f) α =
      Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ)) * (ouHermiteBasis m).repr f α := by
  simp only [ouUnitaryGroup, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  change lp.diagonalCLM (p := 2) _ ((ouHermiteBasis m).repr f) α = _
  rw [lp.diagonalCLM_apply]

/-- Action of $e^{it\mathscr{L}}$ on the $\alpha$-th Hermite basis vector:
$e^{it\mathscr{L}} \Phi_\alpha = e^{-it|\alpha|} \Phi_\alpha$. -/
@[simp]
theorem ouUnitaryGroup_ouHermiteBasis (m : ℕ) (t : ℝ) (α : Fin m → ℕ) :
    ouUnitaryGroup m t (ouHermiteBasis m α) =
      Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ)) • ouHermiteBasis m α := by
  classical
  apply (ouHermiteBasis m).repr.injective
  ext β
  rw [ouHermiteBasis_repr_ouUnitaryGroup, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    (ouHermiteBasis m).repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with hβα
  · subst hβα; rfl
  · simp

/-- Norm preservation $\|e^{it\mathscr{L}} f\|_{L^2(d\gamma)} = \|f\|_{L^2(d\gamma)}$. -/
theorem norm_ouUnitaryGroup (m : ℕ) (t : ℝ) (f : Lp ℂ 2 (ouGaussianMeasure m)) :
    ‖ouUnitaryGroup m t f‖ = ‖f‖ :=
  (ouUnitaryGroup m t).norm_map f

/-- Identity at $t = 0$: $e^{i \cdot 0 \cdot \mathscr{L}} = I$. -/
@[simp]
theorem ouUnitaryGroup_zero (m : ℕ) :
    ouUnitaryGroup m 0 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (ouGaussianMeasure m)) := by
  apply LinearIsometryEquiv.ext
  intro f
  apply (ouHermiteBasis m).repr.injective
  ext α
  simp

/-- One-parameter group composition law:
$e^{i(t + s)\mathscr{L}} f = e^{it\mathscr{L}} (e^{is\mathscr{L}} f)$. -/
theorem ouUnitaryGroup_add (m : ℕ) (t s : ℝ) (f : Lp ℂ 2 (ouGaussianMeasure m)) :
    ouUnitaryGroup m (t + s) f = ouUnitaryGroup m t (ouUnitaryGroup m s f) := by
  apply (ouHermiteBasis m).repr.injective
  ext α
  simp only [ouHermiteBasis_repr_ouUnitaryGroup, Complex.ofReal_add, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Inverse law $(e^{it\mathscr{L}})^{-1} = e^{-it\mathscr{L}}$. -/
@[simp]
theorem ouUnitaryGroup_symm (m : ℕ) (t : ℝ) :
    (ouUnitaryGroup m t).symm = ouUnitaryGroup m (-t) := by
  apply LinearIsometryEquiv.ext
  intro f
  apply (ouHermiteBasis m).repr.injective
  ext α
  have hexp : Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ)) *
      Complex.exp (-Complex.I * (-t : ℝ) * ((∑ j, α j : ℕ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : -Complex.I * (t : ℂ) * ((∑ j, α j : ℕ) : ℂ) +
        -Complex.I * ((-t : ℝ) : ℂ) * ((∑ j, α j : ℕ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  have h_apply : (ouUnitaryGroup m t) ((ouUnitaryGroup m t).symm f) = f :=
    (ouUnitaryGroup m t).apply_symm_apply f
  calc (ouHermiteBasis m).repr ((ouUnitaryGroup m t).symm f) α
      = (Complex.exp (-Complex.I * (-t : ℝ) * ((∑ j, α j : ℕ) : ℂ)) *
          Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ))) *
            (ouHermiteBasis m).repr ((ouUnitaryGroup m t).symm f) α := by
          rw [mul_comm (Complex.exp (-Complex.I * (-t : ℝ) * ((∑ j, α j : ℕ) : ℂ))), hexp,
            one_mul]
    _ = Complex.exp (-Complex.I * (-t : ℝ) * ((∑ j, α j : ℕ) : ℂ)) *
          (Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ)) *
            (ouHermiteBasis m).repr ((ouUnitaryGroup m t).symm f) α) := by ring
    _ = Complex.exp (-Complex.I * (-t : ℝ) * ((∑ j, α j : ℕ) : ℂ)) *
          (ouHermiteBasis m).repr ((ouUnitaryGroup m t) ((ouUnitaryGroup m t).symm f)) α := by
          rw [ouHermiteBasis_repr_ouUnitaryGroup]
    _ = Complex.exp (-Complex.I * (-t : ℝ) * ((∑ j, α j : ℕ) : ℂ)) *
          (ouHermiteBasis m).repr f α := by rw [h_apply]
    _ = (ouHermiteBasis m).repr (ouUnitaryGroup m (-t) f) α :=
          (ouHermiteBasis_repr_ouUnitaryGroup m (-t) f α).symm

/-- $2\pi$-periodicity of the Ornstein–Uhlenbeck unitary group:
$e^{i(t + 2\pi)\mathscr{L}} = e^{it\mathscr{L}}$, and in particular
$e^{\pm 2\pi i \mathscr{L}} = I$. -/
theorem ouUnitaryGroup_periodic (m : ℕ) (t : ℝ) :
    ouUnitaryGroup m (t + 2 * Real.pi) = ouUnitaryGroup m t := by
  apply LinearIsometryEquiv.ext
  intro f
  apply (ouHermiteBasis m).repr.injective
  ext α
  simp only [ouHermiteBasis_repr_ouUnitaryGroup]
  congr 1
  have hsplit : -Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) * ((∑ j, α j : ℕ) : ℂ) =
      -Complex.I * (t : ℂ) * ((∑ j, α j : ℕ) : ℂ) +
        ((-(∑ j, α j : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Identity at $t = 2\pi$: $e^{2\pi i \mathscr{L}} = I$. -/
@[simp]
theorem ouUnitaryGroup_two_pi (m : ℕ) :
    ouUnitaryGroup m (2 * Real.pi) = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (ouGaussianMeasure m)) := by
  simpa using (ouUnitaryGroup_periodic m 0).trans (ouUnitaryGroup_zero m)

/-- Identity at $t = -2\pi$: $e^{-2\pi i \mathscr{L}} = I$. -/
@[simp]
theorem ouUnitaryGroup_neg_two_pi (m : ℕ) :
    ouUnitaryGroup m (-(2 * Real.pi)) =
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (ouGaussianMeasure m)) := by
  have h := ouUnitaryGroup_periodic m (-(2 * Real.pi))
  rw [neg_add_cancel, ouUnitaryGroup_zero] at h
  exact h.symm

/-- Parity reflection at $t = \pi$: for every $f \in L^2(\mathbb{R}^m, d\gamma)$,
$(e^{i\pi\mathscr{L}} f)(x) = f(-x)$ for $\gamma$-almost every $x \in \mathbb{R}^m$. -/
theorem coeFn_ouUnitaryGroup_pi (m : ℕ) (f : Lp ℂ 2 (ouGaussianMeasure m)) :
    ⇑(ouUnitaryGroup m Real.pi f) =ᵐ[ouGaussianMeasure m] fun x ↦ f (-x) := by
  let negLIE : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.neg ℝ
  have hmp_neg : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin m) ↦ -x)
      (ouGaussianMeasure m) (ouGaussianMeasure m) := by
    refine ⟨measurable_neg, ?_⟩
    exact stdGaussian_map negLIE
  let R : Lp ℂ 2 (ouGaussianMeasure m) →L[ℂ] Lp ℂ 2 (ouGaussianMeasure m) :=
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x : EuclideanSpace ℝ (Fin m) ↦ -x) hmp_neg
      ).toContinuousLinearMap
  let U_clm : Lp ℂ 2 (ouGaussianMeasure m) →L[ℂ] Lp ℂ 2 (ouGaussianMeasure m) :=
    (ouUnitaryGroup m Real.pi).toLinearIsometry.toContinuousLinearMap
  suffices hop : U_clm = R by
    have hfun : ouUnitaryGroup m Real.pi f =
        Lp.compMeasurePreserving (fun x : EuclideanSpace ℝ (Fin m) ↦ -x) hmp_neg f :=
      congrArg (fun T : Lp ℂ 2 (ouGaussianMeasure m) →L[ℂ] _ ↦ T f) hop
    rw [hfun]
    exact Lp.coeFn_compMeasurePreserving f hmp_neg
  refine HilbertBasis.ext_inner_apply (ouHermiteBasis m) (ouHermiteBasis m) fun α β ↦ ?_
  change ⟪ouHermiteBasis m α, ouUnitaryGroup m Real.pi (ouHermiteBasis m β)⟫_ℂ =
    ⟪ouHermiteBasis m α, R (ouHermiteBasis m β)⟫_ℂ
  have hR_basis : R (ouHermiteBasis m β) = (-1 : ℂ) ^ (∑ j, β j) • ouHermiteBasis m β := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (ouHermiteBasis m β) hmp_neg
    have h2 := hmp_neg.quasiMeasurePreserving.ae_eq_comp (coeFn_ouHermiteBasis m β)
    have h3 := Lp.coeFn_smul ((-1 : ℂ) ^ (∑ j, β j)) (ouHermiteBasis m β)
    have h4 := coeFn_ouHermiteBasis m β
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    change (Lp.compMeasurePreserving _ hmp_neg (ouHermiteBasis m β) : _ → ℂ) x = _
    rw [hx1, hx2, hx3, Pi.smul_apply, hx4, Function.comp_apply, ouHermitePoly_neg, smul_eq_mul]
  have hexp_pi : Complex.exp (-Complex.I * Real.pi * ((∑ j, β j : ℕ) : ℂ)) =
      (-1 : ℂ) ^ (∑ j, β j) := by
    have hpow : -Complex.I * (Real.pi : ℂ) * ((∑ j, β j : ℕ) : ℂ) =
        ((∑ j, β j : ℕ) : ℂ) * (-(Real.pi * Complex.I)) := by ring
    rw [hpow, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [ouUnitaryGroup_ouHermiteBasis, hexp_pi, hR_basis]

/-- Parity reflection at $t = -\pi$: for every $f \in L^2(\mathbb{R}^m, d\gamma)$,
$(e^{-i\pi\mathscr{L}} f)(x) = f(-x)$ for $\gamma$-almost every $x \in \mathbb{R}^m$. -/
theorem coeFn_ouUnitaryGroup_neg_pi (m : ℕ) (f : Lp ℂ 2 (ouGaussianMeasure m)) :
    ⇑(ouUnitaryGroup m (-Real.pi) f) =ᵐ[ouGaussianMeasure m] fun x ↦ f (-x) := by
  have hper := ouUnitaryGroup_periodic m (-Real.pi)
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hpi] at hper
  rw [← hper]
  exact coeFn_ouUnitaryGroup_pi m f

/-- Strong continuity of the Ornstein–Uhlenbeck unitary group: for every
$f \in L^2(\mathbb{R}^m, d\gamma)$, the orbit $t \mapsto e^{it\mathscr{L}} f$ is continuous on
$\mathbb{R}$. -/
theorem continuous_ouUnitaryGroup_apply (m : ℕ) (f : Lp ℂ 2 (ouGaussianMeasure m)) :
    Continuous fun t : ℝ ↦ ouUnitaryGroup m t f := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let c := (ouHermiteBasis m).repr f
  have hsum_c : Summable fun α : Fin m → ℕ ↦ 4 * ‖c α‖ ^ 2 :=
    ((lp.memℓp c).summable hp).mul_left 4 |>.congr fun α ↦ by norm_num
  let diffTerm : ℝ → (Fin m → ℕ) → ℝ := fun t α ↦
    ‖(Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ)) -
      Complex.exp (-Complex.I * t₀ * ((∑ j, α j : ℕ) : ℂ))) * c α‖ ^ 2
  have hcont_term : ∀ α : Fin m → ℕ,
      Tendsto (fun t : ℝ ↦ diffTerm t α) (𝓝 t₀) (𝓝 0) := by
    intro α
    have hc_cont : Continuous fun t : ℝ ↦ diffTerm t α := by
      dsimp [diffTerm]
      fun_prop
    have h0 : diffTerm t₀ α = 0 := by simp [diffTerm]
    rw [← h0]
    exact hc_cont.continuousAt
  have hbound : ∀ᶠ t : ℝ in 𝓝 t₀, ∀ α : Fin m → ℕ,
      ‖diffTerm t α‖ ≤ 4 * ‖c α‖ ^ 2 := by
    refine Filter.Eventually.of_forall fun t α ↦ ?_
    change |diffTerm t α| ≤ 4 * ‖c α‖ ^ 2
    rw [abs_of_nonneg (by dsimp [diffTerm]; positivity)]
    dsimp [diffTerm]
    rw [norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hn1 := norm_exp_neg_I_mul_natSum m t α
    have hn2 := norm_exp_neg_I_mul_natSum m t₀ α
    have htri : ‖Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ)) -
        Complex.exp (-Complex.I * t₀ * ((∑ j, α j : ℕ) : ℂ))‖ ≤ 2 := by
      calc ‖Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ)) -
              Complex.exp (-Complex.I * t₀ * ((∑ j, α j : ℕ) : ℂ))‖
          ≤ ‖Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ))‖ +
              ‖Complex.exp (-Complex.I * t₀ * ((∑ j, α j : ℕ) : ℂ))‖ := norm_sub_le _ _
        _ = 2 := by rw [hn1, hn2]; norm_num
    nlinarith [norm_nonneg (Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ)) -
      Complex.exp (-Complex.I * t₀ * ((∑ j, α j : ℕ) : ℂ)))]
  have htend := tendsto_tsum_of_dominated_convergence hsum_c hcont_term hbound
  rw [tsum_zero] at htend
  have hdist_sq : ∀ t : ℝ,
      dist (ouUnitaryGroup m t f) (ouUnitaryGroup m t₀ f) ^ 2 =
        ∑' α : Fin m → ℕ, diffTerm t α := by
    intro t
    rw [dist_eq_norm, ← (ouHermiteBasis m).repr.norm_map, map_sub]
    have hnorm := lp.norm_rpow_eq_tsum hp
      ((ouHermiteBasis m).repr (ouUnitaryGroup m t f) -
        (ouHermiteBasis m).repr (ouUnitaryGroup m t₀ f))
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [htwo, Real.rpow_two] at hnorm
    rw [hnorm]
    refine tsum_congr fun α ↦ ?_
    rw [Real.rpow_two]
    have hval : ((ouHermiteBasis m).repr (ouUnitaryGroup m t f) -
        (ouHermiteBasis m).repr (ouUnitaryGroup m t₀ f)) α =
        (Complex.exp (-Complex.I * t * ((∑ j, α j : ℕ) : ℂ)) -
          Complex.exp (-Complex.I * t₀ * ((∑ j, α j : ℕ) : ℂ))) * c α := by
      rw [lp.coeFn_sub, Pi.sub_apply, ouHermiteBasis_repr_ouUnitaryGroup,
        ouHermiteBasis_repr_ouUnitaryGroup, ← sub_mul]
    rw [hval]
  have hlt := htend.eventually (gt_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [hlt] with t ht
  rw [← hdist_sq t] at ht
  nlinarith [dist_nonneg (x := ouUnitaryGroup m t f) (y := ouUnitaryGroup m t₀ f)]

private lemma norm_cexp_neg_I_mul_sub_one_add_I_mul_le (x : ℝ) :
    ‖Complex.exp (-Complex.I * x) - 1 + Complex.I * x‖ ≤ 3 * |x| := by
  have hn : ‖Complex.exp (-Complex.I * x)‖ = 1 := by
    have harg : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  by_cases hx : |x| ≤ 1
  · have hz : ‖-Complex.I * (x : ℂ)‖ ≤ 1 := by
      simpa [Complex.norm_real] using hx
    have h1 := Complex.norm_exp_sub_one_sub_id_le hz
    have hrew : Complex.exp (-Complex.I * x) - 1 + Complex.I * x =
        Complex.exp (-Complex.I * x) - 1 - (-Complex.I * x) := by ring
    rw [hrew]
    calc ‖Complex.exp (-Complex.I * x) - 1 - (-Complex.I * x)‖
        ≤ ‖-Complex.I * (x : ℂ)‖ ^ 2 := h1
      _ = |x| ^ 2 := by simp [Complex.norm_real]
      _ ≤ 3 * |x| := by nlinarith [abs_nonneg x]
  · push Not at hx
    calc ‖Complex.exp (-Complex.I * x) - 1 + Complex.I * x‖
        ≤ ‖Complex.exp (-Complex.I * x) - 1‖ + ‖Complex.I * (x : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖Complex.exp (-Complex.I * x)‖ + ‖(1 : ℂ)‖) + |x| := by
          gcongr
          · exact norm_sub_le _ _
          · simp [Complex.norm_real]
      _ = 2 + |x| := by rw [hn, norm_one]; ring
      _ ≤ 3 * |x| := by linarith

/-- Strong $L^2(\mathbb{R}^m, d\gamma)$ differentiability of $t \mapsto e^{it\mathscr{L}} \varphi$
at $t = 0$ with infinitesimal generator $i\mathscr{L}$ for every
$\varphi \in \mathscr{K}(\mathbb{R}^m)$:
$\left.\frac{d}{dt}\right|_{t=0} e^{it\mathscr{L}} \varphi = i\mathscr{L}\varphi$ in
$L^2(\mathbb{R}^m, d\gamma)$. -/
theorem hasDerivAt_ouUnitaryGroup_zero {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hφ : IsInClassK φ) :
    HasDerivAt (fun t : ℝ ↦ ouUnitaryGroup m t ((hφ.memLp_two_ouGaussianMeasure).toLp φ))
      (Complex.I • (hφ.ouOperator.memLp_two_ouGaussianMeasure).toLp (ouOperator φ)) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  set f₀ := (hφ.memLp_two_ouGaussianMeasure).toLp φ
  set g₀ := (hφ.ouOperator.memLp_two_ouGaussianMeasure).toLp (ouOperator φ)
  let c := (ouHermiteBasis m).repr f₀
  let d := (ouHermiteBasis m).repr g₀
  have hd_eq : ∀ α : Fin m → ℕ, d α = -((∑ j, α j : ℕ) : ℂ) * c α :=
    fun α ↦ ouHermiteBasis_repr_ouOperator hφ α
  have hsum_d : Summable fun α : Fin m → ℕ ↦ 9 * ‖d α‖ ^ 2 :=
    ((lp.memℓp d).summable hp).mul_left 9 |>.congr fun α ↦ by norm_num
  let q : ℝ → (Fin m → ℕ) → ℝ := fun h α ↦
    if h = 0 then 0
    else
      ‖(Complex.exp (-Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) - 1 +
          Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) / h * c α‖ ^ 2
  have hq_tendsto : ∀ α : Fin m → ℕ, Tendsto (fun h : ℝ ↦ q h α) (𝓝 0) (𝓝 0) := by
    intro α
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set k : ℝ := ((∑ j, α j : ℕ) : ℝ)
    by_cases hk : k = 0
    · refine Filter.Eventually.of_forall fun h ↦ ?_
      have hnat : ∑ j, α j = 0 := Nat.cast_eq_zero.mp hk
      have hq0 : q h α = 0 := by
        dsimp [q]
        split_ifs
        · rfl
        · simp [hnat]
      simp [hq0, hδ]
    · have hk_pos : 0 < k := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hk)
      let η : ℝ := min (1 / k) (Real.sqrt δ / ((k ^ 2 + 1) * (‖c α‖ + 1)))
      have hη_pos : 0 < η := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη_pos] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      by_cases hh0 : h = 0
      · simp [q, hh0, hδ]
      · have hkh_le : |h * k| ≤ 1 := by
          rw [abs_mul, abs_of_pos hk_pos]
          have h1 : |h| < 1 / k := lt_of_lt_of_le hh (min_le_left _ _)
          exact ((lt_div_iff₀ hk_pos).mp h1).le
        have hz_le : ‖-Complex.I * (h : ℂ) * ((∑ j, α j : ℕ) : ℂ)‖ ≤ 1 := by
          have hk_cast : ((∑ j, α j : ℕ) : ℂ) = (k : ℂ) := by simp [k]
          rw [hk_cast]
          simpa [Complex.norm_real, mul_assoc] using hkh_le
        have hexp_le := Complex.norm_exp_sub_one_sub_id_le hz_le
        have hrew : Complex.exp (-Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) - 1 +
            Complex.I * h * ((∑ j, α j : ℕ) : ℂ) =
            Complex.exp (-Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) - 1 -
              (-Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) := by ring
        have hnum_le : ‖(Complex.exp (-Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) - 1 +
            Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) / h * c α‖ ≤ |h| * k ^ 2 * ‖c α‖ := by
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, hrew]
          have hsq : ‖-Complex.I * (h : ℂ) * ((∑ j, α j : ℕ) : ℂ)‖ ^ 2 = |h| ^ 2 * k ^ 2 := by
            have hk_cast : ((∑ j, α j : ℕ) : ℂ) = (k : ℂ) := by simp [k]
            rw [hk_cast]
            simp [Complex.norm_real, mul_pow, abs_of_pos hk_pos]
          have hdiv : ‖Complex.exp (-Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) - 1 -
              (-Complex.I * h * ((∑ j, α j : ℕ) : ℂ))‖ / |h| ≤ |h| * k ^ 2 := by
            rw [div_le_iff₀ (abs_pos.mpr hh0)]
            calc ‖Complex.exp (-Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) - 1 -
                  (-Complex.I * h * ((∑ j, α j : ℕ) : ℂ))‖
                ≤ |h| ^ 2 * k ^ 2 := hsq ▸ hexp_le
              _ = |h| * k ^ 2 * |h| := by ring
          exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
        have h2 : |h| < Real.sqrt δ / ((k ^ 2 + 1) * (‖c α‖ + 1)) :=
          lt_of_lt_of_le hh (min_le_right _ _)
        have hprod_lt : |h| * k ^ 2 * ‖c α‖ < Real.sqrt δ := by
          have hden_pos : 0 < (k ^ 2 + 1) * (‖c α‖ + 1) := by positivity
          have hmul := (lt_div_iff₀ hden_pos).mp h2
          have hle : k ^ 2 * ‖c α‖ ≤ (k ^ 2 + 1) * (‖c α‖ + 1) := by
            nlinarith [norm_nonneg (c α), sq_nonneg k]
          calc |h| * k ^ 2 * ‖c α‖
              = |h| * (k ^ 2 * ‖c α‖) := by ring
            _ ≤ |h| * ((k ^ 2 + 1) * (‖c α‖ + 1)) :=
                mul_le_mul_of_nonneg_left hle (abs_nonneg h)
            _ < Real.sqrt δ := hmul
        have hq_nn : 0 ≤ q h α := by
          dsimp [q]
          split_ifs
          · positivity
        rw [dist_zero_right, Real.norm_of_nonneg hq_nn]
        simp only [q, hh0, ↓reduceIte]
        have hnonneg_rhs : 0 ≤ |h| * k ^ 2 * ‖c α‖ := by positivity
        have hsq_le : ‖(Complex.exp (-Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) - 1 +
            Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) / h * c α‖ ^ 2 ≤
            (|h| * k ^ 2 * ‖c α‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnum_le 2
        have hsq_lt : (|h| * k ^ 2 * ‖c α‖) ^ 2 < δ := by
          calc (|h| * k ^ 2 * ‖c α‖) ^ 2
              < (Real.sqrt δ) ^ 2 := pow_lt_pow_left₀ hprod_lt hnonneg_rhs two_ne_zero
            _ = δ := Real.sq_sqrt hδ.le
        exact hsq_le.trans_lt hsq_lt
  have hq_bound : ∀ᶠ h : ℝ in 𝓝 0, ∀ α : Fin m → ℕ, ‖q h α‖ ≤ 9 * ‖d α‖ ^ 2 := by
    refine Filter.Eventually.of_forall fun h α ↦ ?_
    have hq_nn : 0 ≤ q h α := by
      dsimp [q]
      split_ifs
      · positivity
      · positivity
    rw [Real.norm_of_nonneg hq_nn]
    dsimp [q]
    split_ifs with hh
    · positivity
    · set kℝ : ℝ := ((∑ j, α j : ℕ) : ℝ)
      have hx := norm_cexp_neg_I_mul_sub_one_add_I_mul_le (h * kℝ)
      have harg : -Complex.I * (h : ℂ) * ((∑ j, α j : ℕ) : ℂ) =
          -Complex.I * ((h * kℝ : ℝ) : ℂ) := by dsimp [kℝ]; push_cast; ring
      have harg2 : Complex.I * (h : ℂ) * ((∑ j, α j : ℕ) : ℂ) =
          Complex.I * ((h * kℝ : ℝ) : ℂ) := by dsimp [kℝ]; push_cast; ring
      rw [harg, harg2]
      have hdiv : ‖(Complex.exp (-Complex.I * ((h * kℝ : ℝ) : ℂ)) - 1 +
          Complex.I * ((h * kℝ : ℝ) : ℂ)) / h * c α‖ ≤ 3 * ‖d α‖ := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, hd_eq α, norm_mul,
          norm_neg, Complex.norm_natCast]
        have h1 : ‖Complex.exp (-Complex.I * ((h * kℝ : ℝ) : ℂ)) - 1 +
            Complex.I * ((h * kℝ : ℝ) : ℂ)‖ / |h| ≤ 3 * kℝ := by
          rw [div_le_iff₀ (abs_pos.mpr hh)]
          have hk_nonneg : 0 ≤ kℝ := Nat.cast_nonneg _
          calc ‖Complex.exp (-Complex.I * ((h * kℝ : ℝ) : ℂ)) - 1 +
                Complex.I * ((h * kℝ : ℝ) : ℂ)‖
              ≤ 3 * |h * kℝ| := hx
            _ = 3 * kℝ * |h| := by
                rw [abs_mul, abs_of_nonneg hk_nonneg]; ring
        calc (‖Complex.exp (-Complex.I * ((h * kℝ : ℝ) : ℂ)) - 1 +
              Complex.I * ((h * kℝ : ℝ) : ℂ)‖ / |h|) * ‖c α‖
            ≤ (3 * kℝ) * ‖c α‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = 3 * (kℝ * ‖c α‖) := by ring
      calc ‖(Complex.exp (-Complex.I * ((h * kℝ : ℝ) : ℂ)) - 1 +
            Complex.I * ((h * kℝ : ℝ) : ℂ)) / h * c α‖ ^ 2
          ≤ (3 * ‖d α‖) ^ 2 := by gcongr
        _ = 9 * ‖d α‖ ^ 2 := by ring
  have htend := tendsto_tsum_of_dominated_convergence hsum_d hq_tendsto hq_bound
  rw [tsum_zero] at htend
  filter_upwards [htend.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with h hh
  simp only [zero_add, ouUnitaryGroup_zero, LinearIsometryEquiv.coe_refl, id_eq, Real.norm_eq_abs]
  by_cases hh0 : h = 0
  · subst hh0
    simp
  · have hnorm_sq :
        ‖ouUnitaryGroup m h f₀ - f₀ - h • (Complex.I • g₀)‖ ^ 2 =
          |h| ^ 2 * ∑' α : Fin m → ℕ, q h α := by
      rw [← (ouHermiteBasis m).repr.norm_map]
      have htsum := lp.norm_rpow_eq_tsum hp
        ((ouHermiteBasis m).repr (ouUnitaryGroup m h f₀ - f₀ - h • (Complex.I • g₀)))
      have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [htwo, Real.rpow_two] at htsum
      rw [htsum, ← tsum_mul_left]
      refine tsum_congr fun α ↦ ?_
      rw [Real.rpow_two]
      have hcoord : ((ouHermiteBasis m).repr
          (ouUnitaryGroup m h f₀ - f₀ - h • (Complex.I • g₀))) α =
          (Complex.exp (-Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) - 1 +
            Complex.I * h * ((∑ j, α j : ℕ) : ℂ)) * c α := by
        have hsmul_real : h • (Complex.I • g₀) = ((h : ℂ) * Complex.I) • g₀ := by
          change (h : ℂ) • (Complex.I • g₀) = _
          rw [mul_smul]
        rw [hsmul_real, map_sub, map_sub, map_smul]
        simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          ouHermiteBasis_repr_ouUnitaryGroup, c, d, hd_eq α]
        ring
      rw [hcoord]
      simp only [q, hh0, ↓reduceIte, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
      have habs_ne : |h| ≠ 0 := abs_ne_zero.mpr hh0
      field_simp [habs_ne]
    have hmul_le : |h| ^ 2 * (∑' α : Fin m → ℕ, q h α) ≤ (ε * |h|) ^ 2 := by
      calc |h| ^ 2 * (∑' α : Fin m → ℕ, q h α)
          ≤ |h| ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_left hh.le (sq_nonneg _)
        _ = (ε * |h|) ^ 2 := by ring
    rw [← hnorm_sq] at hmul_le
    exact le_of_sq_le_sq hmul_le (by positivity)

/-- Strong $L^2(\mathbb{R}^m, d\gamma)$ PDE evolution equation for
$u(t) = e^{it\mathscr{L}} \varphi$ at every $t \in \mathbb{R}$ when
$\varphi \in \mathscr{K}(\mathbb{R}^m)$:
$\partial_t u(t) = i \, e^{it\mathscr{L}} (\mathscr{L} \varphi)$. -/
theorem hasDerivAt_ouUnitaryGroup {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hφ : IsInClassK φ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ouUnitaryGroup m s ((hφ.memLp_two_ouGaussianMeasure).toLp φ))
      (Complex.I • ouUnitaryGroup m t
        ((hφ.ouOperator.memLp_two_ouGaussianMeasure).toLp (ouOperator φ))) t := by
  have h0 := hasDerivAt_ouUnitaryGroup_zero hφ
  let f₀ := (hφ.memLp_two_ouGaussianMeasure).toLp φ
  let g₀ := Complex.I • (hφ.ouOperator.memLp_two_ouGaussianMeasure).toLp (ouOperator φ)
  have hshift : HasDerivAt (fun s : ℝ ↦ s + (-t)) 1 t := by
    simpa using (hasDerivAt_id t).add_const (-t)
  have h0_fderiv : HasFDerivAt (fun r : ℝ ↦ ouUnitaryGroup m r f₀)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g₀) (t + (-t)) := by
    rw [add_neg_cancel]
    exact h0.hasFDerivAt
  have h0_shift : HasDerivAt (fun s : ℝ ↦ ouUnitaryGroup m (s + (-t)) f₀) g₀ t := by
    simpa [Function.comp_def] using (h0_fderiv.comp_hasDerivAt t hshift)
  let U_t : Lp ℂ 2 (ouGaussianMeasure m) →L[ℂ] Lp ℂ 2 (ouGaussianMeasure m) :=
    (ouUnitaryGroup m t).toLinearIsometry.toContinuousLinearMap
  have hcomp := (U_t.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h0_shift
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    dsimp only [Function.comp_def, U_t, f₀]
    change ouUnitaryGroup m s _ = ouUnitaryGroup m t (ouUnitaryGroup m (s + (-t)) _)
    rw [← ouUnitaryGroup_add]
    ring_nf
  · simp [U_t, g₀]

/-- Uniqueness of solutions $u : \mathbb{R} \to L^2(\mathbb{R}^m, d\gamma)$ to the homogeneous
Ornstein–Uhlenbeck Schrödinger Cauchy problem in Hermite coordinates: if for every multi-index
$\alpha \in \mathbb{N}^m$, the coordinate
$t \mapsto \langle \Phi_\alpha, u(t) \rangle_{L^2(d\gamma)}$ satisfies
$\frac{d}{dt} c_\alpha(t) = -i |\alpha| c_\alpha(t)$ on an open interval $I$ containing $0$ with
$u(0) = f$, then $u(t) = e^{it\mathscr{L}} f$ for every $t \in I$. -/
theorem eq_ouUnitaryGroup_of_repr_ode {m : ℕ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (h0I : (0 : ℝ) ∈ I)
    {u : ℝ → Lp ℂ 2 (ouGaussianMeasure m)} {f : Lp ℂ 2 (ouGaussianMeasure m)}
    (hu0 : u 0 = f)
    (hode : ∀ (α : Fin m → ℕ), ∀ t ∈ I,
      HasDerivAt (fun s : ℝ ↦ (ouHermiteBasis m).repr (u s) α)
        (-Complex.I * ((∑ j, α j : ℕ) : ℂ) * (ouHermiteBasis m).repr (u t) α) t) :
    ∀ t ∈ I, u t = ouUnitaryGroup m t f := by
  intro t ht
  apply (ouHermiteBasis m).repr.injective
  ext α
  rw [ouHermiteBasis_repr_ouUnitaryGroup]
  set k : ℂ := ((∑ j, α j : ℕ) : ℂ)
  let g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * s * k) * (ouHermiteBasis m).repr (u s) α
  have hg_deriv : ∀ s ∈ I, HasDerivAt g 0 s := by
    intro s hs
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * r * k))
        (Complex.I * k * Complex.exp (Complex.I * s * k)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * (r : ℂ) * k) (Complex.I * k) s := by
        simpa [mul_assoc, mul_comm k] using
          ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul_const k
      simpa only [Function.comp_def, mul_comm (Complex.exp _)] using
        (Complex.hasDerivAt_exp (Complex.I * s * k)).comp s hlin
    exact (hexp.mul (hode α s hs)).congr_deriv (by ring)
  have hg_const : g t = g 0 :=
    hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
      (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hg_deriv s hs).deriv)
      ht h0I
  have hg0 : g 0 = (ouHermiteBasis m).repr f α := by
    simp [g, hu0]
  rw [hg0] at hg_const
  calc (ouHermiteBasis m).repr (u t) α
      = Complex.exp (-Complex.I * t * k) * g t := by
          simp only [g, ← mul_assoc, ← Complex.exp_add]
          have h0 : -Complex.I * (t : ℂ) * k + Complex.I * (t : ℂ) * k = 0 := by ring
          rw [h0, Complex.exp_zero, one_mul]
    _ = Complex.exp (-Complex.I * t * k) * (ouHermiteBasis m).repr f α := by rw [hg_const]

end Papers.arxiv_2509_23466
