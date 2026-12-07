module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Chen, Wei Guo, Qi Tang, Xinghui
   Zhong, "Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic Neural Networks",
   arXiv:2508.11911v2, https://arxiv.org/abs/2508.11911, DOI: https://doi.org/10.1137/25m1791238.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.SymplecticMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.Gradient

/-!
# Periodic Cubic Nonlinear Schrödinger Benchmark and Repaired Discrete Hamiltonian

Formalization of Section 5 Example 5.3 (lines 1813–1968) of Yongsheng Chen, Wei Guo,
Qi Tang, and Xinghui Zhong, *Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic
Neural Networks* (`arXiv:2508.11911v2`, `ex_article.tex`) under
standard Lean axioms.

## Main declarations

- **Continuous focusing cubic NLS**: `Papers.arxiv_2508_11911.schrodingerInitProfile`,
  `Papers.arxiv_2508_11911.norm_schrodingerInitProfile`,
  `Papers.arxiv_2508_11911.schrodingerContinuousHamiltonian`,
  `Papers.arxiv_2508_11911.repairedSchrodingerContinuousHamiltonian`,
  `Papers.arxiv_2508_11911.hasDerivAt_repairedSchrodingerContinuousHamiltonian_zero`,
  `Papers.arxiv_2508_11911.repairedSchrodingerContinuousHamiltonian_conserved`,
  `Papers.arxiv_2508_11911.not_const_schrodingerContinuousHamiltonian_focusing`,
  `Papers.arxiv_2508_11911.schrodinger_complex_iff_canonical`,
  `Papers.arxiv_2508_11911.monochromaticWave_solves_schrodinger`.
- **Periodic finite-difference Laplacian & cubic nonlinearity**:
  `Papers.arxiv_2508_11911.periodicNext`, `Papers.arxiv_2508_11911.periodicPrev`,
  `Papers.arxiv_2508_11911.periodicShiftPerm`,
  `Papers.arxiv_2508_11911.periodicLaplacianMatrix`,
  `Papers.arxiv_2508_11911.periodicLaplacianMatrix_apply_of_three_le`,
  `Papers.arxiv_2508_11911.isSymm_periodicLaplacianMatrix`,
  `Papers.arxiv_2508_11911.dotProduct_periodicLaplacianMatrix_mulVec`,
  `Papers.arxiv_2508_11911.dotProduct_periodicLaplacianMatrix_mulVec_nonpos`,
  `Papers.arxiv_2508_11911.schrodingerCubicG`.
- **Printed vs. repaired discrete NLS Hamiltonian & discrete mass conservation**:
  `Papers.arxiv_2508_11911.printedSchrodingerDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.not_printedSchrodingerDiscreteHamiltonian_generates_ode`,
  `Papers.arxiv_2508_11911.repairedSchrodingerMatrixL`,
  `Papers.arxiv_2508_11911.repairedSchrodingerDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.repairedSchrodingerDiscreteHamiltonian_quadratic_eq`,
  `Papers.arxiv_2508_11911.gradient_repairedSchrodingerDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.poissonMatrix_gradient_repairedSchrodingerDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.discreteSchrodingerMass`,
  `Papers.arxiv_2508_11911.inner_gradient_discreteSchrodingerMass_ode`,
  `Papers.arxiv_2508_11911.poissonBracket_discreteSchrodingerMass_repairedSchrodinger`,
  `Papers.arxiv_2508_11911.discreteSchrodingerMass_conserved`.

## Source correspondence

- Lines 1813–1865: `Papers.arxiv_2508_11911.schrodingerInitProfile`,
  `Papers.arxiv_2508_11911.schrodingerContinuousHamiltonian`,
  `Papers.arxiv_2508_11911.repairedSchrodingerContinuousHamiltonian`,
  `Papers.arxiv_2508_11911.schrodinger_complex_iff_canonical`,
  `Papers.arxiv_2508_11911.periodicLaplacianMatrix`,
  `Papers.arxiv_2508_11911.schrodingerCubicG`,
  `Papers.arxiv_2508_11911.printedSchrodingerDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.repairedSchrodingerDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.discreteSchrodingerMass`.

## Formalization Notes

- **Initial profile phase singularity (line 1824)**: The printed initial condition writes
  `exp(i c (x - x₀) / x)`, which is singular at `x = 0` when `c ≠ 0` and `x₀ ≠ 0`. Accordingly,
  `Papers.arxiv_2508_11911.norm_schrodingerInitProfile` requires `hx : x ≠ 0` rather than
  evaluating at `x = 0` via totalized division.
- **Printed continuous and discrete NLS Hamiltonians (lines 1837–1865)**:
  At line 1837, `H_cont` writes `∫ ((q_x^2 + p_x^2) + (ε / 2)(q^2 + p^2)^2) dx`, which omits
  the overall `1 / 2` factor and gives the kinetic gradient term a `+` sign rather than the
  canonical focusing NLS Hamiltonian `∫ (-(1 / 2)(q_x^2 + p_x^2) + (ε / 4)(q^2 + p^2)^2) dx`.
  Consequently, even nonzero scalar multiples of `H_cont` fail to be conserved along periodic
  solutions of `(5.21)`
  (`Papers.arxiv_2508_11911.not_const_schrodingerContinuousHamiltonian_focusing`),
  whereas `Papers.arxiv_2508_11911.repairedSchrodingerContinuousHamiltonian` is conserved
  (`Papers.arxiv_2508_11911.repairedSchrodingerContinuousHamiltonian_conserved`).
  In the discrete setting (lines 1842–1865), `g(z)` omits the coupling parameter `ε`
  multiplying `(q_i^2 + p_i^2)` (captured via `ε • schrodingerCubicG z` matching lines
  1831–1832), and `(5.26)` writes quartic differences `(q_{i-1} q_i - q_i^2)^2`, omits `-1 / 2`,
  replaces `(ε / 4)(p_i^2 + q_i^2)^2` by `(ε / 4)(p_i^2 + q_i^2)`, and multiplies by `Δx`
  (refuted in `Papers.arxiv_2508_11911.not_printedSchrodingerDiscreteHamiltonian_generates_ode`
  and repaired in `Papers.arxiv_2508_11911.repairedSchrodingerDiscreteHamiltonian`).
-/

public section

namespace Papers.arxiv_2508_11911

open Dynamics Filter Function InnerProductSpace Matrix MeasureTheory Metric Set
open scoped Gradient Interval RealInnerProductSpace Topology

/-! ### One-dimensional periodic cubic nonlinear Schrödinger equation -/

section NonlinearSchrodinger
private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply]; simp [dotProduct, Matrix.toLpLin_apply, mul_comm]
private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = ⟪Matrix.toEuclideanLin A u, v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct, real_inner_comm v (Matrix.toEuclideanLin A u),
    inner_toEuclideanLin_eq_dotProduct, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
    hA.eq]
private lemma hasGradientAt_quadraticForm_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ (1 / 2) * ⟪y, Matrix.toEuclideanLin A y⟫_ℝ)
      (Matrix.toEuclideanLin A x) x := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_id x).inner ℝ L.hasFDerivAt).const_mul (1 / 2)).congr_fderiv ?_
  ext v
  have hsym : ⟪x, L v⟫_ℝ = ⟪Matrix.toEuclideanLin A x, v⟫_ℝ := inner_toEuclideanLin_symm hA x v
  have hcomm : ⟪v, L x⟫_ℝ = ⟪Matrix.toEuclideanLin A x, v⟫_ℝ := real_inner_comm (L x) v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_eq_mul, toDual_apply_apply]
  linarith
/-- Solitary-wave initial profile `(√2 / cosh(x - x₀)) exp(i c (x - x₀) / x)`. -/
noncomputable def schrodingerInitProfile (c x₀ x : ℝ) : ℂ :=
  ((Real.sqrt 2 / Real.cosh (x - x₀) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((c * (x - x₀) / x : ℝ) : ℂ))
theorem schrodingerInitProfile_def (c x₀ x : ℝ) :
    schrodingerInitProfile c x₀ x = ((Real.sqrt 2 / Real.cosh (x - x₀) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((c * (x - x₀) / x : ℝ) : ℂ)) := by rfl
/-- Modulus envelope `‖schrodingerInitProfile c x₀ x‖ = √2 / cosh(x - x₀)` on `x ≠ 0`. -/
theorem norm_schrodingerInitProfile (c x₀ x : ℝ) (hx : x ≠ 0) :
    ‖schrodingerInitProfile c x₀ x‖ = Real.sqrt 2 / Real.cosh (x - x₀) := by
  have _ := hx
  rw [schrodingerInitProfile_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (Real.sqrt_nonneg 2) (Real.cosh_pos (x - x₀)).le)]
/-- Printed continuous functional `∫_0^L ((q_x^2 + p_x^2) + (ε / 2) (q^2 + p^2)^2) dx`. -/
noncomputable def schrodingerContinuousHamiltonian (L ε : ℝ) (q p : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (deriv q x ^ 2 + deriv p x ^ 2 + (ε / 2) * (q x ^ 2 + p x ^ 2) ^ 2)
theorem schrodingerContinuousHamiltonian_def (L ε : ℝ) (q p : ℝ → ℝ) :
    schrodingerContinuousHamiltonian L ε q p =
      ∫ x in (0 : ℝ)..L,
        (deriv q x ^ 2 + deriv p x ^ 2 + (ε / 2) * (q x ^ 2 + p x ^ 2) ^ 2) := by rfl
/-- **Repaired continuous canonical focusing cubic NLS Hamiltonian**
`∫_0^L (-(1 / 2) (q_x^2 + p_x^2) + (ε / 4) (q^2 + p^2)^2) dx`. -/
noncomputable def repairedSchrodingerContinuousHamiltonian (L ε : ℝ) (q p : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    (-(1 / 2) * (deriv q x ^ 2 + deriv p x ^ 2) + (ε / 4) * (q x ^ 2 + p x ^ 2) ^ 2)
theorem repairedSchrodingerContinuousHamiltonian_def (L ε : ℝ) (q p : ℝ → ℝ) :
    repairedSchrodingerContinuousHamiltonian L ε q p =
      ∫ x in (0 : ℝ)..L,
        (-(1 / 2) * (deriv q x ^ 2 + deriv p x ^ 2) + (ε / 4) * (q x ^ 2 + p x ^ 2) ^ 2) := by rfl
private lemma hasDerivAt_ofReal_add_I_mul {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun τ ↦ (f τ : ℂ) + Complex.I * (g τ : ℂ))
      (Complex.ofReal f' + Complex.I * Complex.ofReal g') s :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hf : HasDerivAt (fun τ ↦ (f τ : ℂ)) _ s).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hg :
      HasDerivAt (fun τ ↦ (g τ : ℂ)) _ s).const_mul Complex.I)
/-- **Canonical real-imaginary decomposition of focusing cubic NLS**: for real `q, p : ℝ → ℝ → ℝ`
differentiable in `t` at `(x, t)` and twice differentiable in `x` at `(x, t)` (with first spatial
derivatives existing near `x`), `u = p + i q` satisfies `i u_t = -u_{xx} - ε ‖u‖^2 u` at `(x, t)`
iff `q_t = p_{xx} + ε (q^2 + p^2) p` and `p_t = -q_{xx} - ε (q^2 + p^2) q` at `(x, t)`. -/
theorem schrodinger_complex_iff_canonical {q p : ℝ → ℝ → ℝ} {ε x t : ℝ}
    (hq_t : DifferentiableAt ℝ (q x) t) (hp_t : DifferentiableAt ℝ (p x) t)
    (hq_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y' ↦ q y' t) y)
    (hp_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y' ↦ p y' t) y)
    (hq_xx : DifferentiableAt ℝ (fun y ↦ deriv (fun y' ↦ q y' t) y) x)
    (hp_xx : DifferentiableAt ℝ (fun y ↦ deriv (fun y' ↦ p y' t) y) x) :
    Complex.I * deriv (fun s ↦ (p x s : ℂ) + Complex.I * (q x s : ℂ)) t =
        -deriv (fun y ↦ deriv (fun y' ↦ (p y' t : ℂ) + Complex.I * (q y' t : ℂ)) y) x -
          (ε : ℂ) * ((‖(p x t : ℂ) + Complex.I * (q x t : ℂ)‖ ^ 2 : ℝ) : ℂ) *
            ((p x t : ℂ) + Complex.I * (q x t : ℂ)) ↔
      deriv (q x) t =
          deriv (fun y ↦ deriv (fun y' ↦ p y' t) y) x + ε * (q x t ^ 2 + p x t ^ 2) * p x t ∧
        deriv (p x) t =
          -deriv (fun y ↦ deriv (fun y' ↦ q y' t) y) x - ε * (q x t ^ 2 + p x t ^ 2) * q x t := by
  have hut := (hasDerivAt_ofReal_add_I_mul hp_t.hasDerivAt hq_t.hasDerivAt).deriv
  have hux_ev : (fun y ↦ deriv (fun y' ↦ (p y' t : ℂ) + Complex.I * (q y' t : ℂ)) y) =ᶠ[𝓝 x]
      fun y ↦ Complex.ofReal (deriv (fun y' ↦ p y' t) y) +
        Complex.I * Complex.ofReal (deriv (fun y' ↦ q y' t) y) := by
    filter_upwards [hp_x, hq_x] with y hpy hqy
    exact (hasDerivAt_ofReal_add_I_mul hpy.hasDerivAt hqy.hasDerivAt).deriv
  have huxx :=
    ((hasDerivAt_ofReal_add_I_mul hp_xx.hasDerivAt hq_xx.hasDerivAt).congr_of_eventuallyEq
      hux_ev).deriv
  have hnorm : ‖(p x t : ℂ) + Complex.I * (q x t : ℂ)‖ ^ 2 = p x t ^ 2 + q x t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [hut, huxx, hnorm, Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hq_eq, hp_eq⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Intended-domain witness: `p(x, t) = cos(k x - (k^2 - ε) t)` and
`q(x, t) = sin(k x - (k^2 - ε) t)` satisfy `q^2 + p^2 = 1` and solve focusing cubic NLS. -/
theorem monochromaticWave_solves_schrodinger (k ε x t : ℝ) :
    let θ : ℝ → ℝ → ℝ := fun y s ↦ k * y - (k ^ 2 - ε) * s
    let p : ℝ → ℝ → ℝ := fun y s ↦ Real.cos (θ y s)
    let q : ℝ → ℝ → ℝ := fun y s ↦ Real.sin (θ y s)
    q x t ^ 2 + p x t ^ 2 = 1 ∧
      (deriv (q x) t =
          deriv (fun y ↦ deriv (fun y' ↦ p y' t) y) x + ε * (q x t ^ 2 + p x t ^ 2) * p x t ∧
        deriv (p x) t =
          -deriv (fun y ↦ deriv (fun y' ↦ q y' t) y) x - ε * (q x t ^ 2 + p x t ^ 2) * q x t) ∧
      Complex.I * deriv (fun s ↦ (p x s : ℂ) + Complex.I * (q x s : ℂ)) t =
        -deriv (fun y ↦ deriv (fun y' ↦ (p y' t : ℂ) + Complex.I * (q y' t : ℂ)) y) x -
          (ε : ℂ) * ((‖(p x t : ℂ) + Complex.I * (q x t : ℂ)‖ ^ 2 : ℝ) : ℂ) *
            ((p x t : ℂ) + Complex.I * (q x t : ℂ)) := by
  intro θ p q
  have hθ_t : ∀ s, HasDerivAt (θ x) (-(k ^ 2 - ε)) s := fun s ↦
    ((hasDerivAt_const s (k * x)).fun_sub
      ((hasDerivAt_id' s).const_mul (k ^ 2 - ε))).congr_deriv (by ring)
  have hθ_x : ∀ y, HasDerivAt (fun y' ↦ θ y' t) k y := fun y ↦
    (((hasDerivAt_id' y).const_mul k).congr_deriv (mul_one k)).sub_const ((k ^ 2 - ε) * t)
  have hqt := ((hθ_t t).sin).congr_deriv
    (show Real.cos (θ x t) * -(k ^ 2 - ε) = -Real.cos (θ x t) * (k ^ 2 - ε) by ring)
  have hpt := ((hθ_t t).cos).congr_deriv
    (show -Real.sin (θ x t) * -(k ^ 2 - ε) = Real.sin (θ x t) * (k ^ 2 - ε) by ring)
  have hpx1 : ∀ y, HasDerivAt (fun y' ↦ p y' t) (-k * Real.sin (θ y t)) y :=
    fun y ↦ ((hθ_x y).cos).congr_deriv (by ring)
  have hqx1 : ∀ y, HasDerivAt (fun y' ↦ q y' t) (k * Real.cos (θ y t)) y :=
    fun y ↦ ((hθ_x y).sin).congr_deriv (by ring)
  have hpx2 : HasDerivAt (fun y ↦ deriv (fun y' ↦ p y' t) y) (-k ^ 2 * Real.cos (θ x t)) x := by
    rw [funext fun y ↦ (hpx1 y).deriv]; exact (((hθ_x x).sin).const_mul (-k)).congr_deriv (by ring)
  have hqx2 : HasDerivAt (fun y ↦ deriv (fun y' ↦ q y' t) y) (-k ^ 2 * Real.sin (θ x t)) x := by
    rw [funext fun y ↦ (hqx1 y).deriv]; exact (((hθ_x x).cos).const_mul k).congr_deriv (by ring)
  have hmod : q x t ^ 2 + p x t ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ x t)
  have hcan : deriv (q x) t =
        deriv (fun y ↦ deriv (fun y' ↦ p y' t) y) x + ε * (q x t ^ 2 + p x t ^ 2) * p x t ∧
      deriv (p x) t =
        -deriv (fun y ↦ deriv (fun y' ↦ q y' t) y) x - ε * (q x t ^ 2 + p x t ^ 2) * q x t := by
    rw [hqt.deriv, hpt.deriv, hpx2.deriv, hqx2.deriv, hmod]
    dsimp only [p, q]; exact ⟨by ring, by ring⟩
  exact ⟨hmod, hcan, (schrodinger_complex_iff_canonical hqt.differentiableAt hpt.differentiableAt
    (Eventually.of_forall fun y ↦ (hqx1 y).differentiableAt)
    (Eventually.of_forall fun y ↦ (hpx1 y).differentiableAt)
    hqx2.differentiableAt hpx2.differentiableAt).mpr hcan⟩
/-- **Exact time-derivative vanishing of the repaired continuous focusing cubic NLS Hamiltonian**
along any `C²` `L`-periodic solution `(q, p)` of `(5.21)`. -/
theorem hasDerivAt_repairedSchrodingerContinuousHamiltonian_zero {L ε : ℝ} (hL : 0 ≤ L)
    {q p : ℝ → ℝ → ℝ} (hq : ContDiff ℝ 2 (Function.uncurry q))
    (hp : ContDiff ℝ 2 (Function.uncurry p))
    (hpde : ∀ x ∈ Icc (0 : ℝ) L, ∀ t : ℝ,
      deriv (q x) t = deriv (fun y ↦ deriv (fun z ↦ p z t) y) x +
          ε * (q x t ^ 2 + p x t ^ 2) * p x t ∧
        deriv (p x) t = -deriv (fun y ↦ deriv (fun z ↦ q z t) y) x -
          ε * (q x t ^ 2 + p x t ^ 2) * q x t)
    (hper : ∀ x t : ℝ, q (x + L) t = q x t ∧ p (x + L) t = p x t) (t : ℝ) :
    HasDerivAt
      (fun s ↦ repairedSchrodingerContinuousHamiltonian L ε
        (fun x ↦ q x s) (fun x ↦ p x s)) 0 t := by
  set Q : ℝ × ℝ → ℝ := Function.uncurry q
  set P : ℝ × ℝ → ℝ := Function.uncurry p
  let ex : ℝ × ℝ := (1, 0); let et : ℝ × ℝ := (0, 1)
  have hdQ : Differentiable ℝ Q := hq.differentiable (by decide)
  have hdP : Differentiable ℝ P := hp.differentiable (by decide)
  have hDQ_c1 : ContDiff ℝ 1 (fderiv ℝ Q) := hq.fderiv_right (m := 1) (by norm_num)
  have hDP_c1 : ContDiff ℝ 1 (fderiv ℝ P) := hp.fderiv_right (m := 1) (by norm_num)
  have hdDQ : Differentiable ℝ (fderiv ℝ Q) := hDQ_c1.differentiable one_ne_zero
  have hdDP : Differentiable ℝ (fderiv ℝ P) := hDP_c1.differentiable one_ne_zero
  have hslice_t : ∀ x s : ℝ, HasDerivAt (fun τ ↦ (x, τ)) et s :=
    fun x s ↦ (hasDerivAt_const s x).prodMk (hasDerivAt_id' s)
  have hslice_x : ∀ x s : ℝ, HasDerivAt (fun y ↦ (y, s)) ex x :=
    fun x s ↦ (hasDerivAt_id' x).prodMk (hasDerivAt_const x s)
  have hqt_eq : ∀ x s, deriv (q x) s = fderiv ℝ Q (x, s) et := fun x s ↦
    ((hdQ (x, s)).hasFDerivAt.comp_hasDerivAt s (hslice_t x s) :
      HasDerivAt (Q ∘ fun τ ↦ (x, τ)) _ s).deriv
  have hpt_eq : ∀ x s, deriv (p x) s = fderiv ℝ P (x, s) et := fun x s ↦
    ((hdP (x, s)).hasFDerivAt.comp_hasDerivAt s (hslice_t x s) :
      HasDerivAt (P ∘ fun τ ↦ (x, τ)) _ s).deriv
  have hqx_eq : ∀ x s, deriv (fun y ↦ q y s) x = fderiv ℝ Q (x, s) ex := fun x s ↦
    ((hdQ (x, s)).hasFDerivAt.comp_hasDerivAt x (hslice_x x s) :
      HasDerivAt (Q ∘ fun y ↦ (y, s)) _ x).deriv
  have hpx_eq : ∀ x s, deriv (fun y ↦ p y s) x = fderiv ℝ P (x, s) ex := fun x s ↦
    ((hdP (x, s)).hasFDerivAt.comp_hasDerivAt x (hslice_x x s) :
      HasDerivAt (P ∘ fun y ↦ (y, s)) _ x).deriv
  have hQt_d : ∀ x s, HasDerivAt (fun τ ↦ Q (x, τ)) (fderiv ℝ Q (x, s) et) s :=
    fun x s ↦ (hdQ (x, s)).hasFDerivAt.comp_hasDerivAt s (hslice_t x s)
  have hPt_d : ∀ x s, HasDerivAt (fun τ ↦ P (x, τ)) (fderiv ℝ P (x, s) et) s :=
    fun x s ↦ (hdP (x, s)).hasFDerivAt.comp_hasDerivAt s (hslice_t x s)
  have hQ2t : ∀ v x s, HasDerivAt (fun τ ↦ fderiv ℝ Q (x, τ) v)
      (fderiv ℝ (fderiv ℝ Q) (x, s) et v) s := fun v x s ↦
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s
      ((hdDQ (x, s)).hasFDerivAt.comp_hasDerivAt s (hslice_t x s))
  have hP2t : ∀ v x s, HasDerivAt (fun τ ↦ fderiv ℝ P (x, τ) v)
      (fderiv ℝ (fderiv ℝ P) (x, s) et v) s := fun v x s ↦
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s
      ((hdDP (x, s)).hasFDerivAt.comp_hasDerivAt s (hslice_t x s))
  have hQ2x : ∀ v x s, HasDerivAt (fun y ↦ fderiv ℝ Q (y, s) v)
      (fderiv ℝ (fderiv ℝ Q) (x, s) ex v) x := fun v x s ↦
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt x
      ((hdDQ (x, s)).hasFDerivAt.comp_hasDerivAt x (hslice_x x s))
  have hP2x : ∀ v x s, HasDerivAt (fun y ↦ fderiv ℝ P (y, s) v)
      (fderiv ℝ (fderiv ℝ P) (x, s) ex v) x := fun v x s ↦
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt x
      ((hdDP (x, s)).hasFDerivAt.comp_hasDerivAt x (hslice_x x s))
  let F : ℝ → ℝ → ℝ := fun s x ↦
    -(1 / 2) * (fderiv ℝ Q (x, s) ex ^ 2 + fderiv ℝ P (x, s) ex ^ 2) +
      (ε / 4) * (Q (x, s) ^ 2 + P (x, s) ^ 2) ^ 2
  let F' : ℝ → ℝ → ℝ := fun s x ↦
    -(1 / 2) * (2 * fderiv ℝ Q (x, s) ex * fderiv ℝ (fderiv ℝ Q) (x, s) et ex +
        2 * fderiv ℝ P (x, s) ex * fderiv ℝ (fderiv ℝ P) (x, s) et ex) +
      (ε / 4) * (2 * (Q (x, s) ^ 2 + P (x, s) ^ 2) *
        (2 * Q (x, s) * fderiv ℝ Q (x, s) et + 2 * P (x, s) * fderiv ℝ P (x, s) et))
  have hF_diff : ∀ x s, HasDerivAt (fun τ ↦ F τ x) (F' s x) s := fun x s ↦ by
    have hq2 := (hQ2t ex x s).fun_pow 2
    have hp2 := (hP2t ex x s).fun_pow 2
    have hq0 := (hQt_d x s).fun_pow 2
    have hp0 := (hPt_d x s).fun_pow 2
    have hsum := ((hq0.fun_add hp0).fun_pow 2).const_mul (ε / 4)
    have hkin := ((hq2.fun_add hp2).const_mul (-(1 / 2)))
    convert hkin.fun_add hsum using 1
    dsimp only [F']; ring
  have hD2Q_cont : Continuous (fderiv ℝ (fderiv ℝ Q)) := hDQ_c1.continuous_fderiv one_ne_zero
  have hD2P_cont : Continuous (fderiv ℝ (fderiv ℝ P)) := hDP_c1.continuous_fderiv one_ne_zero
  have hevQ_cont : ∀ v₁ v₂ : ℝ × ℝ,
      Continuous (fun r : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ Q) r v₁ v₂) := fun v₁ v₂ ↦
    ((ContinuousLinearMap.apply ℝ ℝ v₂).comp
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) v₁)).continuous.comp hD2Q_cont
  have hevP_cont : ∀ v₁ v₂ : ℝ × ℝ,
      Continuous (fun r : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ P) r v₁ v₂) := fun v₁ v₂ ↦
    ((ContinuousLinearMap.apply ℝ ℝ v₂).comp
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) v₁)).continuous.comp hD2P_cont
  have hF'_cont : Continuous (Function.uncurry F') := by
    have hp_sw : Continuous (fun r : ℝ × ℝ ↦ (r.2, r.1)) := continuous_snd.prodMk continuous_fst
    have hQx_c : Continuous (fun r : ℝ × ℝ ↦ fderiv ℝ Q (r.2, r.1) ex) :=
      (ContinuousLinearMap.apply ℝ ℝ ex).continuous.comp (hDQ_c1.continuous.comp hp_sw)
    have hPx_c : Continuous (fun r : ℝ × ℝ ↦ fderiv ℝ P (r.2, r.1) ex) :=
      (ContinuousLinearMap.apply ℝ ℝ ex).continuous.comp (hDP_c1.continuous.comp hp_sw)
    have hQt_c : Continuous (fun r : ℝ × ℝ ↦ fderiv ℝ Q (r.2, r.1) et) :=
      (ContinuousLinearMap.apply ℝ ℝ et).continuous.comp (hDQ_c1.continuous.comp hp_sw)
    have hPt_c : Continuous (fun r : ℝ × ℝ ↦ fderiv ℝ P (r.2, r.1) et) :=
      (ContinuousLinearMap.apply ℝ ℝ et).continuous.comp (hDP_c1.continuous.comp hp_sw)
    have hQxt_c : Continuous (fun r : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ Q) (r.2, r.1) et ex) :=
      (hevQ_cont et ex).comp hp_sw
    have hPxt_c : Continuous (fun r : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ P) (r.2, r.1) et ex) :=
      (hevP_cont et ex).comp hp_sw
    have hQ_c : Continuous (fun r : ℝ × ℝ ↦ Q (r.2, r.1)) := hdQ.continuous.comp hp_sw
    have hP_c : Continuous (fun r : ℝ × ℝ ↦ P (r.2, r.1)) := hdP.continuous.comp hp_sw
    change Continuous (fun r : ℝ × ℝ ↦
      -(1 / 2) * (2 * fderiv ℝ Q (r.2, r.1) ex * fderiv ℝ (fderiv ℝ Q) (r.2, r.1) et ex +
          2 * fderiv ℝ P (r.2, r.1) ex * fderiv ℝ (fderiv ℝ P) (r.2, r.1) et ex) +
        (ε / 4) * (2 * (Q (r.2, r.1) ^ 2 + P (r.2, r.1) ^ 2) *
          (2 * Q (r.2, r.1) * fderiv ℝ Q (r.2, r.1) et +
            2 * P (r.2, r.1) * fderiv ℝ P (r.2, r.1) et)))
    exact (continuous_const.mul (((continuous_const.mul hQx_c).mul hQxt_c).add
        ((continuous_const.mul hPx_c).mul hPxt_c))).add
      (continuous_const.mul ((continuous_const.mul (hQ_c.pow 2 |>.add (hP_c.pow 2))).mul
        (((continuous_const.mul hQ_c).mul hQt_c).add
          ((continuous_const.mul hP_c).mul hPt_c))))
  obtain ⟨B, hB⟩ := (isCompact_closedBall t 1 |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := L)))
    |>.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_cont : ∀ s, Continuous (F s) := fun s ↦ by
    have hx : Continuous (fun x : ℝ ↦ (x, s)) := continuous_id.prodMk continuous_const
    have hQx_c : Continuous (fun x : ℝ ↦ fderiv ℝ Q (x, s) ex) :=
      ((ContinuousLinearMap.apply ℝ ℝ ex).continuous.comp
        (hDQ_c1.continuous.comp hx))
    have hPx_c : Continuous (fun x : ℝ ↦ fderiv ℝ P (x, s) ex) :=
      ((ContinuousLinearMap.apply ℝ ℝ ex).continuous.comp
        (hDP_c1.continuous.comp hx))
    have hQ_c : Continuous (fun x : ℝ ↦ Q (x, s)) := hdQ.continuous.comp hx
    have hP_c : Continuous (fun x : ℝ ↦ P (x, s)) := hdP.continuous.comp hx
    exact ((continuous_const.mul (hQx_c.pow 2 |>.add (hPx_c.pow 2))).add
      (continuous_const.mul ((hQ_c.pow 2 |>.add (hP_c.pow 2)).pow 2)))
  have hint_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.closedBall t 1) (bound := fun _ ↦ B) (a := (0 : ℝ)) (b := L) (μ := volume)
    (closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
    ((hF_cont t).intervalIntegrable 0 L)
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun x hx s hs ↦ by
      rw [uIoc_of_le hL] at hx; exact hB (s, x) ⟨hs, Ioc_subset_Icc_self hx⟩)
    intervalIntegrable_const (Eventually.of_forall fun x _ s _ ↦ hF_diff x s)).2
  have hibpQ := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := L)
    (fun x _ ↦ hQ2x et x t) (fun x _ ↦ hQ2x ex x t)
    (((hevQ_cont ex et).comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L)
    (((hevQ_cont ex ex).comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L)
  have hibpP := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := L)
    (fun x _ ↦ hP2x et x t) (fun x _ ↦ hP2x ex x t)
    (((hevP_cont ex et).comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L)
    (((hevP_cont ex ex).comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L)
  have hQ_t_per : fderiv ℝ Q (L, t) et = fderiv ℝ Q (0, t) et := by
    rw [← hqt_eq L t, ← hqt_eq 0 t, show q L = q 0 from funext fun s ↦ by simpa using (hper 0 s).1]
  have hP_t_per : fderiv ℝ P (L, t) et = fderiv ℝ P (0, t) et := by
    rw [← hpt_eq L t, ← hpt_eq 0 t, show p L = p 0 from funext fun s ↦ by simpa using (hper 0 s).2]
  have hQ_x_per : fderiv ℝ Q (L, t) ex = fderiv ℝ Q (0, t) ex := by
    rw [← hqx_eq L t, ← hqx_eq 0 t]
    have heq : (fun y ↦ q (y + L) t) = fun y ↦ q y t := funext fun y ↦ (hper y t).1
    have hcomp : HasDerivAt (fun y ↦ q (y + L) t) (deriv (fun y ↦ q y t) L) 0 := by
      have hd : HasDerivAt (fun y ↦ q y t) (deriv (fun y ↦ q y t) L) (0 + L) := by
        rw [zero_add, hqx_eq L t]
        exact (hdQ (L, t)).hasFDerivAt.comp_hasDerivAt L (hslice_x L t)
      have hsh : HasDerivAt (fun y : ℝ ↦ y + L) 1 0 := (hasDerivAt_id' 0).add_const L
      simpa [Function.comp_def] using hd.comp 0 hsh
    rw [heq] at hcomp; exact hcomp.deriv.symm
  have hP_x_per : fderiv ℝ P (L, t) ex = fderiv ℝ P (0, t) ex := by
    rw [← hpx_eq L t, ← hpx_eq 0 t]
    have heq : (fun y ↦ p (y + L) t) = fun y ↦ p y t := funext fun y ↦ (hper y t).2
    have hcomp : HasDerivAt (fun y ↦ p (y + L) t) (deriv (fun y ↦ p y t) L) 0 := by
      have hd : HasDerivAt (fun y ↦ p y t) (deriv (fun y ↦ p y t) L) (0 + L) := by
        rw [zero_add, hpx_eq L t]
        exact (hdP (L, t)).hasFDerivAt.comp_hasDerivAt L (hslice_x L t)
      have hsh : HasDerivAt (fun y : ℝ ↦ y + L) 1 0 := (hasDerivAt_id' 0).add_const L
      simpa [Function.comp_def] using hd.comp 0 hsh
    rw [heq] at hcomp; exact hcomp.deriv.symm
  rw [hQ_t_per, hQ_x_per, sub_self] at hibpQ
  rw [hP_t_per, hP_x_per, sub_self] at hibpP
  have hint_zero : ∫ x in (0 : ℝ)..L, F' t x = 0 := by
    let G : ℝ → ℝ := fun x ↦
      fderiv ℝ (fderiv ℝ Q) (x, t) ex et * fderiv ℝ Q (x, t) ex +
        fderiv ℝ Q (x, t) et * fderiv ℝ (fderiv ℝ Q) (x, t) ex ex +
      (fderiv ℝ (fderiv ℝ P) (x, t) ex et * fderiv ℝ P (x, t) ex +
        fderiv ℝ P (x, t) et * fderiv ℝ (fderiv ℝ P) (x, t) ex ex)
    have hG_int : ∫ x in (0 : ℝ)..L, G x = 0 := by
      have hx : Continuous (fun x : ℝ ↦ (x, t)) := continuous_id.prodMk continuous_const
      have hQx_c : Continuous (fun x : ℝ ↦ fderiv ℝ Q (x, t) ex) :=
        (ContinuousLinearMap.apply ℝ ℝ ex).continuous.comp (hDQ_c1.continuous.comp hx)
      have hQt_c : Continuous (fun x : ℝ ↦ fderiv ℝ Q (x, t) et) :=
        (ContinuousLinearMap.apply ℝ ℝ et).continuous.comp (hDQ_c1.continuous.comp hx)
      have hPx_c : Continuous (fun x : ℝ ↦ fderiv ℝ P (x, t) ex) :=
        (ContinuousLinearMap.apply ℝ ℝ ex).continuous.comp (hDP_c1.continuous.comp hx)
      have hPt_c : Continuous (fun x : ℝ ↦ fderiv ℝ P (x, t) et) :=
        (ContinuousLinearMap.apply ℝ ℝ et).continuous.comp (hDP_c1.continuous.comp hx)
      have hQ_int : IntervalIntegrable (fun x ↦
          fderiv ℝ (fderiv ℝ Q) (x, t) ex et * fderiv ℝ Q (x, t) ex +
            fderiv ℝ Q (x, t) et * fderiv ℝ (fderiv ℝ Q) (x, t) ex ex) volume 0 L :=
        Continuous.intervalIntegrable
          ((((hevQ_cont ex et).comp hx).mul hQx_c).add
            (hQt_c.mul ((hevQ_cont ex ex).comp hx))) 0 L
      have hP_int : IntervalIntegrable (fun x ↦
          fderiv ℝ (fderiv ℝ P) (x, t) ex et * fderiv ℝ P (x, t) ex +
            fderiv ℝ P (x, t) et * fderiv ℝ (fderiv ℝ P) (x, t) ex ex) volume 0 L :=
        Continuous.intervalIntegrable
          ((((hevP_cont ex et).comp hx).mul hPx_c).add
            (hPt_c.mul ((hevP_cont ex ex).comp hx))) 0 L
      rw [show ∫ x in (0 : ℝ)..L, G x =
          (∫ x in (0 : ℝ)..L, (fderiv ℝ (fderiv ℝ Q) (x, t) ex et * fderiv ℝ Q (x, t) ex +
            fderiv ℝ Q (x, t) et * fderiv ℝ (fderiv ℝ Q) (x, t) ex ex)) +
          ∫ x in (0 : ℝ)..L, (fderiv ℝ (fderiv ℝ P) (x, t) ex et * fderiv ℝ P (x, t) ex +
            fderiv ℝ P (x, t) et * fderiv ℝ (fderiv ℝ P) (x, t) ex ex) from
          intervalIntegral.integral_add hQ_int hP_int, hibpQ, hibpP, add_zero]
    have hcongr : ∫ x in (0 : ℝ)..L, F' t x = -∫ x in (0 : ℝ)..L, G x := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hL] at hx
      obtain ⟨hq_eq, hp_eq⟩ := hpde x hx t
      have hqt' : fderiv ℝ Q (x, t) et =
          fderiv ℝ (fderiv ℝ P) (x, t) ex ex + ε * (q x t ^ 2 + p x t ^ 2) * p x t := by
        simpa only [hqt_eq, hpx_eq, (hP2x ex x t).deriv] using hq_eq
      have hpt' : fderiv ℝ P (x, t) et =
          -fderiv ℝ (fderiv ℝ Q) (x, t) ex ex - ε * (q x t ^ 2 + p x t ^ 2) * q x t := by
        simpa only [hpt_eq, hqx_eq, (hQ2x ex x t).deriv] using hp_eq
      have hsymQ := (hq.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by simp) et ex
      have hsymP := (hp.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by simp) et ex
      dsimp only [F', G]; rw [hsymQ, hsymP, hqt', hpt']
      dsimp only [Q, P, Function.uncurry_apply_pair]; ring
    rw [hcongr, hG_int, neg_zero]
  rw [hint_zero] at hint_deriv
  have hgoal_eq : (fun s ↦ repairedSchrodingerContinuousHamiltonian L ε
      (fun x ↦ q x s) (fun x ↦ p x s)) = fun s ↦ ∫ x in (0 : ℝ)..L, F s x := by
    ext s; rw [repairedSchrodingerContinuousHamiltonian_def]
    simp only [F, hqx_eq, hpx_eq, Q, P, Function.uncurry_apply_pair]
  rw [hgoal_eq]; exact hint_deriv
/-- **Exact conservation of `repairedSchrodingerContinuousHamiltonian`** along `C²` `L`-periodic
solutions of the canonical focusing cubic NLS system `(5.21)`. -/
theorem repairedSchrodingerContinuousHamiltonian_conserved {L ε : ℝ} (hL : 0 ≤ L)
    {q p : ℝ → ℝ → ℝ} (hq : ContDiff ℝ 2 (Function.uncurry q))
    (hp : ContDiff ℝ 2 (Function.uncurry p))
    (hpde : ∀ x ∈ Icc (0 : ℝ) L, ∀ t : ℝ,
      deriv (q x) t = deriv (fun y ↦ deriv (fun z ↦ p z t) y) x +
          ε * (q x t ^ 2 + p x t ^ 2) * p x t ∧
        deriv (p x) t = -deriv (fun y ↦ deriv (fun z ↦ q z t) y) x -
          ε * (q x t ^ 2 + p x t ^ 2) * q x t)
    (hper : ∀ x t : ℝ, q (x + L) t = q x t ∧ p (x + L) t = p x t) (t₁ t₂ : ℝ) :
    repairedSchrodingerContinuousHamiltonian L ε (fun x ↦ q x t₁) (fun x ↦ p x t₁) =
      repairedSchrodingerContinuousHamiltonian L ε (fun x ↦ q x t₂) (fun x ↦ p x t₂) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_repairedSchrodingerContinuousHamiltonian_zero
      hL hq hp hpde hper s).differentiableAt)
    (fun s ↦ (hasDerivAt_repairedSchrodingerContinuousHamiltonian_zero
      hL hq hp hpde hper s).deriv) t₁ t₂
/-- **Refutation of the printed continuous NLS Hamiltonian up to arbitrary nonzero scaling**:
along the smooth `2π`-periodic trajectory `(Q, P)` solving canonical focusing cubic NLS `(5.21)`
at `t = 0` (`ε = 1`), every nonzero scalar multiple `c * schrodingerContinuousHamiltonian` has
nonzero time derivative `c * (-8 * π) ≠ 0` at `t = 0`, whereas
`repairedSchrodingerContinuousHamiltonian` has derivative `0` at `t = 0`. -/
theorem not_const_schrodingerContinuousHamiltonian_focusing :
    let q : ℝ → ℝ := fun _ ↦ 1
    let p : ℝ → ℝ := fun x ↦ 1 + Real.cos x
    let qt : ℝ → ℝ := fun x ↦ -Real.cos x + (1 + (1 + Real.cos x) ^ 2) * (1 + Real.cos x)
    let pt : ℝ → ℝ := fun x ↦ -(1 + (1 + Real.cos x) ^ 2)
    let Q : ℝ → ℝ → ℝ := fun x t ↦ q x + t * qt x
    let P : ℝ → ℝ → ℝ := fun x t ↦ p x + t * pt x
    (∀ x t, Q (x + 2 * Real.pi) t = Q x t ∧ P (x + 2 * Real.pi) t = P x t) ∧
      (∀ x, deriv (Q x) 0 = deriv (fun y ↦ deriv (fun y' ↦ P y' 0) y) x +
          (Q x 0 ^ 2 + P x 0 ^ 2) * P x 0 ∧
        deriv (P x) 0 = -deriv (fun y ↦ deriv (fun y' ↦ Q y' 0) y) x -
          (Q x 0 ^ 2 + P x 0 ^ 2) * Q x 0) ∧
      (∀ c : ℝ, c ≠ 0 →
        HasDerivAt (fun t ↦ c * schrodingerContinuousHamiltonian (2 * Real.pi) 1
          (fun x ↦ Q x t) (fun x ↦ P x t)) (c * (-8 * Real.pi)) 0 ∧
        c * (-8 * Real.pi) ≠ 0) ∧
      HasDerivAt (fun t ↦ repairedSchrodingerContinuousHamiltonian (2 * Real.pi) 1
        (fun x ↦ Q x t) (fun x ↦ P x t)) 0 0 := by
  intro q p qt pt Q P
  have hper : ∀ x t, Q (x + 2 * Real.pi) t = Q x t ∧ P (x + 2 * Real.pi) t = P x t := by
    intro x t; simp [Q, P, q, p, qt, pt, Real.cos_add_two_pi]
  have hp_d : ∀ x, deriv p x = -Real.sin x := fun x ↦ by
    have h : HasDerivAt (fun y ↦ 1 + Real.cos y) (-Real.sin x) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (Real.hasDerivAt_cos x)
    exact h.deriv
  have hp_dd : ∀ x, deriv (fun y ↦ deriv p y) x = -Real.cos x := fun x ↦ by
    rw [funext hp_d]; exact (Real.hasDerivAt_sin x).fun_neg.deriv
  have hq_d : ∀ x, deriv q x = 0 := fun x ↦ deriv_const x (1 : ℝ)
  have hqt_d : ∀ x, deriv qt x =
      Real.sin x - (2 * (1 + Real.cos x) * Real.sin x) * (1 + Real.cos x) -
        (1 + (1 + Real.cos x) ^ 2) * Real.sin x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ -Real.cos y) (Real.sin x) x := by
      simpa using (Real.hasDerivAt_cos x).fun_neg
    have h2 : HasDerivAt (fun y ↦ 1 + Real.cos y) (-Real.sin x) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (Real.hasDerivAt_cos x)
    have h3 : HasDerivAt (fun y ↦ 1 + (1 + Real.cos y) ^ 2)
        (2 * (1 + Real.cos x) * (-Real.sin x)) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (hasDerivAt_const x (1 : ℝ)).fun_add (h2.fun_pow 2)
    have h4 := h1.fun_add (h3.fun_mul h2)
    have hval : Real.sin x +
        (2 * (1 + Real.cos x) * -Real.sin x * (1 + Real.cos x) +
          (1 + (1 + Real.cos x) ^ 2) * -Real.sin x) =
        Real.sin x - (2 * (1 + Real.cos x) * Real.sin x) * (1 + Real.cos x) -
          (1 + (1 + Real.cos x) ^ 2) * Real.sin x := by ring
    rw [hval] at h4; exact h4.deriv
  have hpt_d : ∀ x, deriv pt x = 2 * (1 + Real.cos x) * Real.sin x := fun x ↦ by
    have h2 : HasDerivAt (fun y ↦ 1 + Real.cos y) (-Real.sin x) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (Real.hasDerivAt_cos x)
    have h3 : HasDerivAt (fun y ↦ 1 + (1 + Real.cos y) ^ 2)
        (2 * (1 + Real.cos x) * (-Real.sin x)) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (hasDerivAt_const x (1 : ℝ)).fun_add (h2.fun_pow 2)
    have h4 := h3.fun_neg
    rw [show -(2 * (1 + Real.cos x) * -Real.sin x) =
      2 * (1 + Real.cos x) * Real.sin x by ring] at h4
    exact h4.deriv
  have hpde : ∀ x, deriv (Q x) 0 = deriv (fun y ↦ deriv (fun y' ↦ P y' 0) y) x +
          (Q x 0 ^ 2 + P x 0 ^ 2) * P x 0 ∧
        deriv (P x) 0 = -deriv (fun y ↦ deriv (fun y' ↦ Q y' 0) y) x -
          (Q x 0 ^ 2 + P x 0 ^ 2) * Q x 0 := fun x ↦ by
    have hQt : deriv (Q x) 0 = qt x :=
      ((hasDerivAt_const (0 : ℝ) (q x)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (qt x))).congr_deriv (by ring) |>.deriv
    have hPt : deriv (P x) 0 = pt x :=
      ((hasDerivAt_const (0 : ℝ) (p x)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (pt x))).congr_deriv (by ring) |>.deriv
    have hP0 : (fun y' ↦ P y' 0) = p := by ext y'; simp [P]
    have hQ0 : (fun y' ↦ Q y' 0) = q := by ext y'; simp [Q]
    have hQdd : deriv (fun y ↦ deriv q y) x = 0 := by rw [funext hq_d]; exact deriv_const x 0
    rw [hQt, hPt, hP0, hQ0, hp_dd x, hQdd]; simp [Q, P, q, p, qt, pt]
  have hQx : ∀ t x, deriv (fun y ↦ Q y t) x = t * deriv qt x := fun t x ↦ by
    have h1 : HasDerivAt q 0 x := hasDerivAt_const x (1 : ℝ)
    have h2 : DifferentiableAt ℝ qt x := by dsimp only [qt]; fun_prop
    exact ((h1.fun_add (h2.hasDerivAt.const_mul t)).congr_deriv (zero_add _)).deriv
  have hPx : ∀ t x, deriv (fun y ↦ P y t) x = -Real.sin x + t * deriv pt x := fun t x ↦ by
    have h1 : HasDerivAt p (-Real.sin x) x := by
      simpa [p] using (hasDerivAt_const x (1 : ℝ)).fun_add (Real.hasDerivAt_cos x)
    have h2 : DifferentiableAt ℝ pt x := by dsimp only [pt]; fun_prop
    exact (h1.fun_add (h2.hasDerivAt.const_mul t)).deriv
  have hInt_kin : ∫ x in (0 : ℝ)..(2 * Real.pi),
      (-Real.sin x) * (2 * (1 + Real.cos x) * Real.sin x) = -2 * Real.pi := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun y ↦ -y + Real.sin y * Real.cos y - (2 / 3 : ℝ) * Real.sin y ^ 3)
          ((-Real.sin x) * (2 * (1 + Real.cos x) * Real.sin x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id' x).fun_neg
      have h2 : HasDerivAt (fun y ↦ Real.sin y * Real.cos y)
          (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x)) x :=
        (Real.hasDerivAt_sin x).fun_mul (Real.hasDerivAt_cos x)
      have h3 : HasDerivAt (fun y ↦ (2 / 3 : ℝ) * Real.sin y ^ 3)
          ((2 / 3 : ℝ) * (3 * Real.sin x ^ 2 * Real.cos x)) x := by
        simpa [mul_assoc] using ((Real.hasDerivAt_sin x).fun_pow 3).const_mul (2 / 3 : ℝ)
      convert (h1.fun_add h2).fun_sub h3 using 1; nlinarith [Real.sin_sq_add_cos_sq x]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [Real.sin_two_pi]
  have hInt_pot : ∫ x in (0 : ℝ)..(2 * Real.pi),
      (q x ^ 2 + p x ^ 2) * (q x * qt x + p x * pt x) = -2 * Real.pi := by
    have hsimp : ∀ x, (q x ^ 2 + p x ^ 2) * (q x * qt x + p x * pt x) =
        -(2 * Real.cos x + 2 * Real.cos x ^ 2 + Real.cos x ^ 3) := fun x ↦ by
      dsimp only [q, p, qt, pt]; ring
    simp_rw [hsimp]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun y ↦ -y - Real.sin y * Real.cos y - (8 / 3 : ℝ) * Real.sin y -
            (1 / 3 : ℝ) * Real.sin y * Real.cos y ^ 2)
          (-(2 * Real.cos x + 2 * Real.cos x ^ 2 + Real.cos x ^ 3)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id' x).fun_neg
      have h2 : HasDerivAt (fun y ↦ Real.sin y * Real.cos y)
          (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x)) x :=
        (Real.hasDerivAt_sin x).fun_mul (Real.hasDerivAt_cos x)
      have h3 : HasDerivAt (fun y ↦ (8 / 3 : ℝ) * Real.sin y) ((8 / 3 : ℝ) * Real.cos x) x :=
        (Real.hasDerivAt_sin x).const_mul (8 / 3 : ℝ)
      have h4 : HasDerivAt (fun y ↦ (1 / 3 : ℝ) * Real.sin y * Real.cos y ^ 2)
          ((1 / 3 : ℝ) * Real.cos x * Real.cos x ^ 2 +
            (1 / 3 : ℝ) * Real.sin x * (2 * Real.cos x * (-Real.sin x))) x := by
        have h4a := ((Real.hasDerivAt_sin x).const_mul (1 / 3 : ℝ)).fun_mul
          ((Real.hasDerivAt_cos x).fun_pow 2)
        convert h4a using 1; ring
      convert ((h1.fun_sub h2).fun_sub h3).fun_sub h4 using 1
      have hsin2 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
      rw [show Real.sin x * (-Real.sin x) = -Real.sin x ^ 2 by ring,
        show (1 / 3 : ℝ) * Real.sin x * (2 * Real.cos x * -Real.sin x) =
          -(2 / 3) * Real.cos x * Real.sin x ^ 2 by ring, hsin2]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [Real.sin_two_pi]
  let I_A0 : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), (-Real.sin x) ^ 2
  let I_A1 : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), 2 * (-Real.sin x) * deriv pt x
  let I_A2 : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv qt x ^ 2 + deriv pt x ^ 2)
  let I_B0 : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), (q x ^ 2 + p x ^ 2) ^ 2
  let I_B1 : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi),
    4 * (q x ^ 2 + p x ^ 2) * (q x * qt x + p x * pt x)
  let I_B2 : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi),
    (2 * (q x ^ 2 + p x ^ 2) * (qt x ^ 2 + pt x ^ 2) + 4 * (q x * qt x + p x * pt x) ^ 2)
  let I_B3 : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi),
    4 * (q x * qt x + p x * pt x) * (qt x ^ 2 + pt x ^ 2)
  let I_B4 : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), (qt x ^ 2 + pt x ^ 2) ^ 2
  have hCont_dqt : Continuous (deriv qt) := by
    rw [funext hqt_d]; fun_prop
  have hCont_dpt : Continuous (deriv pt) := by
    rw [funext hpt_d]; fun_prop
  have hI_kin_eq : ∀ t : ℝ,
      ∫ x in (0 : ℝ)..(2 * Real.pi),
          (deriv (fun y ↦ Q y t) x ^ 2 + deriv (fun y ↦ P y t) x ^ 2) =
        I_A0 + t * I_A1 + t ^ 2 * I_A2 := fun t ↦ by
    have hptw : ∀ x, deriv (fun y ↦ Q y t) x ^ 2 + deriv (fun y ↦ P y t) x ^ 2 =
        (-Real.sin x) ^ 2 + t * (2 * (-Real.sin x) * deriv pt x) +
          t ^ 2 * (deriv qt x ^ 2 + deriv pt x ^ 2) := fun x ↦ by
      rw [hQx t x, hPx t x]; ring
    simp_rw [hptw]
    have hi0 : IntervalIntegrable (fun x ↦ (-Real.sin x) ^ 2) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi1 : IntervalIntegrable (fun x ↦ t * (2 * (-Real.sin x) * deriv pt x))
        volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (fun x ↦ t ^ 2 * (deriv qt x ^ 2 + deriv pt x ^ 2))
        volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hI_pot_eq : ∀ t : ℝ,
      ∫ x in (0 : ℝ)..(2 * Real.pi), (Q x t ^ 2 + P x t ^ 2) ^ 2 =
        I_B0 + t * I_B1 + t ^ 2 * I_B2 + t ^ 3 * I_B3 + t ^ 4 * I_B4 := fun t ↦ by
    have hptw : ∀ x, (Q x t ^ 2 + P x t ^ 2) ^ 2 =
        (q x ^ 2 + p x ^ 2) ^ 2 +
        t * (4 * (q x ^ 2 + p x ^ 2) * (q x * qt x + p x * pt x)) +
        t ^ 2 * (2 * (q x ^ 2 + p x ^ 2) * (qt x ^ 2 + pt x ^ 2) +
          4 * (q x * qt x + p x * pt x) ^ 2) +
        t ^ 3 * (4 * (q x * qt x + p x * pt x) * (qt x ^ 2 + pt x ^ 2)) +
        t ^ 4 * (qt x ^ 2 + pt x ^ 2) ^ 2 := fun x ↦ by dsimp only [Q, P]; ring
    simp_rw [hptw]
    have hb0 : IntervalIntegrable (fun x ↦ (q x ^ 2 + p x ^ 2) ^ 2) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hb1 : IntervalIntegrable (fun x ↦ t * (4 * (q x ^ 2 + p x ^ 2) *
        (q x * qt x + p x * pt x))) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hb2 : IntervalIntegrable (fun x ↦ t ^ 2 * (2 * (q x ^ 2 + p x ^ 2) *
        (qt x ^ 2 + pt x ^ 2) + 4 * (q x * qt x + p x * pt x) ^ 2)) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hb3 : IntervalIntegrable (fun x ↦ t ^ 3 * (4 * (q x * qt x + p x * pt x) *
        (qt x ^ 2 + pt x ^ 2))) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hb4 : IntervalIntegrable (fun x ↦ t ^ 4 * (qt x ^ 2 + pt x ^ 2) ^ 2)
        volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add (((hb0.add hb1).add hb2).add hb3) hb4,
      intervalIntegral.integral_add ((hb0.add hb1).add hb2) hb3,
      intervalIntegral.integral_add (hb0.add hb1) hb2,
      intervalIntegral.integral_add hb0 hb1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hIA1 : I_A1 = -4 * Real.pi := by
    have hfun : (fun x ↦ 2 * (-Real.sin x) * deriv pt x) =
        fun x ↦ 2 * ((-Real.sin x) * (2 * (1 + Real.cos x) * Real.sin x)) := by
      ext x; rw [hpt_d x]; ring
    dsimp only [I_A1]; rw [hfun, intervalIntegral.integral_const_mul, hInt_kin]; ring
  have hIB1 : I_B1 = -8 * Real.pi := by
    have hfun : (fun x ↦ 4 * (q x ^ 2 + p x ^ 2) * (q x * qt x + p x * pt x)) =
        fun x ↦ 4 * ((q x ^ 2 + p x ^ 2) * (q x * qt x + p x * pt x)) := by ext x; ring
    dsimp only [I_B1]; rw [hfun, intervalIntegral.integral_const_mul, hInt_pot]; ring
  have hderiv_kin : HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..(2 * Real.pi),
      (deriv (fun y ↦ Q y t) x ^ 2 + deriv (fun y ↦ P y t) x ^ 2)) (-4 * Real.pi) 0 := by
    simp_rw [hI_kin_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ I_A0 + t * I_A1 + t ^ 2 * I_A2)
        (0 + 1 * I_A1 + (2 * (0 : ℝ) ^ 1 * 1) * I_A2) 0 :=
      ((hasDerivAt_const 0 I_A0).fun_add ((hasDerivAt_id' 0).mul_const I_A1)).fun_add
        (((hasDerivAt_id' 0).fun_pow 2).mul_const I_A2)
    convert hd using 1; rw [hIA1]; ring
  have hderiv_pot : HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..(2 * Real.pi),
      (Q x t ^ 2 + P x t ^ 2) ^ 2) (-8 * Real.pi) 0 := by
    simp_rw [hI_pot_eq]
    have hd : HasDerivAt
        (fun t : ℝ ↦ I_B0 + t * I_B1 + t ^ 2 * I_B2 + t ^ 3 * I_B3 + t ^ 4 * I_B4)
        (0 + 1 * I_B1 + (2 * (0 : ℝ) ^ 1 * 1) * I_B2 + (3 * (0 : ℝ) ^ 2 * 1) * I_B3 +
          (4 * (0 : ℝ) ^ 3 * 1) * I_B4) 0 :=
      ((((hasDerivAt_const 0 I_B0).fun_add ((hasDerivAt_id' 0).mul_const I_B1)).fun_add
        (((hasDerivAt_id' 0).fun_pow 2).mul_const I_B2)).fun_add
        (((hasDerivAt_id' 0).fun_pow 3).mul_const I_B3)).fun_add
        (((hasDerivAt_id' 0).fun_pow 4).mul_const I_B4)
    convert hd using 1; rw [hIB1]; ring
  have h_printed_eq : ∀ t : ℝ,
      schrodingerContinuousHamiltonian (2 * Real.pi) 1 (fun x ↦ Q x t) (fun x ↦ P x t) =
        (∫ x in (0 : ℝ)..(2 * Real.pi),
            (deriv (fun y ↦ Q y t) x ^ 2 + deriv (fun y ↦ P y t) x ^ 2)) +
          (1 / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), (Q x t ^ 2 + P x t ^ 2) ^ 2) := fun t ↦ by
    rw [schrodingerContinuousHamiltonian_def]
    have hk : IntervalIntegrable
        (fun x ↦ deriv (fun y ↦ Q y t) x ^ 2 + deriv (fun y ↦ P y t) x ^ 2)
        volume 0 (2 * Real.pi) := by
      have h : (fun x ↦ deriv (fun y ↦ Q y t) x ^ 2 + deriv (fun y ↦ P y t) x ^ 2) =
          fun x ↦ (t * deriv qt x) ^ 2 + (-Real.sin x + t * deriv pt x) ^ 2 := by
        ext x; rw [hQx t x, hPx t x]
      rw [h]; exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hp_int : IntervalIntegrable
        (fun x ↦ ((1 : ℝ) / 2) * (Q x t ^ 2 + P x t ^ 2) ^ 2) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add hk hp_int, intervalIntegral.integral_const_mul]
  have h_can_eq : ∀ t : ℝ,
      repairedSchrodingerContinuousHamiltonian (2 * Real.pi) 1
          (fun x ↦ Q x t) (fun x ↦ P x t) =
        -(1 / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
            (deriv (fun y ↦ Q y t) x ^ 2 + deriv (fun y ↦ P y t) x ^ 2)) +
          (1 / 4) * (∫ x in (0 : ℝ)..(2 * Real.pi), (Q x t ^ 2 + P x t ^ 2) ^ 2) := fun t ↦ by
    rw [repairedSchrodingerContinuousHamiltonian_def]
    have hk : IntervalIntegrable
        (fun x ↦ -(1 / 2) * (deriv (fun y ↦ Q y t) x ^ 2 + deriv (fun y ↦ P y t) x ^ 2))
        volume 0 (2 * Real.pi) := by
      have h : (fun x ↦ -(1 / 2) * (deriv (fun y ↦ Q y t) x ^ 2 + deriv (fun y ↦ P y t) x ^ 2)) =
          fun x ↦ -(1 / 2) * ((t * deriv qt x) ^ 2 + (-Real.sin x + t * deriv pt x) ^ 2) := by
        ext x; rw [hQx t x, hPx t x]
      rw [h]; exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hp_int : IntervalIntegrable
        (fun x ↦ (1 / 4 : ℝ) * (Q x t ^ 2 + P x t ^ 2) ^ 2) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add hk hp_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hd_printed : HasDerivAt (fun t ↦ schrodingerContinuousHamiltonian (2 * Real.pi) 1
      (fun x ↦ Q x t) (fun x ↦ P x t)) (-8 * Real.pi) 0 := by
    simp_rw [h_printed_eq]
    convert hderiv_kin.fun_add (hderiv_pot.const_mul (1 / 2 : ℝ)) using 1; ring
  have hd_can : HasDerivAt (fun t ↦ repairedSchrodingerContinuousHamiltonian (2 * Real.pi) 1
      (fun x ↦ Q x t) (fun x ↦ P x t)) 0 0 := by
    simp_rw [h_can_eq]
    convert (hderiv_kin.const_mul (-(1 / 2 : ℝ))).fun_add (hderiv_pot.const_mul (1 / 4 : ℝ))
      using 1
    ring
  refine ⟨hper, hpde, fun c hc ↦ ⟨?_, mul_ne_zero hc (by linarith [Real.pi_pos])⟩, hd_can⟩
  convert hd_printed.const_mul c using 1
/-- Modular forward grid shift `i ↦ (i + 1) mod N` on `Fin N`. -/
def periodicNext {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨((i : ℕ) + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
/-- Modular backward grid shift `i ↦ (i + N - 1) mod N` on `Fin N`. -/
def periodicPrev {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨((i : ℕ) + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
theorem periodicNext_def {N : ℕ} [NeZero N] (i : Fin N) :
    periodicNext i = ⟨((i : ℕ) + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl
theorem periodicPrev_def {N : ℕ} [NeZero N] (i : Fin N) :
    periodicPrev i = ⟨((i : ℕ) + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl
@[simp, grind =] theorem periodicPrev_periodicNext {N : ℕ} [NeZero N] (i : Fin N) :
    periodicPrev (periodicNext i) = i := by
  have hN : 0 < N := NeZero.pos N; have hi : (i : ℕ) < N := i.isLt
  ext; simp only [periodicPrev_def, periodicNext_def]
  rcases lt_or_eq_of_le (show (i : ℕ) + 1 ≤ N by omega) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt, show (i : ℕ) + 1 + N - 1 = (i : ℕ) + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
@[simp, grind =] theorem periodicNext_periodicPrev {N : ℕ} [NeZero N] (i : Fin N) :
    periodicNext (periodicPrev i) = i := by
  have hN : 0 < N := NeZero.pos N; have hi : (i : ℕ) < N := i.isLt
  ext; simp only [periodicPrev_def, periodicNext_def]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · have hm : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h0, zero_add, hm, show N - 1 + 1 = N by omega, Nat.mod_self]
  · have hm : ((i : ℕ) - 1) % N = (i : ℕ) - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show (i : ℕ) + N - 1 = ((i : ℕ) - 1) + N by omega, Nat.add_mod_right, hm,
      show (i : ℕ) - 1 + 1 = (i : ℕ) by omega, Nat.mod_eq_of_lt hi]
/-- Bundled periodic shift permutation on `Fin N` with inverse `periodicPrev`. -/
def periodicShiftPerm (N : ℕ) [NeZero N] : Equiv.Perm (Fin N) where
  toFun := periodicNext; invFun := periodicPrev
  left_inv := periodicPrev_periodicNext; right_inv := periodicNext_periodicPrev
@[simp, grind =] theorem periodicShiftPerm_apply {N : ℕ} [NeZero N] (i : Fin N) :
    periodicShiftPerm N i = periodicNext i := by rfl
@[simp, grind =] theorem periodicShiftPerm_symm_apply {N : ℕ} [NeZero N] (i : Fin N) :
    (periodicShiftPerm N).symm i = periodicPrev i := by rfl
/-- Periodic central finite-difference Laplacian `D_{xx}` on `Fin N`. -/
noncomputable def periodicLaplacianMatrix (N : ℕ) [NeZero N] (Δx : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ ((if j = periodicNext i then (1 : ℝ) else 0) +
    (if j = periodicPrev i then (1 : ℝ) else 0) - (if i = j then (2 : ℝ) else 0)) / Δx ^ 2
theorem periodicLaplacianMatrix_def (N : ℕ) [NeZero N] (Δx : ℝ) :
    periodicLaplacianMatrix N Δx = Matrix.of fun i j : Fin N ↦
      ((if j = periodicNext i then (1 : ℝ) else 0) +
        (if j = periodicPrev i then (1 : ℝ) else 0) -
        (if i = j then (2 : ℝ) else 0)) / Δx ^ 2 := by rfl
@[simp, grind =] theorem periodicLaplacianMatrix_apply (N : ℕ) [NeZero N] (Δx : ℝ) (i j : Fin N) :
    periodicLaplacianMatrix N Δx i j = ((if j = periodicNext i then (1 : ℝ) else 0) +
      (if j = periodicPrev i then (1 : ℝ) else 0) -
      (if i = j then (2 : ℝ) else 0)) / Δx ^ 2 := by rfl
/-- For `3 ≤ N`, `periodicLaplacianMatrix N Δx` has `-2 / Δx^2` on the diagonal, `1 / Δx^2` at
distinct neighbors `periodicNext i` and `periodicPrev i`, and `0` elsewhere. -/
theorem periodicLaplacianMatrix_apply_of_three_le {N : ℕ} [NeZero N] (hN : 3 ≤ N) (Δx : ℝ)
    (i j : Fin N) :
    periodicLaplacianMatrix N Δx i j =
      if i = j then -2 / Δx ^ 2
      else if j = periodicNext i ∨ j = periodicPrev i then 1 / Δx ^ 2 else 0 := by
  have hi : (i : ℕ) < N := i.isLt
  have hnext_ne : periodicNext i ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [periodicNext_def] at hv
    rcases lt_or_eq_of_le (show (i : ℕ) + 1 ≤ N by omega) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [heq, Nat.mod_self] at hv; omega
  have hprev_ne : periodicPrev i ≠ i := fun h ↦
    hnext_ne (by simpa using congrArg periodicNext h.symm)
  have hnext_ne_prev : periodicNext i ≠ periodicPrev i := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [periodicNext_def, periodicPrev_def] at hv
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · have hm1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (0 + N - 1) % N = N - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h0, zero_add, hm1, hm2] at hv; omega
    · have hm2 : ((i : ℕ) - 1) % N = (i : ℕ) - 1 := Nat.mod_eq_of_lt (by omega)
      rw [show (i : ℕ) + N - 1 = ((i : ℕ) - 1) + N by omega, Nat.add_mod_right, hm2] at hv
      rcases lt_or_eq_of_le (show (i : ℕ) + 1 ≤ N by omega) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [heq, Nat.mod_self] at hv; omega
  rw [periodicLaplacianMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp only [hnext_ne.symm, hprev_ne.symm, ↓reduceIte]; ring
  · simp only [hij, ↓reduceIte]
    by_cases h1 : j = periodicNext i
    · subst h1; simp only [hnext_ne_prev, true_or, ↓reduceIte]; ring
    · by_cases h2 : j = periodicPrev i
      · subst h2; simp only [h1, or_true, ↓reduceIte]; ring
      · simp [h1, h2]
/-- `periodicLaplacianMatrix N Δx` is symmetric. -/
theorem isSymm_periodicLaplacianMatrix (N : ℕ) [NeZero N] (Δx : ℝ) :
    (periodicLaplacianMatrix N Δx).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, periodicLaplacianMatrix_apply]
  have h1 : (i = periodicNext j) ↔ (j = periodicPrev i) :=
    ⟨fun h ↦ by rw [h, periodicPrev_periodicNext], fun h ↦ by rw [h, periodicNext_periodicPrev]⟩
  have h2 : (i = periodicPrev j) ↔ (j = periodicNext i) :=
    ⟨fun h ↦ by rw [h, periodicNext_periodicPrev], fun h ↦ by rw [h, periodicPrev_periodicNext]⟩
  have ha : (if i = periodicNext j then (1 : ℝ) else 0) = if j = periodicPrev i then 1 else 0 :=
    by by_cases hp : j = periodicPrev i <;> simp [hp, h1]
  have hb : (if i = periodicPrev j then (1 : ℝ) else 0) = if j = periodicNext i then 1 else 0 :=
    by by_cases hp : j = periodicNext i <;> simp [hp, h2]
  have hc : (if j = i then (2 : ℝ) else 0) = if i = j then 2 else 0 :=
    by by_cases hp : i = j <;> simp [hp, eq_comm]
  rw [ha, hb, hc]; ring
/-- Action `(D_{xx} q)_i = (q_{i+1} - 2 q_i + q_{i-1}) / Δx^2` of `periodicLaplacianMatrix`. -/
theorem periodicLaplacianMatrix_mulVec_apply (N : ℕ) [NeZero N] (Δx : ℝ) (q : Fin N → ℝ)
    (i : Fin N) :
    (periodicLaplacianMatrix N Δx *ᵥ q) i =
      (q (periodicNext i) - 2 * q i + q (periodicPrev i)) / Δx ^ 2 := by
  simp only [mulVec, dotProduct, periodicLaplacianMatrix_apply]
  have hsplit : ∀ j : Fin N,
      ((if j = periodicNext i then (1 : ℝ) else 0) + (if j = periodicPrev i then (1 : ℝ) else 0) -
          (if i = j then (2 : ℝ) else 0)) / Δx ^ 2 * q j =
        (if j = periodicNext i then q j / Δx ^ 2 else 0) +
          (if j = periodicPrev i then q j / Δx ^ 2 else 0) -
          (if i = j then 2 * q j / Δx ^ 2 else 0) := fun j ↦ by
    calc ((if j = periodicNext i then (1 : ℝ) else 0) +
            (if j = periodicPrev i then (1 : ℝ) else 0) -
            (if i = j then (2 : ℝ) else 0)) / Δx ^ 2 * q j
        = (if j = periodicNext i then (1 : ℝ) else 0) * (q j / Δx ^ 2) +
            (if j = periodicPrev i then (1 : ℝ) else 0) * (q j / Δx ^ 2) -
            (if i = j then (2 : ℝ) else 0) * (q j / Δx ^ 2) := by ring
      _ = (if j = periodicNext i then q j / Δx ^ 2 else 0) +
            (if j = periodicPrev i then q j / Δx ^ 2 else 0) -
            (if i = j then 2 * q j / Δx ^ 2 else 0) := by
          simp only [ite_mul, one_mul, zero_mul, mul_div_assoc]
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
/-- Exact periodic finite-difference quadratic-form identity. -/
theorem dotProduct_periodicLaplacianMatrix_mulVec (N : ℕ) [NeZero N] (Δx : ℝ) (q : Fin N → ℝ) :
    q ⬝ᵥ (periodicLaplacianMatrix N Δx *ᵥ q) =
      -∑ i : Fin N, (q i - q (periodicPrev i)) ^ 2 / Δx ^ 2 := by
  simp only [dotProduct, periodicLaplacianMatrix_mulVec_apply]
  have hnext_sum : (∑ i : Fin N, q i * q (periodicNext i) / Δx ^ 2) =
      ∑ i : Fin N, q (periodicPrev i) * q i / Δx ^ 2 := by
    rw [← (periodicShiftPerm N).symm.sum_comp (fun i ↦ q i * q (periodicNext i) / Δx ^ 2)]; simp
  have hprev_sq : (∑ i : Fin N, q (periodicPrev i) ^ 2 / Δx ^ 2) = ∑ i : Fin N, q i ^ 2 / Δx ^ 2 :=
    (periodicShiftPerm N).symm.sum_comp (fun x ↦ q x ^ 2 / Δx ^ 2)
  have h1 : (∑ i : Fin N, q i * ((q (periodicNext i) - 2 * q i + q (periodicPrev i)) / Δx ^ 2)) =
      (∑ i : Fin N, q i * q (periodicNext i) / Δx ^ 2) - 2 * (∑ i : Fin N, q i ^ 2 / Δx ^ 2) +
        (∑ i : Fin N, q (periodicPrev i) * q i / Δx ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : -∑ i : Fin N, (q i - q (periodicPrev i)) ^ 2 / Δx ^ 2 =
      -((∑ i : Fin N, q i ^ 2 / Δx ^ 2) - 2 * (∑ i : Fin N, q (periodicPrev i) * q i / Δx ^ 2) +
        (∑ i : Fin N, q (periodicPrev i) ^ 2 / Δx ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [h1, h2, hnext_sum, hprev_sq]; ring
/-- `periodicLaplacianMatrix N Δx` is negative semi-definite (`q ⬝ᵥ (D_{xx} *ᵥ q) ≤ 0`). -/
theorem dotProduct_periodicLaplacianMatrix_mulVec_nonpos (N : ℕ) [NeZero N] (Δx : ℝ)
    (q : Fin N → ℝ) : q ⬝ᵥ (periodicLaplacianMatrix N Δx *ᵥ q) ≤ 0 := by
  rw [dotProduct_periodicLaplacianMatrix_mulVec]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
/-- Pointwise cubic Schrödinger nonlinearity
`g(q, p) = (((q_i^2 + p_i^2) q_i)_i, ((q_i^2 + p_i^2) p_i)_i)`. -/
noncomputable def schrodingerCubicG {N : ℕ}
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
  phasePair
    (WithLp.toLp 2 fun i : Fin N ↦
      (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) * (phaseQ z).ofLp i)
    (WithLp.toLp 2 fun i : Fin N ↦
      (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) * (phaseP z).ofLp i)
theorem schrodingerCubicG_def {N : ℕ} (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    schrodingerCubicG z = phasePair
      (WithLp.toLp 2 fun i : Fin N ↦
        (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) * (phaseQ z).ofLp i)
      (WithLp.toLp 2 fun i : Fin N ↦
        (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) * (phaseP z).ofLp i) := by rfl
@[simp, grind =] theorem phaseQ_schrodingerCubicG_apply {N : ℕ}
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (i : Fin N) :
    (phaseQ (schrodingerCubicG z)).ofLp i =
      (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) * (phaseQ z).ofLp i := by
  simp [schrodingerCubicG_def]
@[simp, grind =] theorem phaseP_schrodingerCubicG_apply {N : ℕ}
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (i : Fin N) :
    (phaseP (schrodingerCubicG z)).ofLp i =
      (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) * (phaseP z).ofLp i := by
  simp [schrodingerCubicG_def]
/-- Literally printed discrete nonlinear Schrödinger Hamiltonian sum on periodic `Fin N`. -/
noncomputable def printedSchrodingerDiscreteHamiltonian (N : ℕ) [NeZero N] (Δx ε : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ :=
  Δx * ∑ i : Fin N,
    ((((phaseQ z).ofLp (periodicPrev i) * (phaseQ z).ofLp i - ((phaseQ z).ofLp i) ^ 2) ^ 2 +
        ((phaseP z).ofLp (periodicPrev i) * (phaseP z).ofLp i - ((phaseP z).ofLp i) ^ 2) ^ 2) /
      Δx ^ 2 + (ε / 4) * (((phaseP z).ofLp i) ^ 2 + ((phaseQ z).ofLp i) ^ 2))
theorem printedSchrodingerDiscreteHamiltonian_def (N : ℕ) [NeZero N] (Δx ε : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    printedSchrodingerDiscreteHamiltonian N Δx ε z = Δx * ∑ i : Fin N,
      ((((phaseQ z).ofLp (periodicPrev i) * (phaseQ z).ofLp i - ((phaseQ z).ofLp i) ^ 2) ^ 2 +
          ((phaseP z).ofLp (periodicPrev i) * (phaseP z).ofLp i - ((phaseP z).ofLp i) ^ 2) ^ 2) /
        Δx ^ 2 + (ε / 4) * (((phaseP z).ofLp i) ^ 2 + ((phaseQ z).ofLp i) ^ 2)) := by rfl
private lemma phaseQ_coord_eq_innerSL {N : ℕ} (i : Fin N)
    (w : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    (phaseQ w).ofLp i = innerSL ℝ (EuclideanSpace.single (Sum.inl i) (1 : ℝ)) w := by
  rw [phaseQ_apply]; simp [EuclideanSpace.inner_single_left]
private lemma phaseP_coord_eq_innerSL {N : ℕ} (i : Fin N)
    (w : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    (phaseP w).ofLp i = innerSL ℝ (EuclideanSpace.single (Sum.inr i) (1 : ℝ)) w := by
  rw [phaseP_apply]; simp [EuclideanSpace.inner_single_left]
/-- **Printed discrete NLS Hamiltonian counterexample**: at `N = 3, Δx = 1, ε = 1`,
`J_6 ∇(printedSchrodingerDiscreteHamiltonian 3 1 1)` fails to generate the semi-discrete focusing
NLS vector field `(D_{xx} p + ε g_P(z), -D_{xx} q - ε g_Q(z))`. -/
theorem not_printedSchrodingerDiscreteHamiltonian_generates_ode :
    ¬ ∀ z : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3),
      Matrix.toEuclideanLin (poissonMatrix 3)
          (gradient (printedSchrodingerDiscreteHamiltonian 3 1 1) z) =
        phasePair
          (Matrix.toEuclideanLin (periodicLaplacianMatrix 3 1) (phaseP z) +
            (1 : ℝ) • phaseP (schrodingerCubicG z))
          (-Matrix.toEuclideanLin (periodicLaplacianMatrix 3 1) (phaseQ z) -
            (1 : ℝ) • phaseQ (schrodingerCubicG z)) := by
  intro h
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ : Fin 3 ↦ (1 : ℝ)
  let z₀ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) := phasePair 0 p₁
  let K_print : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) → ℝ := fun w ↦ ∑ i : Fin 3,
    (((phaseQ w).ofLp (periodicPrev i) * (phaseQ w).ofLp i - ((phaseQ w).ofLp i) ^ 2) ^ 2 +
      ((phaseP w).ofLp (periodicPrev i) * (phaseP w).ofLp i - ((phaseP w).ofLp i) ^ 2) ^ 2)
  have hQ : ∀ i : Fin 3, Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) ↦
      (phaseQ w).ofLp i) := fun i ↦ by
    rw [funext (phaseQ_coord_eq_innerSL i)]; exact (innerSL ℝ _).differentiable
  have hP : ∀ i : Fin 3, Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) ↦
      (phaseP w).ofLp i) := fun i ↦ by
    rw [funext (phaseP_coord_eq_innerSL i)]; exact (innerSL ℝ _).differentiable
  have hK_diff : Differentiable ℝ K_print := Differentiable.fun_sum fun i _ ↦
    (((((hQ (periodicPrev i)).mul (hQ i)).sub ((hQ i).pow 2)).pow 2).add
      ((((hP (periodicPrev i)).mul (hP i)).sub ((hP i).pow 2)).pow 2))
  have hK_min : IsLocalMin K_print z₀ := Eventually.of_forall fun w ↦ by
    have h0 : K_print z₀ = 0 := by simp [K_print, z₀, p₁]
    rw [h0]; exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgradK : gradient K_print z₀ = 0 := by rw [_root_.gradient, hK_min.fderiv_eq_zero, map_zero]
  have hsplit : printedSchrodingerDiscreteHamiltonian 3 1 1 =
      K_print + fun w ↦ ((1 / 2 : ℝ) / 2) * ‖w‖ ^ 2 + 0 := by
    ext w
    rw [printedSchrodingerDiscreteHamiltonian_def, Pi.add_apply, add_zero,
      norm_sq_eq_phaseQ_add_phaseP, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib]
    simp only [K_print, one_mul, one_pow, div_one, Real.norm_eq_abs, sq_abs]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgradH : gradient (printedSchrodingerDiscreteHamiltonian 3 1 1) z₀ = (1 / 2 : ℝ) • z₀ := by
    rw [hsplit, TauCeti.gradient_add (hK_diff z₀)
      (TauCeti.hasGradientAt_mul_norm_sq_add (1 / 2 : ℝ) 0 z₀).differentiableAt, hgradK, zero_add,
      TauCeti.gradient_mul_norm_sq_add]
  have hz₀ := congrArg (fun v ↦ (phaseQ v).ofLp 0) (h z₀)
  rw [hgradH, map_smul, toEuclideanLin_poissonMatrix_apply] at hz₀
  have hlhs : (phaseQ ((1 / 2 : ℝ) • phasePair (phaseP z₀) (-phaseQ z₀))).ofLp 0 = 1 / 2 := by
    simp [z₀, p₁]
  have hrhs : (phaseQ (phasePair
      (Matrix.toEuclideanLin (periodicLaplacianMatrix 3 1) (phaseP z₀) +
        (1 : ℝ) • phaseP (schrodingerCubicG z₀))
      (-Matrix.toEuclideanLin (periodicLaplacianMatrix 3 1) (phaseQ z₀) -
        (1 : ℝ) • phaseQ (schrodingerCubicG z₀)))).ofLp 0 = 1 := by
    rw [phaseQ_phasePair]
    simp only [one_smul, PiLp.add_apply, Matrix.toLpLin_apply,
      periodicLaplacianMatrix_mulVec_apply, phaseP_schrodingerCubicG_apply]
    simp [z₀, p₁]; norm_num
  rw [hlhs, hrhs] at hz₀; norm_num at hz₀
/-- Linear Laplacian block matrix `diag(D_{xx}, D_{xx})` of the periodic NLS benchmark. -/
noncomputable def repairedSchrodingerMatrixL (N : ℕ) [NeZero N] (Δx : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (periodicLaplacianMatrix N Δx) 0 0 (periodicLaplacianMatrix N Δx)
theorem repairedSchrodingerMatrixL_def (N : ℕ) [NeZero N] (Δx : ℝ) :
    repairedSchrodingerMatrixL N Δx =
      Matrix.fromBlocks (periodicLaplacianMatrix N Δx) 0 0 (periodicLaplacianMatrix N Δx) := by rfl
/-- `repairedSchrodingerMatrixL N Δx` is symmetric. -/
theorem isSymm_repairedSchrodingerMatrixL (N : ℕ) [NeZero N] (Δx : ℝ) :
    (repairedSchrodingerMatrixL N Δx).IsSymm := by
  rw [Matrix.IsSymm, repairedSchrodingerMatrixL_def, Matrix.fromBlocks_transpose,
    (isSymm_periodicLaplacianMatrix N Δx).eq]; simp
/-- **Sharp repaired semi-discrete periodic NLS Hamiltonian**
`H_NLS(z) = (1 / 2) (⟪q, D_{xx} q⟫ + ⟪p, D_{xx} p⟫) + (ε / 4) ∑_i (q_i^2 + p_i^2)^2`. -/
noncomputable def repairedSchrodingerDiscreteHamiltonian (N : ℕ) [NeZero N] (Δx ε : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ :=
  (1 / 2) * (⟪phaseQ z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ z)⟫_ℝ +
      ⟪phaseP z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP z)⟫_ℝ) +
    (ε / 4) * ∑ i : Fin N, (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) ^ 2
theorem repairedSchrodingerDiscreteHamiltonian_def (N : ℕ) [NeZero N] (Δx ε : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    repairedSchrodingerDiscreteHamiltonian N Δx ε z =
      (1 / 2) * (⟪phaseQ z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ z)⟫_ℝ +
          ⟪phaseP z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP z)⟫_ℝ) +
        (ε / 4) * ∑ i : Fin N, (((phaseQ z).ofLp i) ^ 2 + ((phaseP z).ofLp i) ^ 2) ^ 2 := by rfl
/-- Explicit finite-difference expansion of the quadratic kinetic part of
`repairedSchrodingerDiscreteHamiltonian`. -/
theorem repairedSchrodingerDiscreteHamiltonian_quadratic_eq (N : ℕ) [NeZero N] (Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    (1 / 2) * (⟪phaseQ z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ z)⟫_ℝ +
        ⟪phaseP z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP z)⟫_ℝ) =
      -∑ i : Fin N, ((((phaseQ z).ofLp i - (phaseQ z).ofLp (periodicPrev i)) ^ 2 +
          ((phaseP z).ofLp i - (phaseP z).ofLp (periodicPrev i)) ^ 2) / (2 * Δx ^ 2)) := by
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
    dotProduct_periodicLaplacianMatrix_mulVec, dotProduct_periodicLaplacianMatrix_mulVec]
  rw [show (1 / 2 : ℝ) *
      ((-∑ i : Fin N, ((phaseQ z).ofLp i - (phaseQ z).ofLp (periodicPrev i)) ^ 2 / Δx ^ 2) +
        (-∑ i : Fin N, ((phaseP z).ofLp i - (phaseP z).ofLp (periodicPrev i)) ^ 2 / Δx ^ 2)) =
    -(((1 / 2 : ℝ) *
        ∑ i : Fin N, ((phaseQ z).ofLp i - (phaseQ z).ofLp (periodicPrev i)) ^ 2 / Δx ^ 2) +
      ((1 / 2 : ℝ) *
        ∑ i : Fin N, ((phaseP z).ofLp i - (phaseP z).ofLp (periodicPrev i)) ^ 2 / Δx ^ 2)) by ring]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma hasGradientAt_schrodingerQuartic {N : ℕ} (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
        (ε / 4) * ∑ i : Fin N, (((phaseQ w).ofLp i) ^ 2 + ((phaseP w).ofLp i) ^ 2) ^ 2)
      (ε • schrodingerCubicG z) z := by
  let lQ : Fin N → EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] ℝ :=
    fun i ↦ innerSL ℝ (EuclideanSpace.single (Sum.inl i) (1 : ℝ))
  let lP : Fin N → EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] ℝ :=
    fun i ↦ innerSL ℝ (EuclideanSpace.single (Sum.inr i) (1 : ℝ))
  have hlQ : ∀ i w, lQ i w = (phaseQ w).ofLp i := fun i w ↦ (phaseQ_coord_eq_innerSL i w).symm
  have hlP : ∀ i w, lP i w = (phaseP w).ofLp i := fun i w ↦ (phaseP_coord_eq_innerSL i w).symm
  have hsum := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (((lQ i).hasFDerivAt (x := z) |>.pow 2).fun_add
      ((lP i).hasFDerivAt (x := z) |>.pow 2)).pow 2).const_mul (ε / 4)
  have heq_fn : (fun w : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
      (ε / 4) * ∑ i : Fin N, (((phaseQ w).ofLp i) ^ 2 + ((phaseP w).ofLp i) ^ 2) ^ 2) =
      fun w ↦ (ε / 4) * ∑ i ∈ Finset.univ, (lQ i w ^ 2 + lP i w ^ 2) ^ 2 := by
    ext w; simp only [hlQ, hlP]
  rw [hasGradientAt_iff_hasFDerivAt, heq_fn]; refine hsum.congr_fderiv ?_; ext v
  simp only [Nat.reduceSub, pow_one, smul_apply, sum_apply, add_apply, hlQ, hlP, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul, toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.mul_sum]
  calc ∑ i : Fin N, (ε / 4) * (2 * ((phaseQ z).ofLp i ^ 2 + (phaseP z).ofLp i ^ 2) *
          (2 * (phaseQ z).ofLp i * (phaseQ v).ofLp i + 2 * (phaseP z).ofLp i * (phaseP v).ofLp i))
      = ∑ i : Fin N,
          ((phaseQ v).ofLp i * (ε • schrodingerCubicG z).ofLp (Sum.inl i) +
            (phaseP v).ofLp i * (ε • schrodingerCubicG z).ofLp (Sum.inr i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [phaseQ_apply, phaseP_apply, schrodingerCubicG_def, phasePair_def]; ring
    _ = ∑ x : Fin N ⊕ Fin N, v.ofLp x * (ε • schrodingerCubicG z).ofLp x := by
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]; simp [phaseQ_apply, phaseP_apply]
/-- The phase-space gradient of `repairedSchrodingerDiscreteHamiltonian N Δx ε` equals
`Matrix.toEuclideanLin (repairedSchrodingerMatrixL N Δx) z + ε • schrodingerCubicG z`. -/
@[simp, grind =] theorem gradient_repairedSchrodingerDiscreteHamiltonian (N : ℕ) [NeZero N]
    (Δx ε : ℝ) (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    gradient (repairedSchrodingerDiscreteHamiltonian N Δx ε) z =
      Matrix.toEuclideanLin (repairedSchrodingerMatrixL N Δx) z + ε • schrodingerCubicG z := by
  have hquad_eq : (fun w : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
      (1 / 2) * (⟪phaseQ w, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ w)⟫_ℝ +
        ⟪phaseP w, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP w)⟫_ℝ)) =
      fun w ↦ (1 / 2) * ⟪w, Matrix.toEuclideanLin (repairedSchrodingerMatrixL N Δx) w⟫_ℝ := by
    ext w; conv_rhs => rw [← phasePair_phaseQ_phaseP w]
    rw [repairedSchrodingerMatrixL_def, toEuclideanLin_fromBlocks_phasePair, inner_phasePair]
    simp [LinearMap.zero_apply]
  have h1 := hasGradientAt_quadraticForm_of_isSymm (isSymm_repairedSchrodingerMatrixL N Δx) z
  rw [← hquad_eq] at h1
  have h2 := hasGradientAt_schrodingerQuartic ε z
  have hH : repairedSchrodingerDiscreteHamiltonian N Δx ε =
      (fun w ↦ (1 / 2) *
        (⟪phaseQ w, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ w)⟫_ℝ +
          ⟪phaseP w, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP w)⟫_ℝ)) +
      fun w ↦ (ε / 4) * ∑ i : Fin N, (((phaseQ w).ofLp i) ^ 2 + ((phaseP w).ofLp i) ^ 2) ^ 2 :=
    rfl
  rw [hH, TauCeti.gradient_add h1.differentiableAt h2.differentiableAt, h1.gradient, h2.gradient]
/-- `J_{2N} ∇(repairedSchrodingerDiscreteHamiltonian N Δx ε)(z)` generates the exact semi-discrete
canonical periodic NLS vector field `(D_{xx} p + ε g_P(z), -D_{xx} q - ε g_Q(z))`. -/
theorem poissonMatrix_gradient_repairedSchrodingerDiscreteHamiltonian (N : ℕ) [NeZero N]
    (Δx ε : ℝ) (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    Matrix.toEuclideanLin (poissonMatrix N)
        (gradient (repairedSchrodingerDiscreteHamiltonian N Δx ε) z) =
      phasePair
        (Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP z) +
          ε • phaseP (schrodingerCubicG z))
        (-Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ z) -
          ε • phaseQ (schrodingerCubicG z)) := by
  rw [gradient_repairedSchrodingerDiscreteHamiltonian, map_add, map_smul]
  conv_lhs => arg 1; arg 2; rw [← phasePair_phaseQ_phaseP z]
  rw [repairedSchrodingerMatrixL_def, toEuclideanLin_fromBlocks_phasePair,
    toEuclideanLin_poissonMatrix_phasePair, toEuclideanLin_poissonMatrix_apply]
  simp [sub_eq_add_neg]
/-- Discrete `L^2` mass invariant `M(z) = ‖z‖^2 = ∑_i (q_i^2 + p_i^2)` on phase space. -/
noncomputable def discreteSchrodingerMass {N : ℕ}
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ := ‖z‖ ^ 2
theorem discreteSchrodingerMass_def {N : ℕ} (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    discreteSchrodingerMass z = ‖z‖ ^ 2 := by rfl
@[simp, grind =] theorem gradient_discreteSchrodingerMass {N : ℕ}
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : gradient discreteSchrodingerMass z = (2 : ℝ) • z := by
  rw [show (discreteSchrodingerMass : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ) =
      fun y ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + 0 by ext y; rw [discreteSchrodingerMass_def]; ring,
    TauCeti.gradient_mul_norm_sq_add]
/-- Exact orthogonality `⟪∇M(z), J_{2N} ∇H_NLS(z)⟫ = 0`. -/
theorem inner_gradient_discreteSchrodingerMass_ode (N : ℕ) [NeZero N] (Δx ε : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ⟪gradient discreteSchrodingerMass z,
      Matrix.toEuclideanLin (poissonMatrix N)
        (gradient (repairedSchrodingerDiscreteHamiltonian N Δx ε) z)⟫_ℝ = 0 := by
  rw [gradient_discreteSchrodingerMass,
    poissonMatrix_gradient_repairedSchrodingerDiscreteHamiltonian, real_inner_smul_left,
    inner_eq_phaseQ_add_phaseP, phaseQ_phasePair, phaseP_phasePair,
    inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right]
  have hsym : ⟪phaseQ z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseP z)⟫_ℝ =
      ⟪phaseP z, Matrix.toEuclideanLin (periodicLaplacianMatrix N Δx) (phaseQ z)⟫_ℝ := by
    rw [inner_toEuclideanLin_symm (isSymm_periodicLaplacianMatrix N Δx), real_inner_comm]
  have hcub : ⟪phaseQ z, phaseP (schrodingerCubicG z)⟫_ℝ =
      ⟪phaseP z, phaseQ (schrodingerCubicG z)⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, phaseP_schrodingerCubicG_apply,
      phaseQ_schrodingerCubicG_apply]; ring
  rw [hsym, hcub]; ring
/-- Vanishing canonical Poisson bracket
`{discreteSchrodingerMass, repairedSchrodingerDiscreteHamiltonian} = 0` on phase space. -/
@[simp, grind =]
theorem poissonBracket_discreteSchrodingerMass_repairedSchrodinger (N : ℕ) [NeZero N]
    (Δx ε : ℝ) (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    (canonicalSymplecticForm N).poissonBracket discreteSchrodingerMass
      (repairedSchrodingerDiscreteHamiltonian N Δx ε) z = 0 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    hamiltonianVectorField_canonicalSymplecticForm,
    ← inner_gradient_left (f := discreteSchrodingerMass) (x := z)]
  exact inner_gradient_discreteSchrodingerMass_ode N Δx ε z
/-- Exact conservation of `discreteSchrodingerMass` along every trajectory `γ` of the repaired
semi-discrete periodic NLS Hamiltonian system. -/
theorem discreteSchrodingerMass_conserved {N : ℕ} [NeZero N] {Δx ε : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N)}
    (hγ : ∀ t, HasDerivAt γ (Matrix.toEuclideanLin (poissonMatrix N)
      (gradient (repairedSchrodingerDiscreteHamiltonian N Δx ε) (γ t))) t)
    (t₁ t₂ : ℝ) : discreteSchrodingerMass (γ t₁) = discreteSchrodingerMass (γ t₂) := by
  have hdM : ∀ z : EuclideanSpace ℝ (Fin N ⊕ Fin N),
      HasFDerivAt discreteSchrodingerMass (toDual ℝ _ ((2 : ℝ) • z)) z := fun z ↦ by
    rw [show (discreteSchrodingerMass : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ) =
        fun y ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + 0 by ext y; rw [discreteSchrodingerMass_def]; ring,
      ← hasGradientAt_iff_hasFDerivAt]
    exact TauCeti.hasGradientAt_mul_norm_sq_add 2 0 z
  have hderiv : ∀ t, HasDerivAt (discreteSchrodingerMass ∘ γ) 0 t := fun t ↦
    ((hdM (γ t)).comp_hasDerivAt t (hγ t)).congr_deriv
      (by rw [toDual_apply_apply, ← gradient_discreteSchrodingerMass]
          exact inner_gradient_discreteSchrodingerMass_ode N Δx ε (γ t))
  exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) t₁ t₂
end NonlinearSchrodinger

end Papers.arxiv_2508_11911
end
