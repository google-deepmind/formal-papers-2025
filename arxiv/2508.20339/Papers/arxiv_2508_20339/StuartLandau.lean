module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kreider, Peter J. Thomas, Yao Li,
   "Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions",
   arXiv:2508.20339 (v1), https://arxiv.org/abs/2508.20339. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20339.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Planar Noisy Stuart–Landau Oscillator and Exact Stationary Fokker–Planck Density

Formalizes the two-dimensional noisy Stuart–Landau oscillator, its ellipticity and generator
structure, and its exact crater-shaped stationary probability distribution from Section 5.1
(`\label{eq: ml : 2d sl}`, lines 582–648 of `sub1.tex`,
`arXiv:2508.20339v1`) and Supplement SM5.1 under standard Lean axioms:

1. **Planar noisy Stuart–Landau SDE** (`stuartLandauDrift`, `stuartLandauDiff`):
   radial-rotational drift decomposition, limit-cycle inner-product identity
   (`inner_stuartLandauDrift`), deterministic divergence (`divergence_stuartLandauDrift`),
   isotropic diffusion covariance (`diffusionCov_stuartLandauDiff`), $C^r$ smoothness, uniform
   ellipticity (`isSmoothItoSystem_stuartLandau`) for $D > 0$, degeneracy counterexample for
   $D \le 0$ (`not_isSmoothItoSystem_stuartLandau_of_nonpos`), and explicit backward generator
   formula (`backwardOp_stuartLandau_eq`).
2. **Exact stationary Fokker–Planck density** (`stuartLandauPotential`, `stuartLandauWeight`,
   `stuartLandauNormConst`, `stuartLandauStationaryDensity`):
   quartic radial potential $V(x, y) = (x^2 + y^2 - 1)^2$, Gaussian-majorized Lebesgue
   integrability (`integrable_stuartLandauWeight`), strict positivity of the normalizing partition
   function (`stuartLandauNormConst_pos`), unit integral normalization
   (`integral_stuartLandauStationaryDensity`), radial-diffusive detailed balance
   (`radial_flux_stuartLandauWeight`) and divergence-free rotational flux cancellation
   (`rotational_div_stuartLandauWeight`), exact stationary Fokker–Planck PDE
   (`forwardOp_stuartLandauStationaryDensity`), `isStationaryDensity_stuartLandau`, and zero-mode
   forward eigenpair (`isForwardEigenpair_zero_stuartLandau`).
3. **Computational domain and benchmark parameters** (`stuartLandauDomain`, `stuartLandauRefBox`,
   `stuartLandau_benchmark_witness`):
   instantiation at $\omega = 2$, $D = 0.09473 = 9473 / 100000$ on $\mathcal{R} = [-2, 2]^2$ and
   reference box $\mathcal{B} = [-2, 0]^2$ with strictly positive stationary mass.

## Source correspondence

Anchored to `sub1.tex` (`arXiv:2508.20339v1`):

- Noisy 2D Stuart–Landau SDE (`\label{eq: ml : 2d sl}`, lines 584–593):
  `stuartLandauDrift`, `stuartLandauDiff`, `diffusionCov_stuartLandauDiff`,
  `contDiff_stuartLandauDrift`, `isSmoothItoSystem_stuartLandau`,
  `not_isSmoothItoSystem_stuartLandau_of_nonpos`, and `backwardOp_stuartLandau_eq`.
- Exact stationary distribution $P_0(x, y) = N^{-1} \exp(-(x^2 + y^2 - 1)^2 / D)$ (lines 595–598):
  `stuartLandauPotential`, `stuartLandauWeight`, `stuartLandauNormConst`,
  `stuartLandauStationaryDensity`, `integrable_stuartLandauWeight`, `stuartLandauNormConst_pos`,
  `stuartLandauStationaryDensity_pos`, `integral_stuartLandauStationaryDensity`,
  `forwardOp_stuartLandauStationaryDensity`, `isStationaryDensity_stuartLandau`, and
  `isForwardEigenpair_zero_stuartLandau`.
- Computational domain $\mathcal{R} = [-2, 2]^2$, reference box $\mathcal{B} = [-2, 0]^2$, and
  parameter values $\omega = 2$, $D = 0.09473$ (lines 592–604):
  `stuartLandauDomain`, `stuartLandauRefBox`,
  `setIntegral_stuartLandauStationaryDensity_refBox_pos`, and `stuartLandau_benchmark_witness`.

## Formalization Notes

None for the 2D noisy Stuart–Landau system or its exact stationary density (`sub1.tex`,
lines 582–648).
-/

public section

namespace Papers.arxiv_2508_20339

open MeasureTheory Matrix Set Filter Topology
open scoped RealInnerProductSpace

section CoordinateDerivHelpers

private lemma coordDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i (fun _ ↦ c) x = 0 := by simp [coordDeriv_apply]

private lemma coordDeriv_proj {n : ℕ} (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) x = if j = i then 1 else 0 := by
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) x := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  rw [coordDeriv_apply, hfd.fderiv]; simp [EuclideanSpace.single, PiLp.single_apply]

private lemma coordDeriv_add_at {n : ℕ} (i : Fin n) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordDeriv i (fun y ↦ u y + v y) x = coordDeriv i u x + coordDeriv i v x := by
  have hfd : HasFDerivAt (fun y ↦ u y + v y) (fderiv ℝ u x + fderiv ℝ v x) x :=
    hu.hasFDerivAt.add hv.hasFDerivAt
  rw [coordDeriv_apply, hfd.fderiv, add_apply, ← coordDeriv_apply, ← coordDeriv_apply]

private lemma coordDeriv_sub_at {n : ℕ} (i : Fin n) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordDeriv i (fun y ↦ u y - v y) x = coordDeriv i u x - coordDeriv i v x := by
  have hfd : HasFDerivAt (fun y ↦ u y - v y) (fderiv ℝ u x - fderiv ℝ v x) x :=
    hu.hasFDerivAt.sub hv.hasFDerivAt
  rw [coordDeriv_apply, hfd.fderiv, sub_apply, ← coordDeriv_apply, ← coordDeriv_apply]

private lemma coordDeriv_const_mul_at {n : ℕ} (i : Fin n) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) :
    coordDeriv i (fun y ↦ c * u y) x = c * coordDeriv i u x := by
  have hfd : HasFDerivAt (fun y ↦ c * u y) (c • fderiv ℝ u x) x := hu.hasFDerivAt.const_smul c
  rw [coordDeriv_apply, hfd.fderiv, smul_apply, smul_eq_mul, ← coordDeriv_apply]

private lemma coordDeriv_mul_at {n : ℕ} (i : Fin n) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordDeriv i (fun y ↦ u y * v y) x =
      coordDeriv i u x * v x + u x * coordDeriv i v x := by
  have hfd : HasFDerivAt (fun y ↦ u y * v y) (u x • fderiv ℝ v x + v x • fderiv ℝ u x) x :=
    hu.hasFDerivAt.mul hv.hasFDerivAt
  rw [coordDeriv_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← coordDeriv_apply]; ring

private lemma coordDeriv_exp_at {n : ℕ} (i : Fin n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) :
    coordDeriv i (fun y ↦ Real.exp (u y)) x = Real.exp (u x) * coordDeriv i u x := by
  have hfd := hu.hasFDerivAt.exp
  rw [coordDeriv_apply, hfd.fderiv, smul_apply, smul_eq_mul, ← coordDeriv_apply, mul_comm]

private lemma diffAt_proj {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt

private lemma diffAt_radDiff (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2 - 1) x :=
  (((diffAt_proj 0 x).fun_pow 2).fun_add ((diffAt_proj 1 x).fun_pow 2)).fun_sub
    (differentiableAt_const 1)

private lemma coordDeriv_radDiff (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2 - 1) x = 2 * x i := by
  have hd0 := diffAt_proj 0 x; have hd1 := diffAt_proj 1 x
  rw [coordDeriv_sub_at i ((hd0.fun_pow 2).fun_add (hd1.fun_pow 2)) (differentiableAt_const 1),
    coordDeriv_const, sub_zero, coordDeriv_add_at i (hd0.fun_pow 2) (hd1.fun_pow 2)]
  simp only [sq]
  rw [coordDeriv_mul_at i hd0 hd0, coordDeriv_mul_at i hd1 hd1,
    coordDeriv_proj i 0, coordDeriv_proj i 1]
  fin_cases i <;> norm_num <;> ring

end CoordinateDerivHelpers

section StuartLandauSystem

/-- Planar Stuart–Landau drift vector field with angular frequency $\omega \in \mathbb{R}$:
$f_\omega(x_0, x_1) = (-4 x_0 (x_0^2 + x_1^2 - 1) + \omega x_1,\,
-4 x_1 (x_0^2 + x_1^2 - 1) - \omega x_0)$. -/
noncomputable def stuartLandauDrift (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-4 * x 0 * (x 0 ^ 2 + x 1 ^ 2 - 1) + ω * x 1,
    -4 * x 1 * (x 0 ^ 2 + x 1 ^ 2 - 1) - ω * x 0]

/-- Function-level definitional equation for `stuartLandauDrift`. -/
lemma stuartLandauDrift_def (ω : ℝ) :
    stuartLandauDrift ω = fun x ↦ WithLp.toLp 2
      ![-4 * x 0 * (x 0 ^ 2 + x 1 ^ 2 - 1) + ω * x 1,
        -4 * x 1 * (x 0 ^ 2 + x 1 ^ 2 - 1) - ω * x 0] := by rfl

/-- Pointwise evaluation of `stuartLandauDrift`. -/
@[simp, grind =] lemma stuartLandauDrift_apply (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stuartLandauDrift ω x = WithLp.toLp 2
      ![-4 * x 0 * (x 0 ^ 2 + x 1 ^ 2 - 1) + ω * x 1,
        -4 * x 1 * (x 0 ^ 2 + x 1 ^ 2 - 1) - ω * x 0] := by rfl

/-- First coordinate of `stuartLandauDrift`. -/
lemma stuartLandauDrift_zero (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stuartLandauDrift ω x 0 = -4 * x 0 * (x 0 ^ 2 + x 1 ^ 2 - 1) + ω * x 1 := by rfl

/-- Second coordinate of `stuartLandauDrift`. -/
lemma stuartLandauDrift_one (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stuartLandauDrift ω x 1 = -4 * x 1 * (x 0 ^ 2 + x 1 ^ 2 - 1) - ω * x 0 := by rfl

/-- Radial virial identity for `stuartLandauDrift`: the Euclidean inner product
$\langle x, f_\omega(x) \rangle = -4 (x_0^2 + x_1^2)(x_0^2 + x_1^2 - 1)$ is independent of $\omega$
and vanishes on the deterministic unit limit cycle $x_0^2 + x_1^2 = 1$. -/
theorem inner_stuartLandauDrift (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, stuartLandauDrift ω x⟫ = -4 * (x 0 ^ 2 + x 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 - 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, stuartLandauDrift_zero, stuartLandauDrift_one]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Global $C^r$ smoothness of `stuartLandauDrift` for every smoothness order $r$. -/
theorem contDiff_stuartLandauDrift {r : WithTop ℕ∞} (ω : ℝ) :
    ContDiff ℝ r (stuartLandauDrift ω) := by
  rw [contDiff_piLp 2]; intro i
  have hp0 : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := contDiff_piLp_apply 2
  have hp1 : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := contDiff_piLp_apply 2
  fin_cases i
  · change ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 2) ↦
      -4 * x 0 * (x 0 ^ 2 + x 1 ^ 2 - 1) + ω * x 1)
    exact ((contDiff_const.mul hp0).mul
      (((hp0.pow 2).add (hp1.pow 2)).sub contDiff_const)).add (contDiff_const.mul hp1)
  · change ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 2) ↦
      -4 * x 1 * (x 0 ^ 2 + x 1 ^ 2 - 1) - ω * x 0)
    exact ((contDiff_const.mul hp1).mul
      (((hp0.pow 2).add (hp1.pow 2)).sub contDiff_const)).sub (contDiff_const.mul hp0)

/-- Deterministic divergence of `stuartLandauDrift`:
$\partial_{x_0} f_{\omega, 0}(x) + \partial_{x_1} f_{\omega, 1}(x) = 8 - 16 (x_0^2 + x_1^2)$,
which equals $+8$ at the unstable origin and $-8$ on the unit limit cycle $x_0^2 + x_1^2 = 1$. -/
theorem divergence_stuartLandauDrift (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ i : Fin 2, coordDeriv i (fun y ↦ stuartLandauDrift ω y i) x) =
      8 - 16 * (x 0 ^ 2 + x 1 ^ 2) := by
  have hd0 := diffAt_proj 0 x; have hd1 := diffAt_proj 1 x; have hdrad := diffAt_radDiff x
  have hc0 : coordDeriv 0 (fun y ↦ stuartLandauDrift ω y 0) x =
      -4 * (3 * x 0 ^ 2 + x 1 ^ 2 - 1) := by
    change coordDeriv 0 (fun y ↦ (-4 * y 0) * (y 0 ^ 2 + y 1 ^ 2 - 1) + ω * y 1) x = _
    rw [coordDeriv_add_at 0 ((hd0.const_mul (-4)).fun_mul hdrad) (hd1.const_mul ω),
      coordDeriv_mul_at 0 (hd0.const_mul (-4)) hdrad, coordDeriv_const_mul_at 0 (-4) hd0,
      coordDeriv_const_mul_at 0 ω hd1, coordDeriv_proj 0 0, coordDeriv_proj 0 1,
      coordDeriv_radDiff 0 x]
    norm_num; ring
  have hc1 : coordDeriv 1 (fun y ↦ stuartLandauDrift ω y 1) x =
      -4 * (x 0 ^ 2 + 3 * x 1 ^ 2 - 1) := by
    change coordDeriv 1 (fun y ↦ (-4 * y 1) * (y 0 ^ 2 + y 1 ^ 2 - 1) - ω * y 0) x = _
    rw [coordDeriv_sub_at 1 ((hd1.const_mul (-4)).fun_mul hdrad) (hd0.const_mul ω),
      coordDeriv_mul_at 1 (hd1.const_mul (-4)) hdrad, coordDeriv_const_mul_at 1 (-4) hd1,
      coordDeriv_const_mul_at 1 ω hd0, coordDeriv_proj 1 1, coordDeriv_proj 1 0,
      coordDeriv_radDiff 1 x]
    norm_num; ring
  rw [Fin.sum_univ_two, hc0, hc1]; ring

/-- Constant isotropic $2 \times 2$ diffusion matrix $\sqrt{2 D}\,I_2$ for the noisy planar
Stuart–Landau oscillator. -/
noncomputable def stuartLandauDiff (D : ℝ) :
    EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Real.sqrt (2 * D) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Function-level definitional equation for `stuartLandauDiff`. -/
lemma stuartLandauDiff_def (D : ℝ) :
    stuartLandauDiff D = fun _ ↦ Real.sqrt (2 * D) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Pointwise evaluation of `stuartLandauDiff`. -/
@[simp, grind =] lemma stuartLandauDiff_apply (D : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stuartLandauDiff D x = Real.sqrt (2 * D) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Diffusion covariance matrix of `stuartLandauDiff D`: for $D \ge 0$,
$g(x) g(x)^T = (2 D)\,I_2$. -/
theorem diffusionCov_stuartLandauDiff {D : ℝ} (hD : 0 ≤ D) (x : EuclideanSpace ℝ (Fin 2)) :
    diffusionCov (stuartLandauDiff D) x = (2 * D) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [diffusionCov_apply, stuartLandauDiff_apply, Matrix.transpose_smul, Matrix.transpose_one,
    smul_mul_smul_comm, mul_one, Real.mul_self_sqrt (by positivity)]

/-- For any frequency $\omega \in \mathbb{R}$ and strictly positive noise intensity $D > 0$, the
planar Stuart–Landau SDE satisfies `IsSmoothItoSystem` on all of $\mathbb{R}^2$. -/
theorem isSmoothItoSystem_stuartLandau (ω : ℝ) {D : ℝ} (hD : 0 < D) :
    IsSmoothItoSystem Set.univ (stuartLandauDrift ω) (stuartLandauDiff D) := by
  rw [isSmoothItoSystem_iff]
  refine ⟨(contDiff_stuartLandauDrift ω).contDiffOn, fun _ _ ↦ contDiffOn_const, fun x _ ↦ ?_⟩
  rw [diffusionCov_stuartLandauDiff hD.le x, Matrix.isUnit_iff_isUnit_det]
  simp only [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, isUnit_iff_ne_zero]
  positivity

/-- Sharpness of $D > 0$ for `IsSmoothItoSystem`: when $D \le 0$, `stuartLandauDiff D` vanishes and
fails ellipticity on every nonempty domain $\Omega \subseteq \mathbb{R}^2$. -/
theorem not_isSmoothItoSystem_stuartLandau_of_nonpos (ω : ℝ) {D : ℝ} (hD : D ≤ 0)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω.Nonempty) :
    ¬ IsSmoothItoSystem Ω (stuartLandauDrift ω) (stuartLandauDiff D) := by
  rw [isSmoothItoSystem_iff]; rintro ⟨_, _, hunit⟩
  obtain ⟨x, hx⟩ := hΩ; have hx_unit := hunit x hx
  have hsqrt : Real.sqrt (2 * D) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  rw [diffusionCov_apply, stuartLandauDiff_apply, hsqrt, zero_smul, zero_mul,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_zero] at hx_unit
  exact not_isUnit_zero hx_unit

/-- Explicit backward Koopman generator formula for the planar Stuart–Landau oscillator when
$D \ge 0$: $(\mathcal{L}^\dagger u)(x) = f_{\omega, 0}(x) \partial_0 u(x) +
f_{\omega, 1}(x) \partial_1 u(x) + D (\partial_0^2 u(x) + \partial_1^2 u(x))$. -/
theorem backwardOp_stuartLandau_eq (ω : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    backwardOp (stuartLandauDrift ω) (stuartLandauDiff D) u x =
      stuartLandauDrift ω x 0 * coordDeriv 0 u x +
        stuartLandauDrift ω x 1 * coordDeriv 1 u x +
        D * (coordDeriv 0 (coordDeriv 0 u) x + coordDeriv 1 (coordDeriv 1 u) x) := by
  rw [backwardOp_apply, diffusionCov_stuartLandauDiff hD x]
  simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue]
  norm_num; ring

end StuartLandauSystem

section StationaryDistribution

/-- Quartic radial potential $V(x_0, x_1) = (x_0^2 + x_1^2 - 1)^2$ of the planar Stuart–Landau
oscillator. -/
noncomputable def stuartLandauPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 ^ 2 + x 1 ^ 2 - 1) ^ 2

/-- Function-level definitional equation for `stuartLandauPotential`. -/
lemma stuartLandauPotential_def :
    stuartLandauPotential = fun x ↦ (x 0 ^ 2 + x 1 ^ 2 - 1) ^ 2 := by rfl

/-- Pointwise evaluation of `stuartLandauPotential`. -/
@[simp, grind =] lemma stuartLandauPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    stuartLandauPotential x = (x 0 ^ 2 + x 1 ^ 2 - 1) ^ 2 := by rfl

/-- Nonnegativity of `stuartLandauPotential`. -/
theorem stuartLandauPotential_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ stuartLandauPotential x := sq_nonneg _

/-- Zero locus of `stuartLandauPotential`: the potential vanishes precisely on the unit circle
$x_0^2 + x_1^2 = 1$. -/
theorem stuartLandauPotential_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    stuartLandauPotential x = 0 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [stuartLandauPotential_apply, sq_eq_zero_iff, sub_eq_zero]

/-- Global $C^r$ smoothness of `stuartLandauPotential`. -/
theorem contDiff_stuartLandauPotential {r : WithTop ℕ∞} :
    ContDiff ℝ r stuartLandauPotential := by
  have hp0 : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := contDiff_piLp_apply 2
  have hp1 : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := contDiff_piLp_apply 2
  exact (((hp0.pow 2).add (hp1.pow 2)).sub contDiff_const).pow 2

/-- Coordinate partial derivatives of `stuartLandauPotential`:
$\partial_i V(x) = 4 x_i (x_0^2 + x_1^2 - 1)$. -/
theorem coordDeriv_stuartLandauPotential (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv i stuartLandauPotential x = 4 * x i * (x 0 ^ 2 + x 1 ^ 2 - 1) := by
  have hsq : stuartLandauPotential =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 ^ 2 + y 1 ^ 2 - 1) * (y 0 ^ 2 + y 1 ^ 2 - 1) := by
    ext y; simp [stuartLandauPotential_apply, sq]
  rw [hsq, coordDeriv_mul_at i (diffAt_radDiff x) (diffAt_radDiff x), coordDeriv_radDiff i x]
  ring

/-- Unnormalized Boltzmann weight $w_D(x) = \exp(-V(x) / D) = \exp(-(x_0^2 + x_1^2 - 1)^2 / D)$
for the planar Stuart–Landau oscillator. -/
noncomputable def stuartLandauWeight (D : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-stuartLandauPotential x / D)

/-- Function-level definitional equation for `stuartLandauWeight`. -/
lemma stuartLandauWeight_def (D : ℝ) :
    stuartLandauWeight D = fun x ↦ Real.exp (-stuartLandauPotential x / D) := by rfl

/-- Pointwise evaluation of `stuartLandauWeight`. -/
@[simp, grind =] lemma stuartLandauWeight_apply (D : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stuartLandauWeight D x = Real.exp (-stuartLandauPotential x / D) := by rfl

/-- Strict positivity of `stuartLandauWeight D x` at every point $x \in \mathbb{R}^2$. -/
theorem stuartLandauWeight_pos (D : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < stuartLandauWeight D x := by rw [stuartLandauWeight_apply]; exact Real.exp_pos _

/-- Upper bound `stuartLandauWeight D x ≤ 1` when $D > 0$, attained on the unit circle. -/
theorem stuartLandauWeight_le_one {D : ℝ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin 2)) :
    stuartLandauWeight D x ≤ 1 := by
  rw [stuartLandauWeight_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (stuartLandauPotential_nonneg x)) hD.le

/-- Global $C^r$ smoothness of `stuartLandauWeight D`. -/
theorem contDiff_stuartLandauWeight {r : WithTop ℕ∞} (D : ℝ) :
    ContDiff ℝ r (stuartLandauWeight D) := by
  rw [stuartLandauWeight_def]
  exact Real.contDiff_exp.comp (contDiff_stuartLandauPotential.neg.div_const D)

/-- Coordinate partial derivatives of `stuartLandauWeight D`:
$\partial_i w_D(x) = (-4 x_i (x_0^2 + x_1^2 - 1) / D)\,w_D(x)$. -/
theorem coordDeriv_stuartLandauWeight (D : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv i (stuartLandauWeight D) x =
      (-4 * x i * (x 0 ^ 2 + x 1 ^ 2 - 1) / D) * stuartLandauWeight D x := by
  have hpot : DifferentiableAt ℝ stuartLandauPotential x :=
    (contDiff_stuartLandauPotential (r := 1)).differentiable one_ne_zero x
  have hrew : stuartLandauWeight D = fun y ↦ Real.exp (-D⁻¹ * stuartLandauPotential y) := by
    ext y; rw [stuartLandauWeight_apply, div_eq_mul_inv]; ring_nf
  have hexp : Real.exp (-D⁻¹ * stuartLandauPotential x) = stuartLandauWeight D x :=
    congr_fun hrew.symm x
  conv_lhs => rw [hrew]
  rw [coordDeriv_exp_at i (hpot.const_mul (-D⁻¹)), coordDeriv_const_mul_at i (-D⁻¹) hpot,
    coordDeriv_stuartLandauPotential, hexp, div_eq_mul_inv]; ring

/-- Normalizing partition function $N(D) = \int_{\mathbb{R}^2} \exp(-(x_0^2 + x_1^2 - 1)^2 / D)\,dx$
for the planar Stuart–Landau stationary distribution. -/
noncomputable def stuartLandauNormConst (D : ℝ) : ℝ := ∫ x, stuartLandauWeight D x

/-- Function-level definitional equation for `stuartLandauNormConst`. -/
lemma stuartLandauNormConst_def : stuartLandauNormConst = fun D ↦ ∫ x, stuartLandauWeight D x := by
  rfl

/-- Pointwise evaluation of `stuartLandauNormConst`. -/
@[simp, grind =] lemma stuartLandauNormConst_apply (D : ℝ) :
    stuartLandauNormConst D = ∫ x, stuartLandauWeight D x := by rfl

/-- Exact normalized stationary density
$P_0(x) = N(D)^{-1} \exp(-(x_0^2 + x_1^2 - 1)^2 / D)$ of the planar Stuart–Landau oscillator. -/
noncomputable def stuartLandauStationaryDensity (D : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (stuartLandauNormConst D)⁻¹ * stuartLandauWeight D x

/-- Function-level definitional equation for `stuartLandauStationaryDensity`. -/
lemma stuartLandauStationaryDensity_def (D : ℝ) :
    stuartLandauStationaryDensity D =
      fun x ↦ (stuartLandauNormConst D)⁻¹ * stuartLandauWeight D x := by rfl

/-- Pointwise evaluation of `stuartLandauStationaryDensity`. -/
@[simp, grind =] lemma stuartLandauStationaryDensity_apply (D : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stuartLandauStationaryDensity D x =
      (stuartLandauNormConst D)⁻¹ * stuartLandauWeight D x := by rfl

/-- Global $C^r$ smoothness of `stuartLandauStationaryDensity D`. -/
theorem contDiff_stuartLandauStationaryDensity {r : WithTop ℕ∞} (D : ℝ) :
    ContDiff ℝ r (stuartLandauStationaryDensity D) := by
  rw [stuartLandauStationaryDensity_def]; exact contDiff_const.mul (contDiff_stuartLandauWeight D)

/-- Lebesgue integrability of `stuartLandauWeight D` over $\mathbb{R}^2$ for $D > 0$, proved via the
quadratic lower bound $(s - 1)^2 = (s - 3/2)^2 + s - 5/4 \ge s - 5/4$ and factorized Gaussian
domination. -/
theorem integrable_stuartLandauWeight {D : ℝ} (hD : 0 < D) :
    Integrable (stuartLandauWeight D) volume := by
  have hgauss1 : Integrable (fun t : ℝ ↦ Real.exp (-(1 / D) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (div_pos one_pos hD)
  let e1 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hgauss_pi : Integrable
      (fun z : Fin 2 → ℝ ↦ Real.exp (-(1 / D) * z 0 ^ 2) * Real.exp (-(1 / D) * z 1 ^ 2)) volume :=
    ((volume_preserving_finTwoArrow ℝ).integrable_comp_emb e1.measurableEmbedding).mpr
      (hgauss1.mul_prod hgauss1)
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv
  have hgauss_eucl : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (5 / (4 * D)) *
        (Real.exp (-(1 / D) * x 0 ^ 2) * Real.exp (-(1 / D) * x 1 ^ 2))) volume :=
    (((PiLp.volume_preserving_ofLp (Fin 2)).integrable_comp_emb e2.measurableEmbedding).mpr
      hgauss_pi).const_mul (Real.exp (5 / (4 * D)))
  refine hgauss_eucl.mono' (contDiff_stuartLandauWeight (r := 1) D).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (stuartLandauWeight_pos D x).le, stuartLandauWeight_apply,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hsq : x 0 ^ 2 + x 1 ^ 2 - 5 / 4 ≤ stuartLandauPotential x := by
    rw [stuartLandauPotential_apply]
    linarith [sq_nonneg (x 0 ^ 2 + x 1 ^ 2 - 3 / 2)]
  refine (div_le_div_of_nonneg_right (neg_le_neg hsq) hD.le).trans_eq ?_
  field_simp; ring

/-- Strict positivity of the normalizing constant `stuartLandauNormConst D` when $D > 0$. -/
theorem stuartLandauNormConst_pos {D : ℝ} (hD : 0 < D) : 0 < stuartLandauNormConst D := by
  rw [stuartLandauNormConst_apply,
    integral_pos_iff_support_of_nonneg (fun x ↦ (stuartLandauWeight_pos D x).le)
      (integrable_stuartLandauWeight hD),
    Set.eq_univ_of_forall (s := Function.support (stuartLandauWeight D))
      fun x ↦ (stuartLandauWeight_pos D x).ne']
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- Strict positivity everywhere of `stuartLandauStationaryDensity D` for $D > 0$. -/
theorem stuartLandauStationaryDensity_pos {D : ℝ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < stuartLandauStationaryDensity D x := by
  rw [stuartLandauStationaryDensity_apply]
  exact mul_pos (inv_pos.mpr (stuartLandauNormConst_pos hD)) (stuartLandauWeight_pos D x)

/-- Global Lebesgue integrability of `stuartLandauStationaryDensity D` for $D > 0$. -/
theorem integrable_stuartLandauStationaryDensity {D : ℝ} (hD : 0 < D) :
    Integrable (stuartLandauStationaryDensity D) volume := by
  rw [stuartLandauStationaryDensity_def]; exact (integrable_stuartLandauWeight hD).const_mul _

/-- Unit total probability integral $\int_{\mathbb{R}^2} P_0(x)\,dx = 1$ for $D > 0$. -/
theorem integral_stuartLandauStationaryDensity {D : ℝ} (hD : 0 < D) :
    ∫ x, stuartLandauStationaryDensity D x = 1 := by
  rw [stuartLandauStationaryDensity_def, integral_const_mul, ← stuartLandauNormConst_apply,
    inv_mul_cancel₀ (stuartLandauNormConst_pos hD).ne']

/-- Radial-diffusive detailed balance for `stuartLandauWeight`: for $D > 0$,
$D\,\partial_i w_D(x) = -4 x_i (x_0^2 + x_1^2 - 1)\,w_D(x)$, matching the radial restoring drift
flux in each coordinate. -/
theorem radial_flux_stuartLandauWeight {D : ℝ} (hD : 0 < D) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    D * coordDeriv i (stuartLandauWeight D) x =
      -4 * x i * (x 0 ^ 2 + x 1 ^ 2 - 1) * stuartLandauWeight D x := by
  rw [coordDeriv_stuartLandauWeight]; have hne : D ≠ 0 := hD.ne'; field_simp

/-- Divergence of the rotational probability current $(\omega x_1 w_D, -\omega x_0 w_D)$ vanishes
identically for every $\omega, D \in \mathbb{R}$, explaining why the stationary distribution $P_0$
is independent of the angular velocity $\omega$. -/
theorem rotational_div_stuartLandauWeight (ω D : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv 0 (fun y ↦ (ω * y 1) * stuartLandauWeight D y) x +
        coordDeriv 1 (fun y ↦ (-ω * y 0) * stuartLandauWeight D y) x = 0 := by
  have hd0 := diffAt_proj 0 x; have hd1 := diffAt_proj 1 x
  have hdw : DifferentiableAt ℝ (stuartLandauWeight D) x :=
    (contDiff_stuartLandauWeight (r := 1) D).differentiable one_ne_zero x
  rw [coordDeriv_mul_at 0 (hd1.const_mul ω) hdw, coordDeriv_const_mul_at 0 ω hd1,
    coordDeriv_proj 0 1, coordDeriv_mul_at 1 (hd0.const_mul (-ω)) hdw,
    coordDeriv_const_mul_at 1 (-ω) hd0, coordDeriv_proj 1 0,
    coordDeriv_stuartLandauWeight, coordDeriv_stuartLandauWeight]
  norm_num; ring

/-- The unnormalized Boltzmann weight `stuartLandauWeight D` solves the stationary Fokker–Planck
equation $\mathcal{L}[w_D](x) = 0$ on $\mathbb{R}^2$ for all $D > 0$ and $\omega \in \mathbb{R}$. -/
theorem forwardOp_stuartLandauWeight {D : ℝ} (hD : 0 < D) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    forwardOp (stuartLandauDrift ω) (stuartLandauDiff D) (stuartLandauWeight D) x = 0 := by
  have hd0 := diffAt_proj 0 x; have hd1 := diffAt_proj 1 x; have hdrad := diffAt_radDiff x
  have hdw : DifferentiableAt ℝ (stuartLandauWeight D) x :=
    (contDiff_stuartLandauWeight (r := 1) D).differentiable one_ne_zero x
  have hcov_diag : ∀ i : Fin 2,
      (fun y ↦ diffusionCov (stuartLandauDiff D) y i i * stuartLandauWeight D y) =
        fun y ↦ 2 * D * stuartLandauWeight D y := fun i ↦ by
    ext y; rw [diffusionCov_stuartLandauDiff hD.le y]; simp
  have hcov_off01 :
      (fun y ↦ diffusionCov (stuartLandauDiff D) y 0 1 * stuartLandauWeight D y) = fun _ ↦ 0 := by
    ext y; rw [diffusionCov_stuartLandauDiff hD.le y]; simp
  have hcov_off10 :
      (fun y ↦ diffusionCov (stuartLandauDiff D) y 1 0 * stuartLandauWeight D y) = fun _ ↦ 0 := by
    ext y; rw [diffusionCov_stuartLandauDiff hD.le y]; simp
  have hdiff_inner : ∀ i : Fin 2,
      coordDeriv i (fun y ↦ 2 * D * stuartLandauWeight D y) =
        fun y ↦ 2 * ((-4 * y i) * (y 0 ^ 2 + y 1 ^ 2 - 1) * stuartLandauWeight D y) := fun i ↦ by
    ext y
    have hdwy : DifferentiableAt ℝ (stuartLandauWeight D) y :=
      (contDiff_stuartLandauWeight (r := 1) D).differentiable one_ne_zero y
    rw [coordDeriv_const_mul_at i (2 * D) hdwy, mul_assoc, radial_flux_stuartLandauWeight hD i y]
  have hdrift0 :
      coordDeriv 0 (fun y ↦ stuartLandauDrift ω y 0 * stuartLandauWeight D y) x =
        coordDeriv 0 (fun y ↦ (-4 * y 0) * (y 0 ^ 2 + y 1 ^ 2 - 1) * stuartLandauWeight D y) x +
          coordDeriv 0 (fun y ↦ (ω * y 1) * stuartLandauWeight D y) x := by
    rw [show (fun y ↦ stuartLandauDrift ω y 0 * stuartLandauWeight D y) =
      fun y ↦ ((-4 * y 0) * (y 0 ^ 2 + y 1 ^ 2 - 1) * stuartLandauWeight D y) +
        ((ω * y 1) * stuartLandauWeight D y) by ext y; rw [stuartLandauDrift_zero]; ring]
    exact coordDeriv_add_at 0 (((hd0.const_mul (-4)).fun_mul hdrad).fun_mul hdw)
      ((hd1.const_mul ω).fun_mul hdw)
  have hdrift1 :
      coordDeriv 1 (fun y ↦ stuartLandauDrift ω y 1 * stuartLandauWeight D y) x =
        coordDeriv 1 (fun y ↦ (-4 * y 1) * (y 0 ^ 2 + y 1 ^ 2 - 1) * stuartLandauWeight D y) x +
          coordDeriv 1 (fun y ↦ (-ω * y 0) * stuartLandauWeight D y) x := by
    rw [show (fun y ↦ stuartLandauDrift ω y 1 * stuartLandauWeight D y) =
      fun y ↦ ((-4 * y 1) * (y 0 ^ 2 + y 1 ^ 2 - 1) * stuartLandauWeight D y) +
        ((-ω * y 0) * stuartLandauWeight D y) by ext y; rw [stuartLandauDrift_one]; ring]
    exact coordDeriv_add_at 1 (((hd1.const_mul (-4)).fun_mul hdrad).fun_mul hdw)
      ((hd0.const_mul (-ω)).fun_mul hdw)
  rw [forwardOp_apply]
  simp only [Fin.sum_univ_two, hcov_diag 0, hcov_diag 1, hcov_off01, hcov_off10,
    show coordDeriv 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = fun _ ↦ 0 from
      funext (coordDeriv_const 1 0),
    show coordDeriv 0 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = fun _ ↦ 0 from
      funext (coordDeriv_const 0 0),
    coordDeriv_const, hdiff_inner 0, hdiff_inner 1]
  rw [coordDeriv_const_mul_at 0 2 (((hd0.const_mul (-4)).fun_mul hdrad).fun_mul hdw),
    coordDeriv_const_mul_at 1 2 (((hd1.const_mul (-4)).fun_mul hdrad).fun_mul hdw),
    hdrift0, hdrift1]
  linarith [rotational_div_stuartLandauWeight ω D x]

/-- Exact stationary Fokker–Planck PDE: for every $D > 0$ and $\omega \in \mathbb{R}$,
$\mathcal{L}[P_0](x) = 0$ at all $x \in \mathbb{R}^2$. -/
theorem forwardOp_stuartLandauStationaryDensity {D : ℝ} (hD : 0 < D) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    forwardOp (stuartLandauDrift ω) (stuartLandauDiff D)
        (stuartLandauStationaryDensity D) x = 0 := by
  have hsmul : stuartLandauStationaryDensity D =
      (stuartLandauNormConst D)⁻¹ • stuartLandauWeight D := by
    ext y; simp [stuartLandauStationaryDensity_apply, smul_eq_mul]
  rw [hsmul, forwardOp_smul (f := stuartLandauDrift ω) (g := stuartLandauDiff D)
    (stuartLandauNormConst D)⁻¹ (contDiff_stuartLandauDrift ω).contDiffAt
    (fun _ _ ↦ contDiffAt_const) (contDiff_stuartLandauWeight D).contDiffAt,
    forwardOp_stuartLandauWeight hD ω x, mul_zero]

/-- `stuartLandauStationaryDensity D` satisfies `IsStationaryDensity` on $\mathbb{R}^2$ for all
$\omega \in \mathbb{R}$ and $D > 0$. -/
theorem isStationaryDensity_stuartLandau (ω : ℝ) {D : ℝ} (hD : 0 < D) :
    IsStationaryDensity (stuartLandauDrift ω) (stuartLandauDiff D) Set.univ
      (stuartLandauStationaryDensity D) := by
  rw [isStationaryDensity_iff]
  refine ⟨(contDiff_stuartLandauStationaryDensity D).contDiffOn,
    fun x _ ↦ (stuartLandauStationaryDensity_pos hD x).le,
    integrableOn_univ.mpr (integrable_stuartLandauStationaryDensity hD), ?_,
    fun x _ ↦ forwardOp_stuartLandauStationaryDensity hD ω x⟩
  rw [Measure.restrict_univ]; exact integral_stuartLandauStationaryDensity hD

/-- Complexified stationary density $x \mapsto (P_0(x) : \mathbb{C})$ forms a forward Fokker–Planck
eigenpair with eigenvalue $0$ on $\mathbb{R}^2$ for all $\omega \in \mathbb{R}$ and $D > 0$. -/
theorem isForwardEigenpair_zero_stuartLandau (ω : ℝ) {D : ℝ} (hD : 0 < D) :
    IsForwardEigenpair (stuartLandauDrift ω) (stuartLandauDiff D) Set.univ 0
      (fun x ↦ (stuartLandauStationaryDensity D x : ℂ)) :=
  (isStationaryDensity_stuartLandau ω hD).isForwardEigenpair_zero

end StationaryDistribution

section BenchmarkDomainParameters

/-- Computational box $[-2, 2] \times [-2, 2] \subseteq \mathbb{R}^2$ for the planar Stuart–Landau
oscillator. -/
def stuartLandauDomain : Set (EuclideanSpace ℝ (Fin 2)) := rectBox ![-2, -2] ![2, 2]

/-- Definitional equation for `stuartLandauDomain`. -/
lemma stuartLandauDomain_def : stuartLandauDomain = rectBox ![-2, -2] ![2, 2] := by rfl

/-- Coordinatewise membership characterization for `stuartLandauDomain`. -/
@[simp, grind =] lemma mem_stuartLandauDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ stuartLandauDomain ↔ (-2 ≤ x 0 ∧ x 0 ≤ 2) ∧ (-2 ≤ x 1 ∧ x 1 ≤ 2) := by
  rw [stuartLandauDomain_def, mem_rectBox_iff, Fin.forall_fin_two]; rfl

/-- Reference box $[-2, 0] \times [-2, 0] \subseteq \mathbb{R}^2$ used for decaying-oscillation
eigenvalue extraction in the planar Stuart–Landau experiment. -/
def stuartLandauRefBox : Set (EuclideanSpace ℝ (Fin 2)) := rectBox ![-2, -2] ![0, 0]

/-- Definitional equation for `stuartLandauRefBox`. -/
lemma stuartLandauRefBox_def : stuartLandauRefBox = rectBox ![-2, -2] ![0, 0] := by rfl

/-- Coordinatewise membership characterization for `stuartLandauRefBox`. -/
@[simp, grind =] lemma mem_stuartLandauRefBox_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ stuartLandauRefBox ↔ (-2 ≤ x 0 ∧ x 0 ≤ 0) ∧ (-2 ≤ x 1 ∧ x 1 ≤ 0) := by
  rw [stuartLandauRefBox_def, mem_rectBox_iff, Fin.forall_fin_two]; rfl

/-- Containment of the reference box $[-2, 0]^2$ inside the computational domain $[-2, 2]^2$. -/
theorem stuartLandauRefBox_subset_domain : stuartLandauRefBox ⊆ stuartLandauDomain := by
  intro x hx; rw [mem_stuartLandauRefBox_iff] at hx; rw [mem_stuartLandauDomain_iff]
  exact ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩

/-- Strictly positive stationary probability mass of `stuartLandauRefBox` for every $D > 0$. -/
theorem setIntegral_stuartLandauStationaryDensity_refBox_pos {D : ℝ} (hD : 0 < D) :
    0 < ∫ x in stuartLandauRefBox, stuartLandauStationaryDensity D x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ (stuartLandauStationaryDensity_pos hD x).le)
    (integrable_stuartLandauStationaryDensity hD).integrableOn]
  have hsupp : Function.support (stuartLandauStationaryDensity D) ∩ stuartLandauRefBox =
      stuartLandauRefBox :=
    Set.inter_eq_right.mpr fun x _ ↦
      Function.mem_support.mpr (stuartLandauStationaryDensity_pos hD x).ne'
  rw [hsupp, stuartLandauRefBox_def, volume_rectBox (fun i ↦ by fin_cases i <;> norm_num)]
  simp [Fin.prod_univ_two]

/-- Joint benchmark instantiation at $\omega = 2$ and $D = 9473 / 100000 = 0.09473$: uniform
ellipticity on $\mathbb{R}^2$, exact stationary Fokker–Planck distribution, zero-eigenvalue forward
mode, and strictly positive reference-box stationary probability mass. -/
theorem stuartLandau_benchmark_witness :
    let ω : ℝ := 2
    let D : ℝ := 9473 / 100000
    IsSmoothItoSystem Set.univ (stuartLandauDrift ω) (stuartLandauDiff D) ∧
      IsStationaryDensity (stuartLandauDrift ω) (stuartLandauDiff D) Set.univ
        (stuartLandauStationaryDensity D) ∧
      IsForwardEigenpair (stuartLandauDrift ω) (stuartLandauDiff D) Set.univ 0
        (fun x ↦ (stuartLandauStationaryDensity D x : ℂ)) ∧
      0 < ∫ x in stuartLandauRefBox, stuartLandauStationaryDensity D x := by
  have hD : (0 : ℝ) < 9473 / 100000 := by norm_num
  exact ⟨isSmoothItoSystem_stuartLandau 2 hD, isStationaryDensity_stuartLandau 2 hD,
    isForwardEigenpair_zero_stuartLandau 2 hD,
    setIntegral_stuartLandauStationaryDensity_refBox_pos hD⟩

end BenchmarkDomainParameters

end Papers.arxiv_2508_20339
