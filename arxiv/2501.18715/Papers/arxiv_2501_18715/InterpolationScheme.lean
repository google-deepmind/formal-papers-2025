module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshwardhan Praveen, Jacob Brown,
   Christopher Earls, "chebgreen: Learning and Interpolating Continuous Empirical Green's
   Functions from Data", arXiv:2501.18715 (v5), https://arxiv.org/abs/2501.18715v5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18715.L2Quasimatrix
public import PaperLib.Geometry.Riemannian.HilbertStiefel.GramSchmidtRetraction
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Manifold Interpolation Scheme, Helmholtz Mode Swapping, and Poisson Green's Function

This module formalizes Algorithm 2 (manifold interpolation of continuous empirical Green's
functions on the Hilbert–Stiefel manifold $S_K(H)$), the superposition solution operator and
relative error metrics, the one-dimensional Helmholtz singular value mode-swap threshold, and the
closed-form Poisson Green's function boundary value verification from `arXiv:2501.18715v5` under
standard Lean axioms.

## Main declarations

* `greenSuperposition`, `relativeL2KernelError`, `empiricalTestError`:
  Green's function superposition solution operator, analytical relative
  $L^2(\Omega \times \Omega)$ error, and empirical test error with nonnegativity and zero-error
  characterizations.
* `closestParamIndex`, `closestParam_dist_le`, `greedyMatch`, `greedyMatch_bijective`,
  `greedyMatchPerm`, `signAlignFactor`, `alignedLeft`, `alignedRight`, `alignedSingularValues`,
  `sve_invariant_under_perm_and_sign`, `sveIntegralOp_invariant_under_perm_and_sign`:
  reference-parameter selection, greedy mode-matching without replacement, simultaneous sign
  alignment, and exact invariance of the singular value expansion kernel and operator.
* `tangentLift`, `lagrangeInterpVec`, `lagrangeInterpScalar`, `interpLeftQuasimatrix`,
  `interpRightQuasimatrix`, `interpSingularValues`, `interpLeftQuasimatrix_at_node`,
  `interpRightQuasimatrix_at_node`, `alg2Left`, `alg2Right`, `alg2SingularValues`,
  `alg2_sveIntegralOp_eq`, `alg2_sveIntegralOp_at_node`: Stiefel tangent-space lifting, Lagrange
  interpolation, Gram–Schmidt retraction back to $S_K(H)$, Step 4 post-ordering against
  $\mathcal{U}_0$, and exact interpolation-node reproduction.
* `helmholtzSingularValue`, `helmholtz_mode_swap_iff`, `helmholtz_mode_swap_crit`,
  `helmholtzSingularValue_denom_eq_zero_iff`:
  exact crossover threshold $\theta_{\mathrm{crit}} = \sqrt{5/2}\,\pi$ for the first two modes of
  the one-dimensional Helmholtz operator away from the resonances $\theta = \pi, 2\pi$.
* `poissonGreen`, `poissonGreen_l2_norm_sq`, `poissonGreen_integral_solves_bvp`:
  closed-form Dirichlet Green's function $G(x, s) = \min(x, s)(1 - \max(x, s))$ on $[0, 1]^2$,
  its squared $L^2([0, 1]^2)$ norm $1/90$, and verification of $-u'' = f$, $u(0) = u(1) = 0$.

## Source correspondence

* Section 2 & 4 (`main.tex:164, 209, 223, 661, 667`): `greenSuperposition`,
  `relativeL2KernelError`, `empiricalTestError`.
* Section 2.6, Algorithm 2 (`main.tex:460–530`):
  `closestParamIndex`, `greedyMatch`, `greedyMatchPerm`, `signAlignFactor`, `alignedLeft`,
  `alignedRight`, `alignedSingularValues`, `tangentLift`, `lagrangeInterpVec`,
  `lagrangeInterpScalar`, `interpLeftQuasimatrix`, `interpRightQuasimatrix`,
  `interpSingularValues`, `alg2Left`, `alg2Right`, `alg2SingularValues`.
* Section 2.6.1 (`main.tex:503–520`): `helmholtzSingularValue`, `helmholtz_mode_swap_iff`,
  `helmholtz_mode_swap_crit`, `helmholtzSingularValue_denom_eq_zero_iff`.
* Section 4.1 (`main.tex:673–696`, reading the typographical `x > x` in `main.tex:686` as
  `s < x`): `poissonGreen`, `poissonGreen_l2_norm_sq`, `poissonGreen_integral_solves_bvp`.

## Formalization Notes

* In `main.tex:476` (Algorithm 2, Step 3.2), the display prints
  `\{[\Gamma^{\mathcal{U}}_j, \Gamma^{\mathcal{U}}_j]\}` with a duplicated left symbol;
  `interpRightQuasimatrix` interpolates the right tangent vectors $\Gamma^{\mathcal{V}}_j$
  defined on `main.tex:473`. Step 4 (`main.tex:486`) post-orders `(U_*, σ_*, V_*)` against the
  reference basis `U_0` (`alg2Left`, `alg2Right`, `alg2SingularValues`).
* In `main.tex:505`, the mode-swap inequalities $|\sigma_1| > |\sigma_2|$ for
  $\theta < \sqrt{5/2}\,\pi$ and $|\sigma_1| \le |\sigma_2|$ otherwise omit the resonant
  Dirichlet eigenvalues $\theta = \pi$ and $\theta = 2\pi$ where $\sigma_k = 1/(\theta^2 -
  (k\pi)^2)$ has a pole; `helmholtz_mode_swap_iff` and `helmholtz_mode_swap_ge_iff` include the
  non-resonance guards `θ ≠ Real.pi` and `θ ≠ 2 * Real.pi`, and
  `helmholtzSingularValue_denom_eq_zero_iff` characterizes these denominator zeros at $\theta =
  k\pi$ for $\theta \ge 0$.
* In `main.tex:686`, the second branch condition of the piecewise Poisson Green's function display
  is printed as `x > x` rather than `x > s` (`s < x`); `poissonGreen` uses the intended symmetric
  formula `min x s * (1 - max x s)`.
-/

public section

namespace Papers.arxiv_2501_18715

open scoped InnerProductSpace
open Filter Topology MeasureTheory HilbertStiefel

/-! ### Superposition solution operator and empirical error functionals -/

/-- Superposition solution operator $u(x) = \int_\Omega G(x, s) f(s)\,ds + u_{\mathrm{hom}}(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def greenSuperposition (Ω : Set ℝ) (G : ℝ → ℝ → ℝ) (f u_hom : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  (∫ s in Ω, G x s * f s) + u_hom x

theorem greenSuperposition_def (Ω : Set ℝ) (G : ℝ → ℝ → ℝ) (f u_hom : ℝ → ℝ) :
    greenSuperposition Ω G f u_hom = fun x ↦ (∫ s in Ω, G x s * f s) + u_hom x := by rfl

theorem greenSuperposition_apply (Ω : Set ℝ) (G : ℝ → ℝ → ℝ) (f u_hom : ℝ → ℝ) (x : ℝ) :
    greenSuperposition Ω G f u_hom x = (∫ s in Ω, G x s * f s) + u_hom x := by rfl

@[simp]
theorem greenSuperposition_zero_forcing (Ω : Set ℝ) (G : ℝ → ℝ → ℝ) (x : ℝ) :
    greenSuperposition Ω G 0 0 x = 0 := by simp [greenSuperposition_apply]

/-- Additivity of `greenSuperposition` in `f` when $u_{\mathrm{hom}} = 0$. -/
theorem greenSuperposition_add {Ω : Set ℝ} {G : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (hf₁ : Integrable (fun s ↦ G x s * f₁ s) (MeasureTheory.volume.restrict Ω))
    (hf₂ : Integrable (fun s ↦ G x s * f₂ s) (MeasureTheory.volume.restrict Ω)) :
    greenSuperposition Ω G (f₁ + f₂) 0 x =
      greenSuperposition Ω G f₁ 0 x + greenSuperposition Ω G f₂ 0 x := by
  simp only [greenSuperposition_apply, Pi.add_apply, Pi.zero_apply, add_zero, mul_add]
  exact integral_add hf₁ hf₂

/-- Scalar homogeneity of `greenSuperposition` in `f` when $u_{\mathrm{hom}} = 0$. -/
theorem greenSuperposition_smul (Ω : Set ℝ) (G : ℝ → ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    greenSuperposition Ω G (c • f) 0 x = c * greenSuperposition Ω G f 0 x := by
  simp only [greenSuperposition_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero]
  have hmul : (fun s ↦ G x s * (c * f s)) = fun s ↦ c * (G x s * f s) := by ext s; ring
  rw [hmul, integral_const_mul]

private lemma lp_finset_sum_coeFn_ae {Ω : Set ℝ} {n : ℕ} (c : Fin n → ℝ)
    (Φ : Fin n → L2Space Ω) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
      (∑ i : Fin n, c i • Φ i : L2Space Ω) x = ∑ i : Fin n, c i * Φ i x := by
  induction n with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict Ω)] with x hx
    simpa using hx
  | succ n ih =>
    filter_upwards [Lp.coeFn_add (c 0 • Φ 0) (∑ i : Fin n, c i.succ • Φ i.succ),
      Lp.coeFn_smul (c 0) (Φ 0),
      ih (fun i ↦ c i.succ) (fun i ↦ Φ i.succ)] with x hx1 hx2 hx3
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2
    rw [hx1, hx2, hx3]

/-- Consistency of `greenSuperposition` with `sveIntegralOp` on $L^2(\Omega)$. -/
theorem greenSuperposition_sveKernel_ae_eq {Ω : Set ℝ} {r : ℕ}
    (U V : QuasimatrixSpace Ω r) (σ : Fin r → ℝ) (f : L2Space Ω) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
      greenSuperposition Ω (fun x s ↦ ∑ k : Fin r, σ k * V k s * U k x) (⇑f) 0 x =
        (sveIntegralOp U σ V f : L2Space Ω) x := by
  let μ := MeasureTheory.volume.restrict Ω
  have hpoint : ∀ x : ℝ,
      greenSuperposition Ω (fun x s ↦ ∑ k : Fin r, σ k * V k s * U k x) (⇑f) 0 x =
        ∑ k : Fin r, (σ k * ⟪V k, f⟫_ℝ) * U k x := by
    intro x
    rw [greenSuperposition_apply, Pi.zero_apply, add_zero]
    have hcongr : (fun s : ℝ ↦ (∑ k : Fin r, σ k * V k s * U k x) * f s) =
        fun s : ℝ ↦ ∑ k : Fin r, (σ k * U k x) * (V k s * f s) := by
      ext s; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hint : ∀ k : Fin r, Integrable (fun s : ℝ ↦ (σ k * U k x) * (V k s * f s)) μ := by
      intro k
      have hi : Integrable (fun s : ℝ ↦ V k s * f s) μ := by
        simpa [mul_comm] using MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (V k) f
      exact hi.const_mul _
    rw [hcongr, integral_finsetSum Finset.univ fun k _ ↦ hint k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    have hVk : ∫ s : ℝ, V k s * f s ∂μ = ⟪V k, f⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by simp [mul_comm])
    rw [hVk]; ring
  filter_upwards [lp_finset_sum_coeFn_ae (fun k ↦ σ k * ⟪V k, f⟫_ℝ) (fun k ↦ U k)] with x hx
  rw [hpoint x, sveIntegralOp_apply, ← hx]

/-- Analytical relative $L^2(\Omega \times \Omega)$ kernel error (`main.tex:661`). -/
@[nolint defsWithUnderscore]
noncomputable def relativeL2KernelError (Ω : Set ℝ) (G_approx G_exact : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ p : ℝ × ℝ, (G_approx p.1 p.2 - G_exact p.1 p.2) ^ 2
      ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω))) /
    Real.sqrt (∫ p : ℝ × ℝ, (G_exact p.1 p.2) ^ 2
      ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)))

theorem relativeL2KernelError_def (Ω : Set ℝ) (G_approx G_exact : ℝ → ℝ → ℝ) :
    relativeL2KernelError Ω G_approx G_exact =
      Real.sqrt (∫ p : ℝ × ℝ, (G_approx p.1 p.2 - G_exact p.1 p.2) ^ 2
          ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω))) /
        Real.sqrt (∫ p : ℝ × ℝ, (G_exact p.1 p.2) ^ 2
          ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω))) := by rfl

theorem relativeL2KernelError_apply (Ω : Set ℝ) (G_approx G_exact : ℝ → ℝ → ℝ) :
    relativeL2KernelError Ω G_approx G_exact =
      Real.sqrt (∫ p : ℝ × ℝ, (G_approx p.1 p.2 - G_exact p.1 p.2) ^ 2
          ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω))) /
        Real.sqrt (∫ p : ℝ × ℝ, (G_exact p.1 p.2) ^ 2
          ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω))) := by rfl

/-- Nonnegativity of `relativeL2KernelError`. -/
theorem relativeL2KernelError_nonneg (Ω : Set ℝ) (G_approx G_exact : ℝ → ℝ → ℝ) :
    0 ≤ relativeL2KernelError Ω G_approx G_exact :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

@[simp]
theorem relativeL2KernelError_self (Ω : Set ℝ) (G : ℝ → ℝ → ℝ) :
    relativeL2KernelError Ω G G = 0 := by simp [relativeL2KernelError_apply]

/-- Zero analytical relative $L^2$ error whenever $\mathcal{G} = G_{\mathrm{exact}}$ a.e. -/
theorem relativeL2KernelError_eq_zero_of_ae_eq {Ω : Set ℝ} {G_approx G_exact : ℝ → ℝ → ℝ}
    (hae : ∀ᵐ p : ℝ × ℝ
        ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)),
      G_approx p.1 p.2 = G_exact p.1 p.2) :
    relativeL2KernelError Ω G_approx G_exact = 0 := by
  rw [relativeL2KernelError_apply]
  have hzero : (fun p : ℝ × ℝ ↦ (G_approx p.1 p.2 - G_exact p.1 p.2) ^ 2) =ᵐ[
      (MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)]
      fun _ ↦ (0 : ℝ) := by filter_upwards [hae] with p hp; simp [hp]
  rw [integral_congr_ae hzero, integral_zero, Real.sqrt_zero, zero_div]

/-- Exact characterization of zero analytical relative $L^2(\Omega \times \Omega)$ error. -/
theorem relativeL2KernelError_eq_zero_iff {Ω : Set ℝ} {G_approx G_exact : ℝ → ℝ → ℝ}
    (hint : Integrable (fun p : ℝ × ℝ ↦ (G_approx p.1 p.2 - G_exact p.1 p.2) ^ 2)
      ((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)))
    (hpos : 0 < ∫ p : ℝ × ℝ, (G_exact p.1 p.2) ^ 2
      ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω))) :
    relativeL2KernelError Ω G_approx G_exact = 0 ↔
      ∀ᵐ p : ℝ × ℝ
        ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)),
        G_approx p.1 p.2 = G_exact p.1 p.2 := by
  let μ := (MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)
  have hden : Real.sqrt (∫ p : ℝ × ℝ, (G_exact p.1 p.2) ^ 2 ∂μ) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  rw [relativeL2KernelError_apply, div_eq_zero_iff, or_iff_left hden]
  rw [Real.sqrt_eq_zero (integral_nonneg fun _ ↦ sq_nonneg _),
    integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with p hp; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
  · filter_upwards [h] with p hp; simp [hp]

/-- Empirical relative $L^2(\Omega)$ test error (`main.tex:667`, with $100\% = 1$). -/
@[nolint defsWithUnderscore]
noncomputable def empiricalTestError (Ω : Set ℝ) {N : ℕ} (G_approx : ℝ → ℝ → ℝ)
    (H_approx : ℝ → ℝ) (f u : Fin N → ℝ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    Real.sqrt (∫ x in Ω, (greenSuperposition Ω G_approx (f i) H_approx x - u i x) ^ 2) /
      Real.sqrt (∫ x in Ω, (u i x) ^ 2)

theorem empiricalTestError_def (Ω : Set ℝ) {N : ℕ} (G_approx : ℝ → ℝ → ℝ)
    (H_approx : ℝ → ℝ) (f u : Fin N → ℝ → ℝ) :
    empiricalTestError Ω G_approx H_approx f u =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        Real.sqrt (∫ x in Ω, (greenSuperposition Ω G_approx (f i) H_approx x - u i x) ^ 2) /
          Real.sqrt (∫ x in Ω, (u i x) ^ 2) := by rfl

@[simp, grind =]
theorem empiricalTestError_apply (Ω : Set ℝ) {N : ℕ} (G_approx : ℝ → ℝ → ℝ)
    (H_approx : ℝ → ℝ) (f u : Fin N → ℝ → ℝ) :
    empiricalTestError Ω G_approx H_approx f u =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        Real.sqrt (∫ x in Ω, (greenSuperposition Ω G_approx (f i) H_approx x - u i x) ^ 2) /
          Real.sqrt (∫ x in Ω, (u i x) ^ 2) := by rfl

/-- Nonnegativity of `empiricalTestError`. -/
theorem empiricalTestError_nonneg (Ω : Set ℝ) {N : ℕ} (G_approx : ℝ → ℝ → ℝ)
    (H_approx : ℝ → ℝ) (f u : Fin N → ℝ → ℝ) :
    0 ≤ empiricalTestError Ω G_approx H_approx f u := by
  rw [empiricalTestError_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) <| Finset.sum_nonneg fun i _ ↦
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Zero empirical test error when predicted responses agree a.e. on $\Omega$ with `u`. -/
theorem empiricalTestError_eq_zero_of_ae_eq {Ω : Set ℝ} {N : ℕ} {G_approx : ℝ → ℝ → ℝ}
    {H_approx : ℝ → ℝ} {f u : Fin N → ℝ → ℝ}
    (hu : ∀ i : Fin N, greenSuperposition Ω G_approx (f i) H_approx =ᵐ[
      MeasureTheory.volume.restrict Ω] u i) :
    empiricalTestError Ω G_approx H_approx f u = 0 := by
  rw [empiricalTestError_apply]
  have hsum : (∑ i : Fin N,
      Real.sqrt (∫ x in Ω, (greenSuperposition Ω G_approx (f i) H_approx x - u i x) ^ 2) /
        Real.sqrt (∫ x in Ω, (u i x) ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hae : (fun x ↦ (greenSuperposition Ω G_approx (f i) H_approx x - u i x) ^ 2) =ᵐ[
        MeasureTheory.volume.restrict Ω] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hu i] with x hx
      simp only [greenSuperposition_apply] at hx ⊢
      simp [hx]
    rw [integral_congr_ae hae, integral_zero, Real.sqrt_zero, zero_div]
  rw [hsum, mul_zero]

/-- Zero empirical test error when $\mathcal{G} = G_{\mathrm{exact}}$ and
$\mathcal{H} = H_{\mathrm{exact}}$ reproduce all test responses $u_i$. -/
theorem empiricalTestError_eq_zero_of_exact {Ω : Set ℝ} {N : ℕ} {G_exact : ℝ → ℝ → ℝ}
    {H_exact : ℝ → ℝ} {f u : Fin N → ℝ → ℝ}
    (hu : ∀ i : Fin N, ∀ x, u i x = greenSuperposition Ω G_exact (f i) H_exact x) :
    empiricalTestError Ω G_exact H_exact f u = 0 :=
  empiricalTestError_eq_zero_of_ae_eq fun i ↦ Filter.Eventually.of_forall fun x ↦ (hu i x).symm

/-- Exact zero-error characterization for `empiricalTestError` on nondegenerate test responses. -/
theorem empiricalTestError_eq_zero_iff {Ω : Set ℝ} {N : ℕ} [NeZero N]
    {G_approx : ℝ → ℝ → ℝ} {H_approx : ℝ → ℝ} {f u : Fin N → ℝ → ℝ}
    (hint : ∀ i : Fin N, Integrable
      (fun x ↦ (greenSuperposition Ω G_approx (f i) H_approx x - u i x) ^ 2)
      (MeasureTheory.volume.restrict Ω))
    (hpos : ∀ i : Fin N, 0 < ∫ x in Ω, (u i x) ^ 2) :
    empiricalTestError Ω G_approx H_approx f u = 0 ↔
      ∀ i : Fin N, greenSuperposition Ω G_approx (f i) H_approx =ᵐ[
        MeasureTheory.volume.restrict Ω] u i := by
  let μ := MeasureTheory.volume.restrict Ω
  have hN : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [empiricalTestError_apply, mul_eq_zero, or_iff_right hN]
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ Real.sqrt (∫ x, (greenSuperposition Ω G_approx (f i) H_approx x - u i x) ^ 2 ∂μ) /
        Real.sqrt (∫ x, (u i x) ^ 2 ∂μ) := fun i _ ↦
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    have hden : Real.sqrt (∫ x, (u i x) ^ 2 ∂μ) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
    rw [div_eq_zero_iff, or_iff_left hden,
      Real.sqrt_eq_zero (integral_nonneg fun _ ↦ sq_nonneg _),
      integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hint i)] at hi
    filter_upwards [hi] with x hx; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro h i _
    have hae : (fun x ↦ (greenSuperposition Ω G_approx (f i) H_approx x - u i x) ^ 2) =ᵐ[μ]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [h i] with x hx; simp only [greenSuperposition_apply] at hx ⊢; simp [hx]
    rw [integral_congr_ae hae, integral_zero, Real.sqrt_zero, zero_div]

/-! ### Algorithm 2: Manifold interpolation of continuous EGFs -/

/-- Step 1 of Algorithm 2: index minimizing $|\theta_j - \theta_*|$. -/
@[nolint defsWithUnderscore]
noncomputable def closestParamIndex {N : ℕ} [NeZero N] (θ : Fin N → ℝ) (θ_star : ℝ) : Fin N :=
  Classical.choose
    (Finset.exists_min_image Finset.univ (fun j : Fin N ↦ |θ j - θ_star|) Finset.univ_nonempty)

/-- Optimality of `closestParamIndex`: $|\theta_{j_0} - \theta_*| \le |\theta_j - \theta_*|$. -/
theorem closestParam_dist_le {N : ℕ} [NeZero N] (θ : Fin N → ℝ) (θ_star : ℝ) (j : Fin N) :
    |θ (closestParamIndex θ θ_star) - θ_star| ≤ |θ j - θ_star| :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun i : Fin N ↦ |θ i - θ_star|)
      Finset.univ_nonempty)).2 j (Finset.mem_univ j)

theorem closestParam_eq_of_mem {N : ℕ} [NeZero N] (θ : Fin N → ℝ) {j : Fin N} :
    θ (closestParamIndex θ (θ j)) = θ j := by
  have hle := closestParam_dist_le θ (θ j) j
  rw [sub_self, abs_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

@[simp]
theorem closestParamIndex_at_node {N : ℕ} [NeZero N] {θ : Fin N → ℝ}
    (hθ : Function.Injective θ) (j : Fin N) :
    closestParamIndex θ (θ j) = j :=
  hθ (closestParam_eq_of_mem θ)

private lemma greedyMatch_avail_nonempty {K : ℕ} {k : ℕ} (hk : k < K) (f : Fin K → Fin K) :
    (Finset.univ \ (Finset.univ.filter (fun k' : Fin K ↦ (k' : ℕ) < k)).image f).Nonempty := by
  rw [Finset.sdiff_nonempty]
  intro hsub
  set prev := Finset.univ.filter (fun k' : Fin K ↦ (k' : ℕ) < k)
  have himg : prev.image Fin.val ⊆ Finset.range k := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k', hk', rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hk').2
  have hcard_prev : prev.card ≤ k :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm.le.trans
      ((Finset.card_le_card himg).trans_eq (Finset.card_range k))
  have hle : K ≤ k :=
    (Fintype.card_fin K).symm.le.trans
      ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard_prev))
  exact Nat.not_le_of_gt hk hle

private noncomputable def greedyMatchAux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E))
    (k : ℕ) (hk : k < K) : Fin K :=
  let f : Fin K → Fin K := fun k' : Fin K ↦
    if hlt : (k' : ℕ) < k then greedyMatchAux U_j U_0 k'.1 (Nat.lt_trans hlt hk) else k'
  let avail : Finset (Fin K) :=
    Finset.univ \ (Finset.univ.filter (fun k' : Fin K ↦ (k' : ℕ) < k)).image f
  Classical.choose (Finset.exists_max_image avail (fun ℓ ↦ |⟪U_j ℓ, U_0 ⟨k, hk⟩⟫_ℝ|)
    (greedyMatch_avail_nonempty hk f))
termination_by k

/-- Step 2a of Algorithm 2 (`main.tex:506–512`): greedy mode-matching without replacement. -/
@[nolint defsWithUnderscore]
noncomputable def greedyMatch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) (k : Fin K) : Fin K :=
  greedyMatchAux U_j U_0 k.1 k.2

private lemma greedyMatch_used_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) (k : Fin K) :
    (Finset.univ.filter (fun k' : Fin K ↦ (k' : ℕ) < k.1)).image
        (fun k' : Fin K ↦ if hlt : (k' : ℕ) < k.1 then
          greedyMatchAux U_j U_0 k'.1 (Nat.lt_trans hlt k.2) else k') =
      (Finset.univ.filter (· < k)).image (greedyMatch U_j U_0) := by
  ext ℓ
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, ha, ?_⟩
    split_ifs
    rw [greedyMatch]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, ha, ?_⟩
    have ha' : (a : ℕ) < k.1 := ha
    split_ifs
    rw [greedyMatch]

private lemma greedyMatch_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) (k : Fin K) :
    greedyMatch U_j U_0 k ∈
        Finset.univ \ (Finset.univ.filter (· < k)).image (greedyMatch U_j U_0) ∧
      ∀ ℓ ∈ Finset.univ \ (Finset.univ.filter (· < k)).image (greedyMatch U_j U_0),
        |⟪U_j ℓ, U_0 k⟫_ℝ| ≤ |⟪U_j (greedyMatch U_j U_0 k), U_0 k⟫_ℝ| := by
  let f : Fin K → Fin K := fun k' : Fin K ↦
    if hlt : (k' : ℕ) < k.1 then greedyMatchAux U_j U_0 k'.1 (Nat.lt_trans hlt k.2) else k'
  have hspec := Classical.choose_spec
    (Finset.exists_max_image
      (Finset.univ \ (Finset.univ.filter (fun k' : Fin K ↦ (k' : ℕ) < k.1)).image f)
      (fun ℓ ↦ |⟪U_j ℓ, U_0 ⟨k.1, k.2⟩⟫_ℝ|) (greedyMatch_avail_nonempty k.2 f))
  have hunfold : greedyMatch U_j U_0 k = Classical.choose
      (Finset.exists_max_image
        (Finset.univ \ (Finset.univ.filter (fun k' : Fin K ↦ (k' : ℕ) < k.1)).image f)
        (fun ℓ ↦ |⟪U_j ℓ, U_0 ⟨k.1, k.2⟩⟫_ℝ|) (greedyMatch_avail_nonempty k.2 f)) := by
    rw [greedyMatch, greedyMatchAux]
  rw [← hunfold] at hspec
  dsimp only [f] at hspec
  rw [greedyMatch_used_eq U_j U_0 k] at hspec
  simpa only [Fin.eta] using hspec

/-- `greedyMatch U_j U_0 k` never collides with any previously matched index `k' < k`. -/
theorem greedyMatch_not_mem_prev {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) (k : Fin K) :
    greedyMatch U_j U_0 k ∉ (Finset.univ.filter (· < k)).image (greedyMatch U_j U_0) :=
  (Finset.mem_sdiff.mp (greedyMatch_spec U_j U_0 k).1).2

/-- Optimality of `greedyMatch` over all previously unused mode indices. -/
theorem greedyMatch_maximizes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) {k ℓ : Fin K}
    (hℓ : ℓ ∉ (Finset.univ.filter (· < k)).image (greedyMatch U_j U_0)) :
    |⟪U_j ℓ, U_0 k⟫_ℝ| ≤ |⟪U_j (greedyMatch U_j U_0 k), U_0 k⟫_ℝ| :=
  (greedyMatch_spec U_j U_0 k).2 ℓ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ ℓ, hℓ⟩)

/-- Injectivity of `greedyMatch U_j U_0`. -/
theorem greedyMatch_injective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) :
    Function.Injective (greedyMatch U_j U_0) := by
  intro k₁ k₂ heq
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      (greedyMatch_not_mem_prev U_j U_0 k₂)
  · rfl
  · exact absurd (heq.symm ▸ Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)) (greedyMatch_not_mem_prev U_j U_0 k₁)

/-- Bijectivity of `greedyMatch U_j U_0` on `Fin K`. -/
theorem greedyMatch_bijective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) :
    Function.Bijective (greedyMatch U_j U_0) :=
  Finite.injective_iff_bijective.mp (greedyMatch_injective U_j U_0)

/-- The greedy mode-matching permutation $\pi \in S_K$. -/
@[nolint defsWithUnderscore]
noncomputable def greedyMatchPerm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) : Equiv.Perm (Fin K) :=
  Equiv.ofBijective (greedyMatch U_j U_0) (greedyMatch_bijective U_j U_0)

theorem greedyMatchPerm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) :
    greedyMatchPerm U_j U_0 =
      Equiv.ofBijective (greedyMatch U_j U_0) (greedyMatch_bijective U_j U_0) := by rfl

@[simp, grind =]
theorem greedyMatchPerm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) (k : Fin K) :
    greedyMatchPerm U_j U_0 k = greedyMatch U_j U_0 k := by rfl

/-- When matching $U \in S_K(E)$ against itself, `greedyMatch U U = id`. -/
theorem greedyMatch_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} {U : PiLp 2 (fun _ : Fin K ↦ E)} (hU : U ∈ stiefelSet E K) (k : Fin K) :
    greedyMatch U U k = k := by
  have horth := (mem_stiefelSet_iff_orthonormal U).mp hU
  have haux : ∀ n : ℕ, ∀ m : Fin K, m.1 = n → greedyMatch U U m = m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro m rfl
      have hk_not_mem : m ∉ (Finset.univ.filter (· < m)).image (greedyMatch U U) := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨m', hm', heq⟩
        have hm'_lt : m' < m := (Finset.mem_filter.mp hm').2
        rw [ih m'.1 hm'_lt m' rfl] at heq
        exact lt_irrefl m (heq ▸ hm'_lt)
      have hmax := greedyMatch_maximizes U U hk_not_mem
      have hself : ⟪U m, U m⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, horth.1 m, one_pow]
      rw [hself, abs_one] at hmax
      by_contra hne
      have hzero : ⟪U (greedyMatch U U m), U m⟫_ℝ = 0 := horth.2 hne
      rw [hzero, abs_zero] at hmax; linarith
  exact haux k.1 k rfl

@[simp]
theorem greedyMatchPerm_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} {U : PiLp 2 (fun _ : Fin K ↦ E)} (hU : U ∈ stiefelSet E K) :
    greedyMatchPerm U U = 1 :=
  Equiv.ext fun k ↦ greedyMatch_self hU k

/-- Step 2b of Algorithm 2 (`main.tex:523–528`): sign-flip alignment factor in $\{-1, 1\}$. -/
@[nolint defsWithUnderscore]
noncomputable def signAlignFactor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u_j u_0 : E) : ℝ :=
  if ⟪u_j, u_0⟫_ℝ < 0 then -1 else 1

theorem signAlignFactor_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    signAlignFactor (E := E) = fun u_j u_0 ↦ if ⟪u_j, u_0⟫_ℝ < 0 then -1 else 1 := by rfl

@[simp, grind =]
theorem signAlignFactor_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u_j u_0 : E) :
    signAlignFactor u_j u_0 = if ⟪u_j, u_0⟫_ℝ < 0 then -1 else 1 := by rfl

theorem signAlignFactor_eq_one_or_neg_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u_j u_0 : E) :
    signAlignFactor u_j u_0 = 1 ∨ signAlignFactor u_j u_0 = -1 := by
  rw [signAlignFactor_apply]; split_ifs <;> simp

theorem signAlignFactor_sq_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u_j u_0 : E) :
    signAlignFactor u_j u_0 ^ 2 = 1 := by
  rcases signAlignFactor_eq_one_or_neg_one u_j u_0 with h | h <;> rw [h] <;> norm_num

theorem signAlignFactor_mul_inner_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u_j u_0 : E) :
    0 ≤ signAlignFactor u_j u_0 * ⟪u_j, u_0⟫_ℝ := by
  rw [signAlignFactor_apply]
  split_ifs with hlt <;> [nlinarith; (push Not at hlt; nlinarith)]

theorem signAlignFactor_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) :
    signAlignFactor u u = 1 :=
  (signAlignFactor_apply u u).trans (ite_eq_right_iff.mpr fun h ↦
    absurd real_inner_self_nonneg (not_le.mpr h))

/-- Reordered and sign-aligned left singular quasimatrix $\tilde{\mathcal{U}}_j$. -/
@[nolint defsWithUnderscore]
noncomputable def alignedLeft {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) : PiLp 2 (fun _ : Fin K ↦ E) :=
  WithLp.toLp 2 fun k ↦
    signAlignFactor (U_j (greedyMatch U_j U_0 k)) (U_0 k) • U_j (greedyMatch U_j U_0 k)

theorem alignedLeft_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) :
    alignedLeft U_j U_0 = WithLp.toLp 2 fun k ↦
      signAlignFactor (U_j (greedyMatch U_j U_0 k)) (U_0 k) •
        U_j (greedyMatch U_j U_0 k) := by rfl

@[simp, grind =]
theorem alignedLeft_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) (k : Fin K) :
    alignedLeft U_j U_0 k =
      signAlignFactor (U_j (greedyMatch U_j U_0 k)) (U_0 k) •
        U_j (greedyMatch U_j U_0 k) := by rfl

/-- Reordered and sign-aligned right singular quasimatrix $\tilde{\mathcal{V}}_j$. -/
@[nolint defsWithUnderscore]
noncomputable def alignedRight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 V_j : PiLp 2 (fun _ : Fin K ↦ E)) : PiLp 2 (fun _ : Fin K ↦ E) :=
  WithLp.toLp 2 fun k ↦
    signAlignFactor (U_j (greedyMatch U_j U_0 k)) (U_0 k) • V_j (greedyMatch U_j U_0 k)

theorem alignedRight_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 V_j : PiLp 2 (fun _ : Fin K ↦ E)) :
    alignedRight U_j U_0 V_j = WithLp.toLp 2 fun k ↦
      signAlignFactor (U_j (greedyMatch U_j U_0 k)) (U_0 k) •
        V_j (greedyMatch U_j U_0 k) := by rfl

@[simp, grind =]
theorem alignedRight_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 V_j : PiLp 2 (fun _ : Fin K ↦ E)) (k : Fin K) :
    alignedRight U_j U_0 V_j k =
      signAlignFactor (U_j (greedyMatch U_j U_0 k)) (U_0 k) •
        V_j (greedyMatch U_j U_0 k) := by rfl

/-- Reordered singular values $\tilde{\sigma}_{j, k} = \sigma_{j, \pi(k)}$. -/
@[nolint defsWithUnderscore]
noncomputable def alignedSingularValues {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E))
    (σ_j : Fin K → ℝ) (k : Fin K) : ℝ :=
  σ_j (greedyMatch U_j U_0 k)

theorem alignedSingularValues_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) (σ_j : Fin K → ℝ) :
    alignedSingularValues U_j U_0 σ_j = fun k ↦ σ_j (greedyMatch U_j U_0 k) := by rfl

@[simp, grind =]
theorem alignedSingularValues_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) (σ_j : Fin K → ℝ) (k : Fin K) :
    alignedSingularValues U_j U_0 σ_j k = σ_j (greedyMatch U_j U_0 k) := by rfl

theorem alignedLeft_inner_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) (k : Fin K) :
    0 ≤ ⟪alignedLeft U_j U_0 k, U_0 k⟫_ℝ := by
  rw [alignedLeft_apply, real_inner_smul_left]; exact signAlignFactor_mul_inner_nonneg _ _

private lemma perm_sign_mem_stiefelSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (π : Equiv.Perm (Fin K)) (s : Fin K → ℝ)
    (hs : ∀ k, s k ^ 2 = 1) :
    WithLp.toLp 2 (fun k ↦ s k • Φ (π k)) ∈ stiefelSet E K := by
  rw [mem_stiefelSet_iff]
  have hΦorth := mem_stiefelSet_iff.mp hΦ
  ext i j
  rw [outerProd_apply, PiLp.toLp_apply, PiLp.toLp_apply, real_inner_smul_left,
    real_inner_smul_right, Matrix.one_apply]
  have hij := congrFun (congrFun hΦorth (π i)) (π j)
  rw [outerProd_apply, Matrix.one_apply] at hij
  by_cases heq : i = j
  · subst heq
    have h1 : ⟪Φ (π i), Φ (π i)⟫_ℝ = 1 := by simpa using hij
    rw [h1, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simpa [sq] using hs i
  · have hpi : π i ≠ π j := π.injective.ne heq
    have hij0 : ⟪Φ (π i), Φ (π j)⟫_ℝ = 0 := by simpa [hpi] using hij
    simp [heq, hij0]

/-- Reordering and sign-aligning an orthonormal frame preserves $S_K(E)$. -/
theorem alignedLeft_mem_stiefelSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} {U_j : PiLp 2 (fun _ : Fin K ↦ E)} (hU : U_j ∈ stiefelSet E K)
    (U_0 : PiLp 2 (fun _ : Fin K ↦ E)) :
    alignedLeft U_j U_0 ∈ stiefelSet E K := by
  rw [alignedLeft_def]
  exact perm_sign_mem_stiefelSet hU (greedyMatchPerm U_j U_0)
    (fun k ↦ signAlignFactor (U_j (greedyMatch U_j U_0 k)) (U_0 k))
    (fun k ↦ signAlignFactor_sq_eq_one _ _)

/-- Reordering and sign-aligning the right singular frame preserves $S_K(E)$. -/
theorem alignedRight_mem_stiefelSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) {V_j : PiLp 2 (fun _ : Fin K ↦ E)}
    (hV : V_j ∈ stiefelSet E K) :
    alignedRight U_j U_0 V_j ∈ stiefelSet E K := by
  rw [alignedRight_def]
  exact perm_sign_mem_stiefelSet hV (greedyMatchPerm U_j U_0)
    (fun k ↦ signAlignFactor (U_j (greedyMatch U_j U_0 k)) (U_0 k))
    (fun k ↦ signAlignFactor_sq_eq_one _ _)

@[simp]
theorem alignedLeft_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} {U : PiLp 2 (fun _ : Fin K ↦ E)} (hU : U ∈ stiefelSet E K) :
    alignedLeft U U = U := by
  ext k; rw [alignedLeft_apply, greedyMatch_self hU k, signAlignFactor_self, one_smul]

@[simp]
theorem alignedRight_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} {U : PiLp 2 (fun _ : Fin K ↦ E)} (hU : U ∈ stiefelSet E K)
    (V : PiLp 2 (fun _ : Fin K ↦ E)) :
    alignedRight U U V = V := by
  ext k; rw [alignedRight_apply, greedyMatch_self hU k, signAlignFactor_self, one_smul]

@[simp]
theorem alignedSingularValues_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} {U : PiLp 2 (fun _ : Fin K ↦ E)} (hU : U ∈ stiefelSet E K) (σ : Fin K → ℝ) :
    alignedSingularValues U U σ = σ := by
  ext k; rw [alignedSingularValues_apply, greedyMatch_self hU k]

/-- Exact invariance of the pointwise SVE kernel under simultaneous permutation and sign flips. -/
theorem sve_invariant_under_perm_and_sign {α β : Type*} {K : ℕ}
    (U : Fin K → β → ℝ) (σ : Fin K → ℝ) (V : Fin K → α → ℝ)
    (π : Equiv.Perm (Fin K)) (s : Fin K → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1)
    (x : α) (y : β) :
    (∑ k : Fin K, σ (π k) * (s k * U (π k) y) * (s k * V (π k) x)) =
      ∑ k : Fin K, σ k * U k y * V k x := by
  have hterm : ∀ k : Fin K,
      σ (π k) * (s k * U (π k) y) * (s k * V (π k) x) = σ (π k) * U (π k) y * V (π k) x := by
    intro k
    have hs2 : s k * s k = 1 := by rcases hs k with h | h <;> rw [h] <;> norm_num
    calc σ (π k) * (s k * U (π k) y) * (s k * V (π k) x)
        = (s k * s k) * (σ (π k) * U (π k) y * V (π k) x) := by ring
      _ = σ (π k) * U (π k) y * V (π k) x := by rw [hs2, one_mul]
  simp_rw [hterm]
  exact Equiv.sum_comp π (fun k ↦ σ k * U k y * V k x)

/-- Exact invariance of `sveIntegralOp U σ V` under simultaneous permutation and sign flips. -/
theorem sveIntegralOp_invariant_under_perm_and_sign {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (U : PiLp 2 (fun _ : Fin K ↦ E)) (σ : Fin K → ℝ)
    (V : PiLp 2 (fun _ : Fin K ↦ E)) (π : Equiv.Perm (Fin K)) (s : Fin K → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) :
    sveIntegralOp (WithLp.toLp 2 fun k ↦ s k • U (π k)) (σ ∘ π)
        (WithLp.toLp 2 fun k ↦ s k • V (π k)) =
      sveIntegralOp U σ V := by
  ext f
  simp only [sveIntegralOp_apply, Function.comp_apply, real_inner_smul_left, smul_smul]
  have hterm : ∀ k : Fin K,
      (σ (π k) * (s k * ⟪V (π k), f⟫_ℝ) * s k) • U (π k) =
        (σ (π k) * ⟪V (π k), f⟫_ℝ) • U (π k) := by
    intro k
    have hs2 : s k * s k = 1 := by rcases hs k with h | h <;> rw [h] <;> norm_num
    have hcoeff : σ (π k) * (s k * ⟪V (π k), f⟫_ℝ) * s k = σ (π k) * ⟪V (π k), f⟫_ℝ := by
      calc σ (π k) * (s k * ⟪V (π k), f⟫_ℝ) * s k
          = (s k * s k) * (σ (π k) * ⟪V (π k), f⟫_ℝ) := by ring
        _ = σ (π k) * ⟪V (π k), f⟫_ℝ := by rw [hs2, one_mul]
    rw [hcoeff]
  simp_rw [hterm]
  exact Equiv.sum_comp π (fun k ↦ (σ k * ⟪V k, f⟫_ℝ) • U k)

/-- Step 2 of Algorithm 2 preserves `sveIntegralOp` identically. -/
theorem aligned_sveIntegralOp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_j U_0 : PiLp 2 (fun _ : Fin K ↦ E)) (σ_j : Fin K → ℝ)
    (V_j : PiLp 2 (fun _ : Fin K ↦ E)) :
    sveIntegralOp (alignedLeft U_j U_0) (alignedSingularValues U_j U_0 σ_j)
        (alignedRight U_j U_0 V_j) =
      sveIntegralOp U_j σ_j V_j := by
  rw [alignedLeft_def, alignedRight_def, alignedSingularValues_def]
  exact sveIntegralOp_invariant_under_perm_and_sign U_j σ_j V_j (greedyMatchPerm U_j U_0)
    (fun k ↦ signAlignFactor (U_j (greedyMatch U_j U_0 k)) (U_0 k))
    (fun k ↦ signAlignFactor_eq_one_or_neg_one _ _)

/-- Step 3.1 of Algorithm 2 (`main.tex:472–474`): tangent-space lift $P_{U_0}(U_j - U_0)$. -/
@[nolint defsWithUnderscore]
noncomputable def tangentLift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U_0 U_j : PiLp 2 (fun _ : Fin K ↦ E)) : PiLp 2 (fun _ : Fin K ↦ E) :=
  tangentProjCLM U_0 (U_j - U_0)

theorem tangentLift_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (U_0 U_j : PiLp 2 (fun _ : Fin K ↦ E)) :
    tangentLift U_0 U_j = tangentProjCLM U_0 (U_j - U_0) := by rfl

@[simp]
theorem tangentLift_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (U_0 U_j : PiLp 2 (fun _ : Fin K ↦ E)) :
    tangentLift U_0 U_j = tangentProjCLM U_0 (U_j - U_0) := by rfl

theorem tangentLift_eq_tangentProjCLM_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} {U_0 : PiLp 2 (fun _ : Fin K ↦ E)}
    (hU₀ : U_0 ∈ stiefelSet E K) (U_j : PiLp 2 (fun _ : Fin K ↦ E)) :
    tangentLift U_0 U_j = tangentProjCLM U_0 U_j := by
  rw [tangentLift_apply, map_sub, tangentProjCLM_self_of_mem hU₀, sub_zero]

theorem tangentLift_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (U_0 : PiLp 2 (fun _ : Fin K ↦ E)) :
    tangentLift U_0 U_0 = 0 := by simp [tangentLift_apply]

theorem tangentLift_mem_tangentSubmodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} {U_0 : PiLp 2 (fun _ : Fin K ↦ E)}
    (hU₀ : U_0 ∈ stiefelSet E K) (U_j : PiLp 2 (fun _ : Fin K ↦ E)) :
    tangentLift U_0 U_j ∈ tangentSubmodule E K U_0 :=
  tangentProjCLM_mem hU₀ (U_j - U_0)

/-- Vector-valued Lagrange polynomial interpolant $\sum_{j=1}^N \ell_j(\theta_*)\, \Gamma_j$. -/
@[nolint defsWithUnderscore]
noncomputable def lagrangeInterpVec {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (θ : Fin N → ℝ) (Γ : Fin N → V) (θ_star : ℝ) : V :=
  ∑ j : Fin N, (Lagrange.basis Finset.univ θ j).eval θ_star • Γ j

theorem lagrangeInterpVec_def {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (θ : Fin N → ℝ) (Γ : Fin N → V) (θ_star : ℝ) :
    lagrangeInterpVec θ Γ θ_star =
      ∑ j : Fin N, (Lagrange.basis Finset.univ θ j).eval θ_star • Γ j := by rfl

@[simp, grind =]
theorem lagrangeInterpVec_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (θ : Fin N → ℝ) (Γ : Fin N → V) (θ_star : ℝ) :
    lagrangeInterpVec θ Γ θ_star =
      ∑ j : Fin N, (Lagrange.basis Finset.univ θ j).eval θ_star • Γ j := by rfl

theorem lagrangeInterpVec_mem_submodule {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (θ : Fin N → ℝ) {Γ : Fin N → V} {W : Submodule ℝ V} (hΓ : ∀ j : Fin N, Γ j ∈ W)
    (θ_star : ℝ) :
    lagrangeInterpVec θ Γ θ_star ∈ W :=
  Submodule.sum_mem W fun j _ ↦ W.smul_mem _ (hΓ j)

theorem lagrangeInterpVec_at_node {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    {θ : Fin N → ℝ} (hθ : Function.Injective θ) (Γ : Fin N → V) (j : Fin N) :
    lagrangeInterpVec θ Γ (θ j) = Γ j := by
  rw [lagrangeInterpVec_apply, Finset.sum_eq_single j]
  · rw [Lagrange.eval_basis_self hθ.injOn (Finset.mem_univ j), one_smul]
  · intro i _ hij; rw [Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), zero_smul]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Scalar Lagrange polynomial interpolant for singular values. -/
@[nolint defsWithUnderscore]
noncomputable def lagrangeInterpScalar {N : ℕ} (θ σ : Fin N → ℝ) (θ_star : ℝ) : ℝ :=
  ∑ j : Fin N, (Lagrange.basis Finset.univ θ j).eval θ_star * σ j

theorem lagrangeInterpScalar_def {N : ℕ} (θ σ : Fin N → ℝ) (θ_star : ℝ) :
    lagrangeInterpScalar θ σ θ_star =
      ∑ j : Fin N, (Lagrange.basis Finset.univ θ j).eval θ_star * σ j := by rfl

@[simp, grind =]
theorem lagrangeInterpScalar_apply {N : ℕ} (θ σ : Fin N → ℝ) (θ_star : ℝ) :
    lagrangeInterpScalar θ σ θ_star =
      ∑ j : Fin N, (Lagrange.basis Finset.univ θ j).eval θ_star * σ j := by rfl

theorem lagrangeInterpScalar_eq_eval_interpolate {N : ℕ} (θ σ : Fin N → ℝ) (θ_star : ℝ) :
    lagrangeInterpScalar θ σ θ_star =
      (Lagrange.interpolate Finset.univ θ σ).eval θ_star := by
  simp [lagrangeInterpScalar_apply, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    mul_comm]

theorem lagrangeInterpScalar_at_node {N : ℕ} {θ : Fin N → ℝ} (hθ : Function.Injective θ)
    (σ : Fin N → ℝ) (j : Fin N) :
    lagrangeInterpScalar θ σ (θ j) = σ j :=
  lagrangeInterpVec_at_node hθ σ j

theorem lagrangeInterpScalar_const {N : ℕ} [NeZero N] {θ : Fin N → ℝ}
    (hθ : Function.Injective θ) (c θ_star : ℝ) :
    lagrangeInterpScalar θ (fun _ ↦ c) θ_star = c := by
  rw [lagrangeInterpScalar_apply, ← Finset.sum_mul, ← Polynomial.eval_finsetSum,
    Lagrange.sum_basis hθ.injOn Finset.univ_nonempty, Polynomial.eval_one, one_mul]

/-- Interpolated left singular quasimatrix $\mathcal{U}(\cdot; \theta_*)$ (`main.tex:460–488`). -/
@[nolint defsWithUnderscore]
noncomputable def interpLeftQuasimatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N K : ℕ} [NeZero N] (θ : Fin N → ℝ)
    (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E)) (θ_star : ℝ) :
    PiLp 2 (fun _ : Fin K ↦ E) :=
  let j₀ := closestParamIndex θ θ_star
  let U_0 := U j₀
  qfRetraction U_0
    (lagrangeInterpVec θ (fun j ↦ tangentLift U_0 (alignedLeft (U j) U_0)) θ_star)

theorem interpLeftQuasimatrix_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (θ_star : ℝ) :
    interpLeftQuasimatrix θ U θ_star =
      let j₀ := closestParamIndex θ θ_star
      let U_0 := U j₀
      qfRetraction U_0
        (lagrangeInterpVec θ (fun j ↦ tangentLift U_0 (alignedLeft (U j) U_0))
          θ_star) := by rfl

@[simp, grind =]
theorem interpLeftQuasimatrix_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (θ_star : ℝ) (k : Fin K) :
    interpLeftQuasimatrix θ U θ_star k =
      let j₀ := closestParamIndex θ θ_star
      let U_0 := U j₀
      qfRetraction U_0
        (lagrangeInterpVec θ (fun j ↦ tangentLift U_0 (alignedLeft (U j) U_0))
          θ_star) k := by rfl

/-- Interpolated right singular quasimatrix $\mathcal{V}(\cdot; \theta_*)$ (`main.tex:460–488`). -/
@[nolint defsWithUnderscore]
noncomputable def interpRightQuasimatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N K : ℕ} [NeZero N] (θ : Fin N → ℝ)
    (U V : Fin N → PiLp 2 (fun _ : Fin K ↦ E)) (θ_star : ℝ) :
    PiLp 2 (fun _ : Fin K ↦ E) :=
  let j₀ := closestParamIndex θ θ_star
  let U_0 := U j₀
  let V_0 := V j₀
  qfRetraction V_0
    (lagrangeInterpVec θ (fun j ↦ tangentLift V_0 (alignedRight (U j) U_0 (V j))) θ_star)

theorem interpRightQuasimatrix_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U V : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (θ_star : ℝ) :
    interpRightQuasimatrix θ U V θ_star =
      let j₀ := closestParamIndex θ θ_star
      let U_0 := U j₀
      let V_0 := V j₀
      qfRetraction V_0
        (lagrangeInterpVec θ (fun j ↦ tangentLift V_0 (alignedRight (U j) U_0 (V j)))
          θ_star) := by rfl

@[simp, grind =]
theorem interpRightQuasimatrix_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N K : ℕ} [NeZero N] (θ : Fin N → ℝ)
    (U V : Fin N → PiLp 2 (fun _ : Fin K ↦ E)) (θ_star : ℝ) (k : Fin K) :
    interpRightQuasimatrix θ U V θ_star k =
      let j₀ := closestParamIndex θ θ_star
      let U_0 := U j₀
      let V_0 := V j₀
      qfRetraction V_0
        (lagrangeInterpVec θ (fun j ↦ tangentLift V_0 (alignedRight (U j) U_0 (V j)))
          θ_star) k := by rfl

/-- Interpolated singular values $\Sigma(\theta_*)$ (`main.tex:476, 512`). -/
@[nolint defsWithUnderscore]
noncomputable def interpSingularValues {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N K : ℕ} [NeZero N] (θ : Fin N → ℝ)
    (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E)) (σ : Fin N → Fin K → ℝ)
    (θ_star : ℝ) (k : Fin K) : ℝ :=
  let j₀ := closestParamIndex θ θ_star
  let U_0 := U j₀
  lagrangeInterpScalar θ (fun j ↦ alignedSingularValues (U j) U_0 (σ j) k) θ_star

theorem interpSingularValues_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (σ : Fin N → Fin K → ℝ) (θ_star : ℝ) :
    interpSingularValues θ U σ θ_star = fun k ↦
      let j₀ := closestParamIndex θ θ_star
      let U_0 := U j₀
      lagrangeInterpScalar θ (fun j ↦ alignedSingularValues (U j) U_0 (σ j) k)
        θ_star := by rfl

@[simp, grind =]
theorem interpSingularValues_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (σ : Fin N → Fin K → ℝ) (θ_star : ℝ) (k : Fin K) :
    interpSingularValues θ U σ θ_star k =
      let j₀ := closestParamIndex θ θ_star
      let U_0 := U j₀
      lagrangeInterpScalar θ (fun j ↦ alignedSingularValues (U j) U_0 (σ j) k)
        θ_star := by rfl

/-- Stiefel manifold preservation for `interpLeftQuasimatrix`. -/
theorem interpLeftQuasimatrix_mem_stiefelSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N K : ℕ} [NeZero N] (θ : Fin N → ℝ)
    {U : Fin N → PiLp 2 (fun _ : Fin K ↦ E)} {θ_star : ℝ}
    (hU : U (closestParamIndex θ θ_star) ∈ stiefelSet E K) :
    interpLeftQuasimatrix θ U θ_star ∈ stiefelSet E K := by
  rw [interpLeftQuasimatrix_def]
  exact qfRetraction_mem_stiefelSet hU
    (lagrangeInterpVec_mem_submodule θ
      (fun j ↦ tangentLift_mem_tangentSubmodule hU (alignedLeft (U j) _)) θ_star)

/-- Stiefel manifold preservation for `interpRightQuasimatrix`. -/
theorem interpRightQuasimatrix_mem_stiefelSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N K : ℕ} [NeZero N] (θ : Fin N → ℝ)
    (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E)) {V : Fin N → PiLp 2 (fun _ : Fin K ↦ E)}
    {θ_star : ℝ} (hV : V (closestParamIndex θ θ_star) ∈ stiefelSet E K) :
    interpRightQuasimatrix θ U V θ_star ∈ stiefelSet E K := by
  rw [interpRightQuasimatrix_def]
  exact qfRetraction_mem_stiefelSet hV
    (lagrangeInterpVec_mem_submodule θ
      (fun j ↦ tangentLift_mem_tangentSubmodule hV (alignedRight (U j) _ (V j))) θ_star)

/-- Exact node reproduction for `interpLeftQuasimatrix` at $\theta_* = \theta_j$. -/
theorem interpLeftQuasimatrix_at_node {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N K : ℕ} [NeZero N] {θ : Fin N → ℝ}
    (hθ : Function.Injective θ) {U : Fin N → PiLp 2 (fun _ : Fin K ↦ E)} {j : Fin N}
    (hU : U j ∈ stiefelSet E K) :
    interpLeftQuasimatrix θ U (θ j) = U j := by
  rw [interpLeftQuasimatrix_def]; dsimp only
  rw [closestParamIndex_at_node hθ j, lagrangeInterpVec_at_node hθ, alignedLeft_self hU,
    tangentLift_self, qfRetraction_zero hU]

/-- Exact node reproduction for `interpRightQuasimatrix` at $\theta_* = \theta_j$. -/
theorem interpRightQuasimatrix_at_node {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N K : ℕ} [NeZero N] {θ : Fin N → ℝ}
    (hθ : Function.Injective θ) {U V : Fin N → PiLp 2 (fun _ : Fin K ↦ E)} {j : Fin N}
    (hU : U j ∈ stiefelSet E K) (hV : V j ∈ stiefelSet E K) :
    interpRightQuasimatrix θ U V (θ j) = V j := by
  rw [interpRightQuasimatrix_def]; dsimp only
  rw [closestParamIndex_at_node hθ j, lagrangeInterpVec_at_node hθ, alignedRight_self hU,
    tangentLift_self, qfRetraction_zero hV]

/-- Exact node reproduction for `interpSingularValues` at $\theta_* = \theta_j$. -/
theorem interpSingularValues_at_node {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] {θ : Fin N → ℝ} (hθ : Function.Injective θ)
    {U : Fin N → PiLp 2 (fun _ : Fin K ↦ E)} (σ : Fin N → Fin K → ℝ) {j : Fin N}
    (hU : U j ∈ stiefelSet E K) :
    interpSingularValues θ U σ (θ j) = σ j := by
  ext k; rw [interpSingularValues_apply]; dsimp only
  rw [closestParamIndex_at_node hθ j, lagrangeInterpScalar_at_node hθ _ j,
    alignedSingularValues_apply, greedyMatch_self hU k]

/-- Exact operator reproduction at every distinct training parameter node $\theta_j$. -/
theorem interpSVEIntegralOp_at_node {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] {θ : Fin N → ℝ} (hθ : Function.Injective θ)
    {U V : Fin N → PiLp 2 (fun _ : Fin K ↦ E)} (σ : Fin N → Fin K → ℝ) {j : Fin N}
    (hU : U j ∈ stiefelSet E K) (hV : V j ∈ stiefelSet E K) :
    sveIntegralOp (interpLeftQuasimatrix θ U (θ j)) (interpSingularValues θ U σ (θ j))
        (interpRightQuasimatrix θ U V (θ j)) =
      sveIntegralOp (U j) (σ j) (V j) := by
  rw [interpLeftQuasimatrix_at_node hθ hU, interpSingularValues_at_node hθ σ hU,
    interpRightQuasimatrix_at_node hθ hU hV]

/-- Linear-subspace invariance of `interpLeftQuasimatrix` (e.g., Dirichlet BCs). -/
theorem interpLeftQuasimatrix_mem_subspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N K : ℕ} [NeZero N] (θ : Fin N → ℝ)
    {U : Fin N → PiLp 2 (fun _ : Fin K ↦ E)} {W : Submodule ℝ E}
    (hW : ∀ j : Fin N, ∀ k : Fin K, U j k ∈ W) (θ_star : ℝ) (k : Fin K) :
    interpLeftQuasimatrix θ U θ_star k ∈ W := by
  rw [interpLeftQuasimatrix_def]; dsimp only
  set j₀ := closestParamIndex θ θ_star
  refine qfRetraction_mem_subspace (hW j₀) (fun m ↦ ?_) k
  rw [lagrangeInterpVec_apply]
  refine Finset.sum_induction _ (fun v : PiLp 2 (fun _ : Fin K ↦ E) ↦ v m ∈ W)
    (fun a b ha hb ↦ by simpa only [PiLp.add_apply] using W.add_mem ha hb)
    (by simpa only [PiLp.zero_apply] using W.zero_mem) fun j _ ↦ ?_
  rw [PiLp.smul_apply]; refine W.smul_mem _ ?_
  rw [tangentLift_apply, tangentProjCLM_apply, PiLp.sub_apply, PiLp.sub_apply, rightMatMul_apply]
  refine W.sub_mem (W.sub_mem ?_ (hW j₀ m)) (Submodule.sum_mem W fun i _ ↦ W.smul_mem _ (hW j₀ i))
  rw [alignedLeft_apply]
  exact W.smul_mem _ (hW j _)

/-- Step 4 of Algorithm 2 (`main.tex:486`): post-order the interpolated left singular quasimatrix
to match the reference basis $\mathcal{U}(\cdot; \theta_0)$. -/
@[nolint defsWithUnderscore]
noncomputable def alg2Left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (θ_star : ℝ) : PiLp 2 (fun _ : Fin K ↦ E) :=
  let U_star := interpLeftQuasimatrix θ U θ_star
  WithLp.toLp 2 fun k ↦ U_star (greedyMatch U_star (U (closestParamIndex θ θ_star)) k)

theorem alg2Left_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (θ_star : ℝ) :
    alg2Left θ U θ_star =
      let U_star := interpLeftQuasimatrix θ U θ_star
      WithLp.toLp 2 fun k ↦ U_star (greedyMatch U_star (U (closestParamIndex θ θ_star)) k) := by
  rfl

@[simp, grind =]
theorem alg2Left_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (θ_star : ℝ) (k : Fin K) :
    alg2Left θ U θ_star k = interpLeftQuasimatrix θ U θ_star
      (greedyMatch (interpLeftQuasimatrix θ U θ_star)
        (U (closestParamIndex θ θ_star)) k) := by
  rfl

/-- Step 4 of Algorithm 2 (`main.tex:486`): post-order the interpolated right singular quasimatrix
using the left mode matching against $\mathcal{U}(\cdot; \theta_0)$. -/
@[nolint defsWithUnderscore]
noncomputable def alg2Right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U V : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (θ_star : ℝ) : PiLp 2 (fun _ : Fin K ↦ E) :=
  let U_star := interpLeftQuasimatrix θ U θ_star
  let V_star := interpRightQuasimatrix θ U V θ_star
  WithLp.toLp 2 fun k ↦ V_star (greedyMatch U_star (U (closestParamIndex θ θ_star)) k)

theorem alg2Right_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U V : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (θ_star : ℝ) :
    alg2Right θ U V θ_star =
      let U_star := interpLeftQuasimatrix θ U θ_star
      let V_star := interpRightQuasimatrix θ U V θ_star
      WithLp.toLp 2 fun k ↦ V_star (greedyMatch U_star (U (closestParamIndex θ θ_star)) k) := by
  rfl

@[simp, grind =]
theorem alg2Right_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U V : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (θ_star : ℝ) (k : Fin K) :
    alg2Right θ U V θ_star k = interpRightQuasimatrix θ U V θ_star
      (greedyMatch (interpLeftQuasimatrix θ U θ_star)
        (U (closestParamIndex θ θ_star)) k) := by
  rfl

/-- Step 4 of Algorithm 2 (`main.tex:486`): post-order the interpolated singular values to match the
reference basis $\mathcal{U}(\cdot; \theta_0)$. -/
@[nolint defsWithUnderscore]
noncomputable def alg2SingularValues {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (σ : Fin N → Fin K → ℝ) (θ_star : ℝ) (k : Fin K) : ℝ :=
  interpSingularValues θ U σ θ_star
    (greedyMatch (interpLeftQuasimatrix θ U θ_star) (U (closestParamIndex θ θ_star)) k)

theorem alg2SingularValues_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (σ : Fin N → Fin K → ℝ) (θ_star : ℝ) :
    alg2SingularValues θ U σ θ_star = fun k ↦ interpSingularValues θ U σ θ_star
      (greedyMatch (interpLeftQuasimatrix θ U θ_star)
        (U (closestParamIndex θ θ_star)) k) := by
  rfl

@[simp, grind =]
theorem alg2SingularValues_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (σ : Fin N → Fin K → ℝ) (θ_star : ℝ) (k : Fin K) :
    alg2SingularValues θ U σ θ_star k = interpSingularValues θ U σ θ_star
      (greedyMatch (interpLeftQuasimatrix θ U θ_star)
        (U (closestParamIndex θ θ_star)) k) := by
  rfl

/-- Stiefel manifold preservation for the full Algorithm 2 output `alg2Left`. -/
theorem alg2Left_mem_stiefelSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) {U : Fin N → PiLp 2 (fun _ : Fin K ↦ E)}
    {θ_star : ℝ} (hU : U (closestParamIndex θ θ_star) ∈ stiefelSet E K) :
    alg2Left θ U θ_star ∈ stiefelSet E K := by
  rw [alg2Left_def]
  simpa only [one_smul, greedyMatchPerm_apply] using
    perm_sign_mem_stiefelSet (interpLeftQuasimatrix_mem_stiefelSet θ hU)
      (greedyMatchPerm (interpLeftQuasimatrix θ U θ_star) (U (closestParamIndex θ θ_star)))
      (fun _ ↦ 1) (fun _ ↦ by norm_num)

/-- Stiefel manifold preservation for the full Algorithm 2 output `alg2Right`. -/
theorem alg2Right_mem_stiefelSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    {V : Fin N → PiLp 2 (fun _ : Fin K ↦ E)} {θ_star : ℝ}
    (hV : V (closestParamIndex θ θ_star) ∈ stiefelSet E K) :
    alg2Right θ U V θ_star ∈ stiefelSet E K := by
  rw [alg2Right_def]
  simpa only [one_smul, greedyMatchPerm_apply] using
    perm_sign_mem_stiefelSet (interpRightQuasimatrix_mem_stiefelSet θ U hV)
      (greedyMatchPerm (interpLeftQuasimatrix θ U θ_star) (U (closestParamIndex θ θ_star)))
      (fun _ ↦ 1) (fun _ ↦ by norm_num)

/-- Step 4 post-ordering preserves `sveIntegralOp` identically. -/
theorem alg2_sveIntegralOp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) (U V : Fin N → PiLp 2 (fun _ : Fin K ↦ E))
    (σ : Fin N → Fin K → ℝ) (θ_star : ℝ) :
    sveIntegralOp (alg2Left θ U θ_star) (alg2SingularValues θ U σ θ_star)
        (alg2Right θ U V θ_star) =
      sveIntegralOp (interpLeftQuasimatrix θ U θ_star) (interpSingularValues θ U σ θ_star)
        (interpRightQuasimatrix θ U V θ_star) := by
  rw [alg2Left_def, alg2Right_def, alg2SingularValues_def]
  simpa only [one_smul, Function.comp_def, greedyMatchPerm_apply] using
    sveIntegralOp_invariant_under_perm_and_sign (interpLeftQuasimatrix θ U θ_star)
      (interpSingularValues θ U σ θ_star) (interpRightQuasimatrix θ U V θ_star)
      (greedyMatchPerm (interpLeftQuasimatrix θ U θ_star) (U (closestParamIndex θ θ_star)))
      (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)

/-- Exact node reproduction for `alg2Left` at $\theta_* = \theta_j$. -/
theorem alg2Left_at_node {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] {θ : Fin N → ℝ} (hθ : Function.Injective θ)
    {U : Fin N → PiLp 2 (fun _ : Fin K ↦ E)} {j : Fin N} (hU : U j ∈ stiefelSet E K) :
    alg2Left θ U (θ j) = U j := by
  ext k; rw [alg2Left_apply, closestParamIndex_at_node hθ j, interpLeftQuasimatrix_at_node hθ hU,
    greedyMatch_self hU k]

/-- Exact node reproduction for `alg2Right` at $\theta_* = \theta_j$. -/
theorem alg2Right_at_node {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] {θ : Fin N → ℝ} (hθ : Function.Injective θ)
    {U V : Fin N → PiLp 2 (fun _ : Fin K ↦ E)} {j : Fin N}
    (hU : U j ∈ stiefelSet E K) (hV : V j ∈ stiefelSet E K) :
    alg2Right θ U V (θ j) = V j := by
  ext k; rw [alg2Right_apply, closestParamIndex_at_node hθ j, interpLeftQuasimatrix_at_node hθ hU,
    interpRightQuasimatrix_at_node hθ hU hV, greedyMatch_self hU k]

/-- Exact node reproduction for `alg2SingularValues` at $\theta_* = \theta_j$. -/
theorem alg2SingularValues_at_node {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] {θ : Fin N → ℝ} (hθ : Function.Injective θ)
    {U : Fin N → PiLp 2 (fun _ : Fin K ↦ E)} (σ : Fin N → Fin K → ℝ) {j : Fin N}
    (hU : U j ∈ stiefelSet E K) :
    alg2SingularValues θ U σ (θ j) = σ j := by
  ext k; rw [alg2SingularValues_apply, closestParamIndex_at_node hθ j,
    interpLeftQuasimatrix_at_node hθ hU, interpSingularValues_at_node hθ σ hU,
    greedyMatch_self hU k]

/-- Exact operator reproduction for full Algorithm 2 at every training node $\theta_j$. -/
theorem alg2_sveIntegralOp_at_node {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] {θ : Fin N → ℝ} (hθ : Function.Injective θ)
    {U V : Fin N → PiLp 2 (fun _ : Fin K ↦ E)} (σ : Fin N → Fin K → ℝ) {j : Fin N}
    (hU : U j ∈ stiefelSet E K) (hV : V j ∈ stiefelSet E K) :
    sveIntegralOp (alg2Left θ U (θ j)) (alg2SingularValues θ U σ (θ j))
        (alg2Right θ U V (θ j)) = sveIntegralOp (U j) (σ j) (V j) := by
  rw [alg2Left_at_node hθ hU, alg2SingularValues_at_node hθ σ hU, alg2Right_at_node hθ hU hV]

/-- Linear-subspace invariance of `alg2Left` (e.g., Dirichlet boundary conditions). -/
theorem alg2Left_mem_subspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N K : ℕ} [NeZero N] (θ : Fin N → ℝ) {U : Fin N → PiLp 2 (fun _ : Fin K ↦ E)}
    {W : Submodule ℝ E} (hW : ∀ j : Fin N, ∀ k : Fin K, U j k ∈ W) (θ_star : ℝ) (k : Fin K) :
    alg2Left θ U θ_star k ∈ W := by
  rw [alg2Left_apply]; exact interpLeftQuasimatrix_mem_subspace θ hW θ_star _

/-! ### Helmholtz singular value mode-swap threshold -/

/-- Exact $k$-th singular value $\sigma_k(\theta) = 1 / (\theta^2 - (k\pi)^2)$
(`main.tex:504–505`). -/
@[nolint defsWithUnderscore]
noncomputable def helmholtzSingularValue (k : ℕ) (θ : ℝ) : ℝ :=
  1 / (θ ^ 2 - ((k : ℝ) * Real.pi) ^ 2)

theorem helmholtzSingularValue_def (k : ℕ) :
    helmholtzSingularValue k = fun θ : ℝ ↦ 1 / (θ ^ 2 - ((k : ℝ) * Real.pi) ^ 2) := by rfl

@[simp, grind =]
theorem helmholtzSingularValue_apply (k : ℕ) (θ : ℝ) :
    helmholtzSingularValue k θ = 1 / (θ ^ 2 - ((k : ℝ) * Real.pi) ^ 2) := by rfl

/-- Exact Helmholtz mode-swap threshold (`main.tex:505`). -/
theorem helmholtz_mode_swap_iff {θ : ℝ} (hθ : 0 ≤ θ) (hne1 : θ ≠ Real.pi)
    (hne2 : θ ≠ 2 * Real.pi) :
    |helmholtzSingularValue 2 θ| < |helmholtzSingularValue 1 θ| ↔
      θ < Real.sqrt (5 / 2) * Real.pi := by
  have hd1 : θ ^ 2 - Real.pi ^ 2 ≠ 0 := fun h ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h) with rfl | hneg
    · exact hne1 rfl
    · linarith [Real.pi_pos]
  have hd2 : θ ^ 2 - (2 * Real.pi) ^ 2 ≠ 0 := fun h ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h) with rfl | hneg
    · exact hne2 rfl
    · linarith [Real.pi_pos]
  rw [helmholtzSingularValue_apply, helmholtzSingularValue_apply]
  push_cast
  rw [one_mul, one_div, one_div, abs_inv, abs_inv,
    inv_lt_inv₀ (abs_pos.mpr hd2) (abs_pos.mpr hd1), ← sq_lt_sq]
  have hdiff : (θ ^ 2 - Real.pi ^ 2) ^ 2 - (θ ^ 2 - (2 * Real.pi) ^ 2) ^ 2 =
      3 * Real.pi ^ 2 * (2 * θ ^ 2 - 5 * Real.pi ^ 2) := by ring
  have hpi2 : 0 < 3 * Real.pi ^ 2 := by positivity
  have hmul_neg : ∀ a : ℝ, 3 * Real.pi ^ 2 * a < 0 ↔ a < 0 := fun a ↦
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpi2 h⟩
  have hcrit_nonneg : 0 ≤ Real.sqrt (5 / 2) * Real.pi := by positivity
  have hcrit_sq : (Real.sqrt (5 / 2) * Real.pi) ^ 2 = (5 / 2) * Real.pi ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  calc (θ ^ 2 - Real.pi ^ 2) ^ 2 < (θ ^ 2 - (2 * Real.pi) ^ 2) ^ 2
      ↔ 3 * Real.pi ^ 2 * (2 * θ ^ 2 - 5 * Real.pi ^ 2) < 0 := by rw [← sub_lt_zero, hdiff]
    _ ↔ 2 * θ ^ 2 - 5 * Real.pi ^ 2 < 0 := hmul_neg _
    _ ↔ θ ^ 2 < (Real.sqrt (5 / 2) * Real.pi) ^ 2 := by
        rw [hcrit_sq]; constructor <;> intro h <;> linarith
    _ ↔ |θ| < |Real.sqrt (5 / 2) * Real.pi| := sq_lt_sq
    _ ↔ θ < Real.sqrt (5 / 2) * Real.pi := by
        rw [abs_of_nonneg hθ, abs_of_nonneg hcrit_nonneg]

/-- Complementary Helmholtz mode-swap inequality (`main.tex:505`). -/
theorem helmholtz_mode_swap_ge_iff {θ : ℝ} (hθ : 0 ≤ θ) (hne1 : θ ≠ Real.pi)
    (hne2 : θ ≠ 2 * Real.pi) :
    |helmholtzSingularValue 1 θ| ≤ |helmholtzSingularValue 2 θ| ↔
      Real.sqrt (5 / 2) * Real.pi ≤ θ := by
  rw [← not_lt, helmholtz_mode_swap_iff hθ hne1 hne2, not_lt]

/-- At $\theta_{\mathrm{crit}} = \sqrt{5/2}\,\pi$, both Helmholtz modes have magnitude
$2 / (3\pi^2)$. -/
theorem helmholtz_mode_swap_crit :
    |helmholtzSingularValue 1 (Real.sqrt (5 / 2) * Real.pi)| =
        |helmholtzSingularValue 2 (Real.sqrt (5 / 2) * Real.pi)| ∧
      |helmholtzSingularValue 1 (Real.sqrt (5 / 2) * Real.pi)| = 2 / (3 * Real.pi ^ 2) ∧
      |helmholtzSingularValue 2 (Real.sqrt (5 / 2) * Real.pi)| = 2 / (3 * Real.pi ^ 2) := by
  have hsq : (Real.sqrt (5 / 2) * Real.pi) ^ 2 = (5 / 2) * Real.pi ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hd1 : (Real.sqrt (5 / 2) * Real.pi) ^ 2 - (1 * Real.pi) ^ 2 = (3 / 2) * Real.pi ^ 2 := by
    rw [one_mul, hsq]; ring
  have hd2 : (Real.sqrt (5 / 2) * Real.pi) ^ 2 - (2 * Real.pi) ^ 2 = -(3 / 2) * Real.pi ^ 2 := by
    rw [hsq]; ring
  have hv1 : |helmholtzSingularValue 1 (Real.sqrt (5 / 2) * Real.pi)| =
      2 / (3 * Real.pi ^ 2) := by
    rw [helmholtzSingularValue_apply]; push_cast
    rw [hd1, one_div, abs_inv, abs_of_nonneg (by positivity)]; field_simp
  have hv2 : |helmholtzSingularValue 2 (Real.sqrt (5 / 2) * Real.pi)| =
      2 / (3 * Real.pi ^ 2) := by
    rw [helmholtzSingularValue_apply]; push_cast
    rw [hd2, one_div, abs_inv, show |-(3 / 2) * Real.pi ^ 2| = (3 / 2) * Real.pi ^ 2 by
      rw [show -(3 / 2) * Real.pi ^ 2 = -((3 / 2) * Real.pi ^ 2) by ring, abs_neg,
        abs_of_nonneg (by positivity)]]
    field_simp
  exact ⟨hv1.trans hv2.symm, hv1, hv2⟩

/-- Pole locus of $\sigma_k(\theta) = 1 / (\theta^2 - (k\pi)^2)$ for $\theta \ge 0$
(`main.tex:504–505`): the denominator vanishes precisely at the Dirichlet eigenvalues
$\theta = k\pi$ (in particular $\theta = \pi, 2\pi$ for $k = 1, 2$), where the Green's function
does not exist. -/
theorem helmholtzSingularValue_denom_eq_zero_iff (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    θ ^ 2 - ((k : ℝ) * Real.pi) ^ 2 = 0 ↔ θ = (k : ℝ) * Real.pi := by
  rw [sub_eq_zero, sq_eq_sq₀ hθ (mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le)]

/-! ### Poisson closed-form Green's function and boundary value verification -/

/-- Closed-form Dirichlet Green's function $G_{\mathrm{exact}}(x, s) = \min(x, s)(1 - \max(x, s))$
for $-u'' = f$ on $[0, 1]$ (`main.tex:676–689`). -/
@[nolint defsWithUnderscore]
def poissonGreen (x s : ℝ) : ℝ :=
  min x s * (1 - max x s)

theorem poissonGreen_def :
    poissonGreen = fun x s : ℝ ↦ min x s * (1 - max x s) := by rfl

@[simp, grind =]
theorem poissonGreen_apply (x s : ℝ) :
    poissonGreen x s = min x s * (1 - max x s) := by rfl

theorem poissonGreen_eq_ite (x s : ℝ) :
    poissonGreen x s = if x ≤ s then x * (1 - s) else s * (1 - x) := by
  rw [poissonGreen_apply]
  split_ifs with h
  · rw [min_eq_left h, max_eq_right h]
  · have hle : s ≤ x := le_of_not_ge h; rw [min_eq_right hle, max_eq_left hle]

theorem poissonGreen_symm (x s : ℝ) : poissonGreen x s = poissonGreen s x := by
  simp only [poissonGreen_apply, min_comm, max_comm]

theorem poissonGreen_nonneg {x s : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ poissonGreen x s := by
  rw [poissonGreen_apply]
  exact mul_nonneg (le_min hx.1 hs.1) (sub_nonneg.mpr (max_le hx.2 hs.2))

theorem poissonGreen_boundary_zero {x s : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    poissonGreen 0 s = 0 ∧ poissonGreen 1 s = 0 ∧
      poissonGreen x 0 = 0 ∧ poissonGreen x 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [poissonGreen_apply, min_eq_left hs.1]
  · simp [poissonGreen_apply, max_eq_left hs.2]
  · simp [poissonGreen_apply, min_eq_right hx.1]
  · simp [poissonGreen_apply, max_eq_right hx.2]

theorem continuous_poissonGreen : Continuous (fun p : ℝ × ℝ ↦ poissonGreen p.1 p.2) := by
  simp_rw [poissonGreen_apply]
  exact (continuous_fst.min continuous_snd).mul
    (continuous_const.sub (continuous_fst.max continuous_snd))

private lemma poissonGreen_inner_l2_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, poissonGreen x s ^ 2) = x ^ 2 * (1 - x) ^ 2 / 3 := by
  have hcont : Continuous (fun s ↦ poissonGreen x s ^ 2) :=
    ((continuous_const.min continuous_id).mul
      (continuous_const.sub (continuous_const.max continuous_id))).pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)]
  have hleft : (∫ s in (0 : ℝ)..x, poissonGreen x s ^ 2) = (1 - x) ^ 2 * (x ^ 3 / 3) := by
    have hcongr : ∫ s in (0 : ℝ)..x, poissonGreen x s ^ 2 =
        ∫ s in (0 : ℝ)..x, (1 - x) ^ 2 * s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hx.1] at hs; rw [poissonGreen_eq_ite]
      split_ifs with hxs
      · have heq : x = s := le_antisymm hxs hs.2; subst heq; ring
      · ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have hright : (∫ s in x..1, poissonGreen x s ^ 2) = x ^ 2 * ((1 - x) ^ 3 / 3) := by
    have hcongr : ∫ s in x..1, poissonGreen x s ^ 2 =
        ∫ s in x..1, x ^ 2 * (1 - 2 * s + s ^ 2) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hx.2] at hs
      rw [poissonGreen_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have h2 : Continuous (fun s : ℝ ↦ 2 * s) := continuous_const.mul continuous_id
    have h12 : Continuous (fun s : ℝ ↦ (1 : ℝ) - 2 * s) := continuous_const.sub h2
    have hsq : Continuous (fun s : ℝ ↦ s ^ 2) := continuous_pow 2
    rw [intervalIntegral.integral_add (h12.intervalIntegrable x 1) (hsq.intervalIntegrable x 1),
      intervalIntegral.integral_sub intervalIntegrable_const (h2.intervalIntegrable x 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      integral_id, integral_pow]
    congr 1; simp only [smul_eq_mul, mul_one, one_pow, Nat.cast_ofNat]; ring
  rw [hleft, hright]; ring

/-- Exact squared $L^2([0, 1]^2)$ norm $\int_0^1 \int_0^1 G_{\mathrm{exact}}(x, s)^2\,ds\,dx =
\frac{1}{90}$. -/
theorem poissonGreen_l2_norm_sq :
    (∫ x in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, poissonGreen x s ^ 2) = 1 / 90 := by
  have hcongr : ∫ x in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, poissonGreen x s ^ 2 =
      ∫ x in (0 : ℝ)..1, ((1 / 3 : ℝ) * x ^ 2 - (2 / 3 : ℝ) * x ^ 3 + (1 / 3 : ℝ) * x ^ 4) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx; rw [poissonGreen_inner_l2_sq hx]; ring
  rw [hcongr]
  have h1 : IntervalIntegrable (fun x : ℝ ↦ (1 / 3 : ℝ) * x ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ ↦ (2 / 3 : ℝ) * x ^ 3) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun x : ℝ ↦ (1 / 3 : ℝ) * x ^ 4) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

/-- Product-measure form of `poissonGreen_l2_norm_sq` on $[0, 1]^2$. -/
theorem poissonGreen_l2_prod_norm_sq :
    (∫ p : ℝ × ℝ, poissonGreen p.1 p.2 ^ 2
      ∂((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))) = 1 / 90 := by
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ poissonGreen p.1 p.2 ^ 2)
      ((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    exact ((continuous_poissonGreen.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).integrable
  rw [integral_prod (fun p : ℝ × ℝ ↦ poissonGreen p.1 p.2 ^ 2) hint_prod]
  have hinner : ∀ x : ℝ,
      ∫ s, poissonGreen x s ^ 2 ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) =
        ∫ s in (0 : ℝ)..1, poissonGreen x s ^ 2 := fun x ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm
  simp_rw [hinner]
  have houter :
      ∫ x, (∫ s in (0 : ℝ)..1, poissonGreen x s ^ 2)
          ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) =
        ∫ x in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, poissonGreen x s ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm
  rw [houter]
  exact poissonGreen_l2_norm_sq

private lemma continuousOn_stronglyMeasurableAtFilter_nhds {g : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    StronglyMeasurableAtFilter g (𝓝 x) :=
  ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo.mem_nhds hx,
    (hg.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩

private lemma poissonGreen_integral_split {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, poissonGreen y s * f s) =
      (1 - y) * (∫ s in (0 : ℝ)..y, s * f s) + y * (∫ s in y..1, (1 - s) * f s) := by
  have hg_cont : ContinuousOn (fun s ↦ poissonGreen y s * f s) (Set.Icc (0 : ℝ) 1) :=
    ((continuous_const.min continuous_id).mul
      (continuous_const.sub (continuous_const.max continuous_id))).continuousOn.mul hf
  have h0y : IntervalIntegrable (fun s ↦ poissonGreen y s * f s) MeasureTheory.volume 0 y :=
    (hg_cont.mono (Set.uIcc_of_le hy.1 ▸ fun s hs ↦ ⟨hs.1, hs.2.trans hy.2⟩)).intervalIntegrable
  have hy1 : IntervalIntegrable (fun s ↦ poissonGreen y s * f s) MeasureTheory.volume y 1 :=
    (hg_cont.mono (Set.uIcc_of_le hy.2 ▸ fun s hs ↦ ⟨hy.1.trans hs.1, hs.2⟩)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h0y hy1]
  have hleft : (∫ s in (0 : ℝ)..y, poissonGreen y s * f s) =
      (1 - y) * (∫ s in (0 : ℝ)..y, s * f s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hy.1] at hs; rw [poissonGreen_eq_ite]
    split_ifs with hys
    · have heq : y = s := le_antisymm hys hs.2; subst heq; ring
    · ring
  have hright : (∫ s in y..1, poissonGreen y s * f s) = y * (∫ s in y..1, (1 - s) * f s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hy.2] at hs
    rw [poissonGreen_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h]; ring
  rw [hleft, hright]

/-- Exact BVP verification (`main.tex:677–689`): for $f$ continuous on $[0, 1]$,
$u(x) = \int_0^1 G_{\mathrm{exact}}(x, s) f(s)\,ds$ satisfies $u(0) = u(1) = 0$ and $-u'' = f$ on
$(0, 1)$. -/
theorem poissonGreen_integral_solves_bvp {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    let u : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..1, poissonGreen x s * f s
    u 0 = 0 ∧
      u 1 = 0 ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt u ((∫ s in (0 : ℝ)..x, (-s) * f s) + ∫ s in x..1, (1 - s) * f s) x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv u) (-f x) x) := by
  intro u
  have hu0 : u 0 = 0 := by
    dsimp only [u]
    have hcongr : ∫ s in (0 : ℝ)..1, poissonGreen 0 s * f s = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [(poissonGreen_boundary_zero ⟨le_rfl, zero_le_one⟩ hs).1, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  have hu1 : u 1 = 0 := by
    dsimp only [u]
    have hcongr : ∫ s in (0 : ℝ)..1, poissonGreen 1 s * f s = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [(poissonGreen_boundary_zero ⟨le_rfl, zero_le_one⟩ hs).2.1, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  have hg1_cont : ContinuousOn (fun s : ℝ ↦ s * f s) (Set.Icc (0 : ℝ) 1) :=
    continuous_id.continuousOn.mul hf
  have hg2_cont : ContinuousOn (fun s : ℝ ↦ (1 - s) * f s) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.sub continuous_id).continuousOn.mul hf
  have hg_neg_cont : ContinuousOn (fun s : ℝ ↦ (-s) * f s) (Set.Icc (0 : ℝ) 1) :=
    continuous_neg.continuousOn.mul hf
  have hderiv1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt u ((∫ s in (0 : ℝ)..x, (-s) * f s) + ∫ s in x..1, (1 - s) * f s) x := by
    intro x hx
    let A : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, s * f s
    let B : ℝ → ℝ := fun y ↦ ∫ s in y..1, (1 - s) * f s
    have hA_int : IntervalIntegrable (fun s : ℝ ↦ s * f s) MeasureTheory.volume 0 x :=
      (hg1_cont.mono
        (Set.uIcc_of_le hx.1.le ▸ fun s hs ↦ ⟨hs.1, hs.2.trans hx.2.le⟩)).intervalIntegrable
    have hB_int : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * f s) MeasureTheory.volume x 1 :=
      (hg2_cont.mono
        (Set.uIcc_of_le hx.2.le ▸ fun s hs ↦ ⟨hx.1.le.trans hs.1, hs.2⟩)).intervalIntegrable
    have hA_deriv : HasDerivAt A (x * f x) x :=
      intervalIntegral.integral_hasDerivAt_right hA_int
        (continuousOn_stronglyMeasurableAtFilter_nhds hx hg1_cont)
        (hg1_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have hB_deriv : HasDerivAt B (-((1 - x) * f x)) x :=
      intervalIntegral.integral_hasDerivAt_left hB_int
        (continuousOn_stronglyMeasurableAtFilter_nhds hx hg2_cont)
        (hg2_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have h1x_deriv : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hcomb_deriv : HasDerivAt (fun y : ℝ ↦ (1 - y) * A y + y * B y)
        ((-1) * A x + (1 - x) * (x * f x) + (1 * B x + x * (-((1 - x) * f x)))) x :=
      (h1x_deriv.mul hA_deriv).add ((hasDerivAt_id x).mul hB_deriv)
    have hval : (-1) * A x + (1 - x) * (x * f x) + (1 * B x + x * (-((1 - x) * f x))) =
        (∫ s in (0 : ℝ)..x, (-s) * f s) + ∫ s in x..1, (1 - s) * f s := by
      have hneg : (∫ s in (0 : ℝ)..x, (-s) * f s) = -(∫ s in (0 : ℝ)..x, s * f s) := by
        simp_rw [neg_mul]; exact intervalIntegral.integral_neg
      dsimp only [A, B]; rw [hneg]; ring
    have hev : u =ᶠ[𝓝 x] fun y : ℝ ↦ (1 - y) * A y + y * B y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact poissonGreen_integral_split hf ⟨hy.1.le, hy.2.le⟩
    exact (hcomb_deriv.congr_of_eventuallyEq hev).congr_deriv hval
  have hderiv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv u) (-f x) x := by
    intro x hx
    let v : ℝ → ℝ := fun y ↦ (∫ s in (0 : ℝ)..y, (-s) * f s) + ∫ s in y..1, (1 - s) * f s
    have h1_int : IntervalIntegrable (fun s : ℝ ↦ (-s) * f s) MeasureTheory.volume 0 x :=
      (hg_neg_cont.mono
        (Set.uIcc_of_le hx.1.le ▸ fun s hs ↦ ⟨hs.1, hs.2.trans hx.2.le⟩)).intervalIntegrable
    have h2_int : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * f s) MeasureTheory.volume x 1 :=
      (hg2_cont.mono
        (Set.uIcc_of_le hx.2.le ▸ fun s hs ↦ ⟨hx.1.le.trans hs.1, hs.2⟩)).intervalIntegrable
    have hv1 : HasDerivAt (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, (-s) * f s) ((-x) * f x) x :=
      intervalIntegral.integral_hasDerivAt_right h1_int
        (continuousOn_stronglyMeasurableAtFilter_nhds hx hg_neg_cont)
        (hg_neg_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have hv2 : HasDerivAt (fun y : ℝ ↦ ∫ s in y..1, (1 - s) * f s) (-((1 - x) * f x)) x :=
      intervalIntegral.integral_hasDerivAt_left h2_int
        (continuousOn_stronglyMeasurableAtFilter_nhds hx hg2_cont)
        (hg2_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have hev : deriv u =ᶠ[𝓝 x] v := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hderiv1 y hy).deriv
    exact ((hv1.add hv2).congr_of_eventuallyEq hev).congr_deriv (by ring)
  exact ⟨hu0, hu1, hderiv1, hderiv2⟩

/-- Direct second-order ODE form $-u''(x) = f(x)$ on $(0, 1)$. -/
theorem poissonGreen_integral_neg_second_deriv_eq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    -deriv (deriv (fun y ↦ ∫ s in (0 : ℝ)..1, poissonGreen y s * f s)) x = f x := by
  have h2 := (poissonGreen_integral_solves_bvp hf).2.2.2 x hx
  rw [h2.deriv, neg_neg]

end Papers.arxiv_2501_18715
