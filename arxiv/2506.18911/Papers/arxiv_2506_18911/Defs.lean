module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Anikin,
   "Complexity of Radon transforms", arXiv:2506.18911 (v3),
   https://arxiv.org/abs/2506.18911 (DOI: 10.54546/NaturalSciRev.100501).
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.RealPlanar

/-!
# Canonical Definitions for Radon Transform Complexity (`arXiv:2506.18911v3`)

Canonical Euclidean carriers, planar Radon and Fourier operators, finite angular integration
measures, quadrant characteristic indicators, and 3D-to-2D hybrid (Wigner-like) transforms for
I. V. Anikin, *Complexity of Radon transforms* (`arXiv:2506.18911v3`, *Natural Sci.Rev.* 2 (2025) 5,
100501).

## Main declarations

- `Papers.«arxiv-2506.18911».radonDir`, `Papers.«arxiv-2506.18911».radonPerp`,
  `Papers.«arxiv-2506.18911».radonCoordLinearIsometry`,
  `Papers.«arxiv-2506.18911».radonCoordLinearEquiv`: planar unit direction
  $\vec{\mathbf{n}}_\varphi = (\cos\varphi, \sin\varphi)$, counterclockwise orthogonal unit
  vector $\vec{\mathbf{n}}_\varphi^\perp$, and measure-preserving orthonormal Radon coordinates
  $(\tau, s) \mapsto \tau\vec{\mathbf{n}}_\varphi + s\vec{\mathbf{n}}_\varphi^\perp$.
- `Papers.«arxiv-2506.18911».radonTransform2D`, `Papers.«arxiv-2506.18911».fourier2D`,
  `Papers.«arxiv-2506.18911».fourier2DPolar`: 2D direct Radon transform
  $\mathcal{R}[f](\tau, \varphi)$ and angular-frequency 2D Fourier transform
  $\mathcal{F}[f](\vec{\mathbf{q}})$ in Cartesian and polar coordinates.
- `Papers.«arxiv-2506.18911».fullAngleMeasure`,
  `Papers.«arxiv-2506.18911».restrictedAngleMeasure`: finite full-circle and restricted angular
  integration measures $d\mu(\varphi)$.
- `Papers.«arxiv-2506.18911».quadrantI`, `Papers.«arxiv-2506.18911».quadrantIII`,
  `Papers.«arxiv-2506.18911».thetaI`, `Papers.«arxiv-2506.18911».thetaIII`,
  `Papers.«arxiv-2506.18911».combinedQuadrant`, `Papers.«arxiv-2506.18911».defectQuadrant`:
  first/third quadrant domains, characteristic indicators $\Theta_I, \Theta_{III}$, combined
  function $G$, and defect decomposition $\tilde{G}$.
- `Papers.«arxiv-2506.18911».euclid3Mk`, `Papers.«arxiv-2506.18911».euclid3ToProdIsometry`,
  `Papers.«arxiv-2506.18911».euclid3ToProdCLE`, `Papers.«arxiv-2506.18911».euclid3ToProd31CLE`,
  `Papers.«arxiv-2506.18911».hybridWigner`, `Papers.«arxiv-2506.18911».discreteHybridWigner`:
  3D-to-2D slice splitting and continuous/discrete hybrid (Wigner-like) transforms $F(x_1, x_2; k)$
  and $\widetilde{F}(x_1, x_2; k)$.

## Source correspondence

- Section 2 (`\label{F-t-1-dir}`, `\label{F-t-4-dir}`, `\label{Inv-F-t-2-2}`): `radonDir`,
  `radonPerp`, `radonCoordLinearEquiv`, `radonTransform2D`, `fourier2D`, `fourier2DPolar`,
  `fullAngleMeasure`.
- Section 3 (`\label{Char-Theta}`, `\label{g1-g2-com}`, `\label{g1-g2-com-W1}`): `quadrantI`,
  `quadrantIII`, `thetaI`, `thetaIII`, `combinedQuadrant`, `defectQuadrant`.
- Sections 4–5 (`\label{S-1}`, `\label{D-F-1}`, `\label{D-F-2}`, `\label{Inv-F-t-2-4-S2}`):
  `euclid3Mk`, `euclid3ToProdCLE`, `euclid3ToProd31CLE`, `restrictedAngleMeasure`,
  `hybridWigner`, `discreteHybridWigner`.
-/

@[expose] public section

namespace Papers.arxiv_2506_18911

open MeasureTheory Real InnerProductSpace
open scoped Real ENNReal FourierTransform

section PlanarGeometry

/-- Planar unit direction vector $\vec{\mathbf{n}}_\varphi = (\cos\varphi, \sin\varphi)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def radonDir (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (MeasureTheory.unitCircleMap φ).1

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».radonDir`. -/
lemma radonDir_def (φ : ℝ) : radonDir φ = (MeasureTheory.unitCircleMap φ).1 := rfl

/-- Zeroth coordinate $\cos\varphi$ of `Papers.«arxiv-2506.18911».radonDir`. -/
@[simp, grind =]
theorem radonDir_ofLp_zero (φ : ℝ) : (radonDir φ).ofLp 0 = Real.cos φ := rfl

/-- First coordinate $\sin\varphi$ of `Papers.«arxiv-2506.18911».radonDir`. -/
@[simp, grind =]
theorem radonDir_ofLp_one (φ : ℝ) : (radonDir φ).ofLp 1 = Real.sin φ := rfl

/-- The direction vector `radonDir φ` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_radonDir (φ : ℝ) : ‖radonDir φ‖ = 1 := by
  simp [radonDir]

/-- Shifting the angle by $\pi$ negates the direction vector:
$\vec{\mathbf{n}}_{\varphi + \pi} = -\vec{\mathbf{n}}_\varphi$. -/
@[simp]
theorem radonDir_add_pi (φ : ℝ) : radonDir (φ + Real.pi) = -radonDir φ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Periodicity of the planar unit direction under shifts by $2\pi$. -/
@[simp]
theorem radonDir_add_two_pi (φ : ℝ) : radonDir (φ + 2 * Real.pi) = radonDir φ := by
  rw [radonDir_def, MeasureTheory.unitCircleMap_add_two_pi, radonDir_def]

/-- Explicit coordinate formula for the Euclidean inner product against `radonDir φ`. -/
theorem inner_radonDir_eq (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪radonDir φ, x⟫_ℝ = x.ofLp 0 * Real.cos φ + x.ofLp 1 * Real.sin φ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Explicit coordinate formula for the Euclidean inner product `⟪x, radonDir φ⟫_ℝ`. -/
theorem inner_self_radonDir_eq (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, radonDir φ⟫_ℝ = x.ofLp 0 * Real.cos φ + x.ofLp 1 * Real.sin φ := by
  rw [real_inner_comm, inner_radonDir_eq]

/-- Continuity of `radonDir`. -/
theorem continuous_radonDir : Continuous radonDir :=
  continuous_subtype_val.comp MeasureTheory.continuous_unitCircleMap

/-- Measurability of `radonDir`. -/
theorem measurable_radonDir : Measurable radonDir :=
  continuous_radonDir.measurable

/-- Counterclockwise unit normal $\vec{\mathbf{n}}_\varphi^\perp = (-\sin\varphi, \cos\varphi)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def radonPerp (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  MeasureTheory.perpUnit2 (radonDir φ)

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».radonPerp`. -/
lemma radonPerp_def (φ : ℝ) : radonPerp φ = MeasureTheory.perpUnit2 (radonDir φ) := rfl

/-- Zeroth coordinate $-\sin\varphi$ of `Papers.«arxiv-2506.18911».radonPerp`. -/
@[simp, grind =]
theorem radonPerp_ofLp_zero (φ : ℝ) : (radonPerp φ).ofLp 0 = -Real.sin φ := rfl

/-- First coordinate $\cos\varphi$ of `Papers.«arxiv-2506.18911».radonPerp`. -/
@[simp, grind =]
theorem radonPerp_ofLp_one (φ : ℝ) : (radonPerp φ).ofLp 1 = Real.cos φ := rfl

/-- The perpendicular vector `radonPerp φ` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_radonPerp (φ : ℝ) : ‖radonPerp φ‖ = 1 := by
  simp [radonPerp]

/-- Orthogonality $\langle \vec{\mathbf{n}}_\varphi^\perp, \vec{\mathbf{n}}_\varphi \rangle = 0$. -/
@[simp, grind =]
theorem inner_radonPerp_radonDir (φ : ℝ) : ⟪radonPerp φ, radonDir φ⟫_ℝ = 0 :=
  MeasureTheory.inner_perpUnit2_left (radonDir φ)

/-- Orthogonality $\langle \vec{\mathbf{n}}_\varphi, \vec{\mathbf{n}}_\varphi^\perp \rangle = 0$. -/
@[simp, grind =]
theorem inner_radonDir_radonPerp (φ : ℝ) : ⟪radonDir φ, radonPerp φ⟫_ℝ = 0 :=
  MeasureTheory.inner_perpUnit2_right (radonDir φ)

/-- Shifting the angle by $\pi$ negates `radonPerp`:
$\vec{\mathbf{n}}_{\varphi + \pi}^\perp = -\vec{\mathbf{n}}_\varphi^\perp$. -/
@[simp]
theorem radonPerp_add_pi (φ : ℝ) : radonPerp (φ + Real.pi) = -radonPerp φ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Periodicity of `radonPerp` under shifts by $2\pi$. -/
@[simp]
theorem radonPerp_add_two_pi (φ : ℝ) : radonPerp (φ + 2 * Real.pi) = radonPerp φ := by
  rw [radonPerp_def, radonDir_add_two_pi, radonPerp_def]

/-- Continuity of `radonPerp`. -/
theorem continuous_radonPerp : Continuous radonPerp :=
  MeasureTheory.continuous_perpUnit2.comp continuous_radonDir

/-- Linear isometry equivalence `WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` sending
`(τ, s)` to `τ • radonDir φ + s • radonPerp φ`. -/
noncomputable def radonCoordLinearIsometry (φ : ℝ) :
    WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun ts := (WithLp.ofLp ts).1 • radonDir φ + (WithLp.ofLp ts).2 • radonPerp φ
  map_add' p q := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' c p := by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul,
      RingHom.id_apply, smul_add]
  invFun x := WithLp.toLp 2 (⟪x, radonDir φ⟫_ℝ, ⟪x, radonPerp φ⟫_ℝ)
  left_inv ts := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_ <;> simp [inner_add_left, inner_smul_left]
  right_inv x := by
    ext i
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, radonDir_ofLp_zero, radonDir_ofLp_one, radonPerp_ofLp_zero,
        radonPerp_ofLp_one, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    · linear_combination x.ofLp 0 * Real.cos_sq_add_sin_sq φ
    · linear_combination x.ofLp 1 * Real.cos_sq_add_sin_sq φ
  norm_map' ts := by
    have h_orth : ⟪(WithLp.ofLp ts).1 • radonDir φ, (WithLp.ofLp ts).2 • radonPerp φ⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_radonDir_radonPerp,
        mul_zero, mul_zero]
    have h1 : ‖(WithLp.ofLp ts).1 • radonDir φ + (WithLp.ofLp ts).2 • radonPerp φ‖ ^ 2 =
        ‖(WithLp.ofLp ts).1‖ ^ 2 + ‖(WithLp.ofLp ts).2‖ ^ 2 := by
      rw [norm_add_sq_real, h_orth, mul_zero, add_zero, norm_smul, norm_smul, norm_radonDir,
        norm_radonPerp, mul_one, mul_one]
    have h2 : ‖ts‖ ^ 2 = ‖(WithLp.ofLp ts).1‖ ^ 2 + ‖(WithLp.ofLp ts).2‖ ^ 2 := by
      simpa using WithLp.prod_norm_sq_eq_of_L2 (x := ts)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

/-- Function-level unfolding of `Papers.«arxiv-2506.18911».radonCoordLinearIsometry`. -/
lemma radonCoordLinearIsometry_def (φ : ℝ) :
    (radonCoordLinearIsometry φ : WithLp 2 (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) =
      fun ts ↦ (WithLp.ofLp ts).1 • radonDir φ + (WithLp.ofLp ts).2 • radonPerp φ := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».radonCoordLinearIsometry`. -/
@[simp, grind =]
theorem radonCoordLinearIsometry_apply (φ : ℝ) (ts : WithLp 2 (ℝ × ℝ)) :
    radonCoordLinearIsometry φ ts =
      (WithLp.ofLp ts).1 • radonDir φ + (WithLp.ofLp ts).2 • radonPerp φ := rfl

/-- Inverse evaluation of `Papers.«arxiv-2506.18911».radonCoordLinearIsometry`. -/
@[simp, grind =]
theorem radonCoordLinearIsometry_symm_apply (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    WithLp.ofLp ((radonCoordLinearIsometry φ).symm x) =
      (⟪x, radonDir φ⟫_ℝ, ⟪x, radonPerp φ⟫_ℝ) := rfl

/-- Continuous $\mathbb{R}$-linear orthonormal Radon coordinate equivalence
`(ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)` sending `(τ, s)` to
`τ • radonDir φ + s • radonPerp φ`. -/
noncomputable def radonCoordLinearEquiv (φ : ℝ) : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.trans
    (radonCoordLinearIsometry φ).toContinuousLinearEquiv

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».radonCoordLinearEquiv`. -/
lemma radonCoordLinearEquiv_def (φ : ℝ) :
    radonCoordLinearEquiv φ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.trans
        (radonCoordLinearIsometry φ).toContinuousLinearEquiv := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».radonCoordLinearEquiv`. -/
@[simp, grind =]
theorem radonCoordLinearEquiv_apply (φ : ℝ) (ts : ℝ × ℝ) :
    radonCoordLinearEquiv φ ts = ts.1 • radonDir φ + ts.2 • radonPerp φ := rfl

/-- Inverse evaluation of `Papers.«arxiv-2506.18911».radonCoordLinearEquiv`. -/
@[simp, grind =]
theorem radonCoordLinearEquiv_symm_apply (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (radonCoordLinearEquiv φ).symm x = (⟪x, radonDir φ⟫_ℝ, ⟪x, radonPerp φ⟫_ℝ) := rfl

/-- Squared Euclidean norm identity `‖τ • n_φ + s • n_φ^⊥‖² = τ² + s²`. -/
theorem norm_radonCoordLinearEquiv_sq (φ τ s : ℝ) :
    ‖radonCoordLinearEquiv φ (τ, s)‖ ^ 2 = τ ^ 2 + s ^ 2 := by
  have h : ‖radonCoordLinearIsometry φ (WithLp.toLp 2 (τ, s))‖ = ‖WithLp.toLp 2 (τ, s)‖ :=
    (radonCoordLinearIsometry φ).norm_map (WithLp.toLp 2 (τ, s))
  have hsq : ‖radonCoordLinearEquiv φ (τ, s)‖ ^ 2 = ‖WithLp.toLp 2 (τ, s)‖ ^ 2 := by
    change ‖radonCoordLinearIsometry φ (WithLp.toLp 2 (τ, s))‖ ^ 2 = _
    rw [h]
  rw [hsq]
  simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 (x := WithLp.toLp 2 (τ, s))

/-- The orthonormal Radon coordinate equivalence `(ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)`
preserves 2D Lebesgue product measure. -/
theorem measurePreserving_radonCoordLinearEquiv (φ : ℝ) :
    MeasurePreserving (radonCoordLinearEquiv φ) (volume.prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  exact (radonCoordLinearIsometry φ).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ ℝ)

/-- The inverse orthonormal Radon coordinate equivalence preserves 2D Lebesgue measure. -/
theorem measurePreserving_radonCoordLinearEquiv_symm (φ : ℝ) :
    MeasurePreserving (radonCoordLinearEquiv φ).symm volume (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (WithLp.volume_preserving_ofLp ℝ ℝ).comp
    (radonCoordLinearIsometry φ).symm.measurePreserving

end PlanarGeometry

section RadonAndFourierOperators

/-- Direct planar Radon transform
$\mathcal{R}[f](\tau, \varphi) = \int_{\mathbb{R}} f(\tau \vec{\mathbf{n}}_\varphi +
s \vec{\mathbf{n}}_\varphi^\perp)\,ds$, specializing `MeasureTheory.radonTransform` to planar unit
directions. -/
noncomputable def radonTransform2D (f : EuclideanSpace ℝ (Fin 2) → ℂ) (τ φ : ℝ) : ℂ :=
  MeasureTheory.radonTransform f (radonDir φ) τ

/-- Function-level unfolding of `Papers.«arxiv-2506.18911».radonTransform2D`. -/
lemma radonTransform2D_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (τ φ : ℝ) :
    radonTransform2D f τ φ = MeasureTheory.radonTransform f (radonDir φ) τ := rfl

/-- Line-integral evaluation
$\mathcal{R}[f](\tau, \varphi) = \int_{\mathbb{R}} f(\tau \vec{\mathbf{n}}_\varphi +
s \vec{\mathbf{n}}_\varphi^\perp)\,ds$. -/
theorem radonTransform2D_eq_integral (f : EuclideanSpace ℝ (Fin 2) → ℂ) (τ φ : ℝ) :
    radonTransform2D f τ φ = ∫ s : ℝ, f (τ • radonDir φ + s • radonPerp φ) :=
  MeasureTheory.radonTransform_two_eq_integral f (radonDir φ) (norm_radonDir φ) τ

/-- Radon coordinate integral evaluation via `radonCoordLinearEquiv`. -/
theorem radonTransform2D_eq_integral_coord (f : EuclideanSpace ℝ (Fin 2) → ℂ) (τ φ : ℝ) :
    radonTransform2D f τ φ = ∫ s : ℝ, f (radonCoordLinearEquiv φ (τ, s)) :=
  radonTransform2D_eq_integral f τ φ

/-- Antipodal symmetry $\mathcal{R}[f](\tau, \varphi + \pi) = \mathcal{R}[f](-\tau, \varphi)$. -/
theorem radonTransform2D_add_pi (f : EuclideanSpace ℝ (Fin 2) → ℂ) (τ φ : ℝ) :
    radonTransform2D f τ (φ + Real.pi) = radonTransform2D f (-τ) φ := by
  rw [radonTransform2D_def, radonDir_add_pi, radonTransform2D_def]
  simpa only [neg_neg] using MeasureTheory.radonTransform_neg f (radonDir φ) (-τ)

/-- $2\pi$-periodicity of `radonTransform2D` in the angle variable. -/
theorem radonTransform2D_add_two_pi (f : EuclideanSpace ℝ (Fin 2) → ℂ) (τ φ : ℝ) :
    radonTransform2D f τ (φ + 2 * Real.pi) = radonTransform2D f τ φ := by
  rw [radonTransform2D_def, radonDir_add_two_pi]; rfl

/-- The 2D Radon transform of the zero function vanishes identically. -/
@[simp]
theorem radonTransform2D_zero (τ φ : ℝ) :
    radonTransform2D (0 : EuclideanSpace ℝ (Fin 2) → ℂ) τ φ = 0 :=
  MeasureTheory.radonTransform_zero (radonDir φ) τ

/-- Complex homogeneity of `radonTransform2D`. -/
theorem radonTransform2D_smul (c : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (τ φ : ℝ) :
    radonTransform2D (c • f) τ φ = c * radonTransform2D f τ φ :=
  MeasureTheory.radonTransform_smul c f (radonDir φ) τ

/-- Two-dimensional angular-frequency Fourier transform
$\mathcal{F}[f](\vec{\mathbf{q}}) = \int_{\mathbb{R}^2} e^{-i \langle \vec{\mathbf{q}},
\vec{\mathbf{x}} \rangle} f(\vec{\mathbf{x}})\,d^2\vec{\mathbf{x}}$. -/
noncomputable def fourier2D (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (q : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  MeasureTheory.angularFourierEuclidean f q

/-- Function-level unfolding of `Papers.«arxiv-2506.18911».fourier2D`. -/
lemma fourier2D_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    fourier2D f = MeasureTheory.angularFourierEuclidean f := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».fourier2D`. -/
@[simp, grind =]
theorem fourier2D_apply (f : EuclideanSpace ℝ (Fin 2) → ℂ) (q : EuclideanSpace ℝ (Fin 2)) :
    fourier2D f q = ∫ x : EuclideanSpace ℝ (Fin 2), f x * Complex.exp (-Complex.I * ⟪x, q⟫_ℝ) :=
  rfl

/-- Bridge from `fourier2D` to Mathlib's unitary $2\pi$-normalized Fourier transform `𝓕`. -/
theorem fourier2D_eq_fourier (f : EuclideanSpace ℝ (Fin 2) → ℂ) (q : EuclideanSpace ℝ (Fin 2)) :
    fourier2D f q = 𝓕 f ((2 * Real.pi)⁻¹ • q) :=
  MeasureTheory.angularFourierEuclidean_eq_fourier f q

/-- Polar evaluation of the 2D Fourier transform:
$\mathcal{F}[f](\lambda, \varphi) := \mathcal{F}[f](\lambda \vec{\mathbf{n}}_\varphi)$. -/
noncomputable def fourier2DPolar (f : EuclideanSpace ℝ (Fin 2) → ℂ) (lam φ : ℝ) : ℂ :=
  fourier2D f (lam • radonDir φ)

/-- Function-level unfolding of `Papers.«arxiv-2506.18911».fourier2DPolar`. -/
lemma fourier2DPolar_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (lam φ : ℝ) :
    fourier2DPolar f lam φ = fourier2D f (lam • radonDir φ) := rfl

/-- Full-circle angular integration measure `volume.restrict (Set.Ico 0 (2 * π))` on `ℝ`. -/
noncomputable def fullAngleMeasure : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».fullAngleMeasure`. -/
lemma fullAngleMeasure_def :
    fullAngleMeasure = volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi)) := rfl

instance instIsFiniteMeasureFullAngleMeasure : IsFiniteMeasure fullAngleMeasure := by
  rw [fullAngleMeasure_def]
  exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

/-- Total mass of `fullAngleMeasure` is $2\pi$. -/
theorem fullAngleMeasure_univ :
    fullAngleMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [fullAngleMeasure_def, Measure.restrict_apply .univ, Set.univ_inter, Real.volume_Ico,
    sub_zero]

/-- Integration against `fullAngleMeasure` equals the interval integral over `[0, 2 * π]`. -/
theorem integral_fullAngleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ φ, g φ ∂fullAngleMeasure = ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
  rw [fullAngleMeasure_def,
    Measure.restrict_congr_set (Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc),
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- Restricted-angle finite integration measure `volume.restrict (Set.Icc a b)` on `ℝ`. -/
noncomputable def restrictedAngleMeasure (a b : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc a b)

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».restrictedAngleMeasure`. -/
lemma restrictedAngleMeasure_def (a b : ℝ) :
    restrictedAngleMeasure a b = volume.restrict (Set.Icc a b) := rfl

instance instIsFiniteMeasureRestrictedAngleMeasure (a b : ℝ) :
    IsFiniteMeasure (restrictedAngleMeasure a b) := by
  rw [restrictedAngleMeasure_def]
  exact ⟨by simp⟩

end RadonAndFourierOperators

section Quadrants

/-- First closed quadrant $\Omega_I = \{\vec{\mathbf{x}} \in \mathbb{R}^2 \mid x_1 \ge 0,\;
x_2 \ge 0\}$. -/
def quadrantI : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1}

/-- Third open quadrant $\Omega_{III} = \{\vec{\mathbf{x}} \in \mathbb{R}^2 \mid x_1 < 0,\;
x_2 < 0\}$. -/
def quadrantIII : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x.ofLp 0 < 0 ∧ x.ofLp 1 < 0}

/-- Membership characterization for `Papers.«arxiv-2506.18911».quadrantI`. -/
@[simp, grind =]
theorem mem_quadrantI_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ quadrantI ↔ 0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1 := Iff.rfl

/-- Membership characterization for `Papers.«arxiv-2506.18911».quadrantIII`. -/
@[simp, grind =]
theorem mem_quadrantIII_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ quadrantIII ↔ x.ofLp 0 < 0 ∧ x.ofLp 1 < 0 := Iff.rfl

/-- Measurability of `quadrantI`. -/
theorem measurableSet_quadrantI : MeasurableSet quadrantI := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 := PiLp.continuous_apply 2 _ 1
  exact ((isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)).measurableSet

/-- Measurability of `quadrantIII`. -/
theorem measurableSet_quadrantIII : MeasurableSet quadrantIII := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 := PiLp.continuous_apply 2 _ 1
  exact ((isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)).measurableSet

/-- The first and third quadrants are disjoint. -/
theorem disjoint_quadrantI_quadrantIII : Disjoint quadrantI quadrantIII :=
  Set.disjoint_left.mpr fun _ hxI hxIII ↦ not_lt_of_ge hxI.1 hxIII.1

/-- Characteristic indicator $\Theta_I$ of the first quadrant $\Omega_I$. -/
noncomputable def thetaI (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  quadrantI.indicator (fun _ ↦ (1 : ℂ)) x

/-- Characteristic indicator $\Theta_{III}$ of the third quadrant $\Omega_{III}$. -/
noncomputable def thetaIII (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  quadrantIII.indicator (fun _ ↦ (1 : ℂ)) x

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».thetaI`. -/
lemma thetaI_def : thetaI = quadrantI.indicator (fun _ ↦ (1 : ℂ)) := rfl

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».thetaIII`. -/
lemma thetaIII_def : thetaIII = quadrantIII.indicator (fun _ ↦ (1 : ℂ)) := rfl

/-- Value `thetaI x = 1` when `x ∈ quadrantI`. -/
@[simp]
theorem thetaI_of_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ quadrantI) : thetaI x = 1 :=
  Set.indicator_of_mem hx _

/-- Value `thetaI x = 0` when `x ∉ quadrantI`. -/
@[simp]
theorem thetaI_of_notMem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ quadrantI) : thetaI x = 0 :=
  Set.indicator_of_notMem hx _

/-- Value `thetaIII x = 1` when `x ∈ quadrantIII`. -/
@[simp]
theorem thetaIII_of_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ quadrantIII) : thetaIII x = 1 :=
  Set.indicator_of_mem hx _

/-- Value `thetaIII x = 0` when `x ∉ quadrantIII`. -/
@[simp]
theorem thetaIII_of_notMem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ quadrantIII) : thetaIII x = 0 :=
  Set.indicator_of_notMem hx _

/-- Measurability of `thetaI`. -/
theorem measurable_thetaI : Measurable thetaI :=
  measurable_const.indicator measurableSet_quadrantI

/-- Measurability of `thetaIII`. -/
theorem measurable_thetaIII : Measurable thetaIII :=
  measurable_const.indicator measurableSet_quadrantIII

/-- Pointwise norm bound `‖thetaI x‖ ≤ 1`. -/
theorem norm_thetaI_le_one (x : EuclideanSpace ℝ (Fin 2)) : ‖thetaI x‖ ≤ 1 := by
  by_cases hx : x ∈ quadrantI <;> simp [hx]

/-- Pointwise norm bound `‖thetaIII x‖ ≤ 1`. -/
theorem norm_thetaIII_le_one (x : EuclideanSpace ℝ (Fin 2)) : ‖thetaIII x‖ ≤ 1 := by
  by_cases hx : x ∈ quadrantIII <;> simp [hx]

/-- Combined quadrant function
$G(\vec{\mathbf{x}}) = g_1(\vec{\mathbf{x}})\Theta_I(\vec{\mathbf{x}}) +
g_2(\vec{\mathbf{x}})\Theta_{III}(\vec{\mathbf{x}})$. -/
noncomputable def combinedQuadrant (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  g₁ x * thetaI x + g₂ x * thetaIII x

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».combinedQuadrant`. -/
lemma combinedQuadrant_def (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    combinedQuadrant g₁ g₂ = fun x ↦ g₁ x * thetaI x + g₂ x * thetaIII x := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».combinedQuadrant`. -/
@[simp, grind =]
theorem combinedQuadrant_apply (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    combinedQuadrant g₁ g₂ x = g₁ x * thetaI x + g₂ x * thetaIII x := rfl

/-- Quadrant defect-background combination
$\tilde{G}(\vec{\mathbf{x}}) = (g_1(\vec{\mathbf{x}}) + g_2(\vec{\mathbf{x}}))
\Theta_I(\vec{\mathbf{x}}) + g_2(\vec{\mathbf{x}})\Theta_{III}(\vec{\mathbf{x}})$. -/
noncomputable def defectQuadrant (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (g₁ x + g₂ x) * thetaI x + g₂ x * thetaIII x

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».defectQuadrant`. -/
lemma defectQuadrant_def (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    defectQuadrant g₁ g₂ = fun x ↦ (g₁ x + g₂ x) * thetaI x + g₂ x * thetaIII x := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».defectQuadrant`. -/
@[simp, grind =]
theorem defectQuadrant_apply (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    defectQuadrant g₁ g₂ x = (g₁ x + g₂ x) * thetaI x + g₂ x * thetaIII x := rfl

/-- Relation `defectQuadrant g₁ g₂ = combinedQuadrant (g₁ + g₂) g₂`. -/
theorem defectQuadrant_eq_combinedQuadrant (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    defectQuadrant g₁ g₂ = combinedQuadrant (g₁ + g₂) g₂ := rfl

end Quadrants

section ThreeToTwoAndHybrid

/-- Assemble a 3D Euclidean vector $(x_1, x_2, x_3)$ from planar coordinates
`xy : EuclideanSpace ℝ (Fin 2)` and transverse slice coordinate `x₃ : ℝ`. -/
noncomputable def euclid3Mk (xy : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![xy.ofLp 0, xy.ofLp 1, x₃]

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».euclid3Mk`. -/
lemma euclid3Mk_def (xy : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    euclid3Mk xy x₃ = WithLp.toLp 2 ![xy.ofLp 0, xy.ofLp 1, x₃] := rfl

/-- Zeroth coordinate of `Papers.«arxiv-2506.18911».euclid3Mk`. -/
@[simp, grind =]
theorem euclid3Mk_ofLp_zero (xy : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    (euclid3Mk xy x₃).ofLp 0 = xy.ofLp 0 := rfl

/-- First coordinate of `Papers.«arxiv-2506.18911».euclid3Mk`. -/
@[simp, grind =]
theorem euclid3Mk_ofLp_one (xy : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    (euclid3Mk xy x₃).ofLp 1 = xy.ofLp 1 := rfl

/-- Second coordinate of `Papers.«arxiv-2506.18911».euclid3Mk`. -/
@[simp, grind =]
theorem euclid3Mk_ofLp_two (xy : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    (euclid3Mk xy x₃).ofLp 2 = x₃ := rfl

/-- Linear isometry equivalence
`EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)`
splitting 3D vectors into planar $(x_1, x_2)$ and transverse $x_3$ coordinates. -/
noncomputable def euclid3ToProdIsometry :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) where
  toFun v := WithLp.toLp 2 (WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1], v.ofLp 2)
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (PiLp.ext fun i ↦ ?_) rfl
    fin_cases i <;> rfl
  map_smul' c v := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (PiLp.ext fun i ↦ ?_) rfl
    fin_cases i <;> rfl
  invFun p := euclid3Mk (WithLp.ofLp p).1 (WithLp.ofLp p).2
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (PiLp.ext fun i ↦ ?_) rfl
    fin_cases i <;> rfl
  norm_map' v := by
    have h1 : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs, add_assoc]
    have h2 : ‖WithLp.toLp 2 (WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1], v.ofLp 2)‖ ^ 2 =
        v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 := by
      have hprod := WithLp.prod_norm_sq_eq_of_L2
        (x := WithLp.toLp 2 (WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1], v.ofLp 2))
      have hp1 : ‖WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1]‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      simpa [hp1, Real.norm_eq_abs, sq_abs, add_assoc] using hprod
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h2.trans h1.symm)

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».euclid3ToProdIsometry`. -/
@[simp, grind =]
theorem euclid3ToProdIsometry_apply (v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (euclid3ToProdIsometry v) = (WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1], v.ofLp 2) :=
  rfl

/-- Inverse evaluation of `Papers.«arxiv-2506.18911».euclid3ToProdIsometry`. -/
@[simp, grind =]
theorem euclid3ToProdIsometry_symm_apply
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    euclid3ToProdIsometry.symm p = euclid3Mk (WithLp.ofLp p).1 (WithLp.ofLp p).2 := rfl

/-- Continuous $\mathbb{R}$-linear equivalence
`EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ`. -/
noncomputable def euclid3ToProdCLE :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  euclid3ToProdIsometry.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

/-- Continuous $\mathbb{R}$-linear equivalence
`EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2)` placing the transverse slice
coordinate $x_3$ in the first slot. -/
noncomputable def euclid3ToProd31CLE :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
  euclid3ToProdCLE.trans (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».euclid3ToProdCLE`. -/
@[simp, grind =]
theorem euclid3ToProdCLE_apply (v : EuclideanSpace ℝ (Fin 3)) :
    euclid3ToProdCLE v = (WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1], v.ofLp 2) := rfl

/-- Inverse evaluation of `Papers.«arxiv-2506.18911».euclid3ToProdCLE`. -/
@[simp, grind =]
theorem euclid3ToProdCLE_symm_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    euclid3ToProdCLE.symm p = euclid3Mk p.1 p.2 := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».euclid3ToProd31CLE`. -/
@[simp, grind =]
theorem euclid3ToProd31CLE_apply (v : EuclideanSpace ℝ (Fin 3)) :
    euclid3ToProd31CLE v = (v.ofLp 2, WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1]) := rfl

/-- Inverse evaluation of `Papers.«arxiv-2506.18911».euclid3ToProd31CLE`. -/
@[simp, grind =]
theorem euclid3ToProd31CLE_symm_apply (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    euclid3ToProd31CLE.symm p = euclid3Mk p.2 p.1 := rfl

/-- Squared Euclidean norm identity `‖euclid3Mk xy x₃‖² = ‖xy‖² + x₃²`. -/
theorem norm_sq_euclid3Mk (xy : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    ‖euclid3Mk xy x₃‖ ^ 2 = ‖xy‖ ^ 2 + x₃ ^ 2 := by
  have h1 : ‖euclid3Mk xy x₃‖ ^ 2 = xy.ofLp 0 ^ 2 + xy.ofLp 1 ^ 2 + x₃ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, add_assoc]
  have h2 : ‖xy‖ ^ 2 = xy.ofLp 0 ^ 2 + xy.ofLp 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  linarith

/-- Euclidean inner product identity for `euclid3Mk`. -/
theorem inner_euclid3Mk (xy₁ xy₂ : EuclideanSpace ℝ (Fin 2)) (x₃₁ x₃₂ : ℝ) :
    ⟪euclid3Mk xy₁ x₃₁, euclid3Mk xy₂ x₃₂⟫_ℝ = ⟪xy₁, xy₂⟫_ℝ + x₃₁ * x₃₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm, add_assoc]

/-- The splitting `euclid3ToProdCLE : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ`
preserves Lebesgue volume. -/
theorem measurePreserving_euclid3ToProdCLE :
    MeasurePreserving euclid3ToProdCLE volume (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 2)) ℝ).comp
    euclid3ToProdIsometry.measurePreserving

/-- The inverse splitting `euclid3ToProdCLE.symm` preserves Lebesgue volume. -/
theorem measurePreserving_euclid3ToProdCLE_symm :
    MeasurePreserving euclid3ToProdCLE.symm (volume.prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  exact euclid3ToProdIsometry.symm.measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin 2)) ℝ)

/-- The swapped splitting `euclid3ToProd31CLE` preserves Lebesgue volume. -/
theorem measurePreserving_euclid3ToProd31CLE :
    MeasurePreserving euclid3ToProd31CLE volume (volume.prod volume) :=
  Measure.measurePreserving_swap.comp measurePreserving_euclid3ToProdCLE

/-- The inverse swapped splitting `euclid3ToProd31CLE.symm` preserves Lebesgue volume. -/
theorem measurePreserving_euclid3ToProd31CLE_symm :
    MeasurePreserving euclid3ToProd31CLE.symm (volume.prod volume) volume :=
  measurePreserving_euclid3ToProdCLE_symm.comp Measure.measurePreserving_swap

/-- Continuous hybrid (Wigner-like) function
$F(x_1, x_2; k) = \int_{-\infty}^{+\infty} e^{-i k x_3}\,f(x_1, x_2, x_3)\,dx_3$ associated with a
real-valued 3D outset function $f : \mathbb{R}^3 \to \mathbb{R}$. -/
noncomputable def hybridWigner (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (k : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ x₃ : ℝ, (f (euclid3Mk xy x₃) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (x₃ : ℂ))

/-- Function-level unfolding of `Papers.«arxiv-2506.18911».hybridWigner`. -/
lemma hybridWigner_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℝ) :
    hybridWigner f k = fun xy ↦
      ∫ x₃ : ℝ, (f (euclid3Mk xy x₃) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (x₃ : ℂ)) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».hybridWigner`. -/
@[simp, grind =]
theorem hybridWigner_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (k : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    hybridWigner f k xy =
      ∫ x₃ : ℝ, (f (euclid3Mk xy x₃) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (x₃ : ℂ)) :=
  rfl

/-- Discrete-slice hybrid (Wigner-like) function
$\widetilde{F}(x_1, x_2; k) = \sum_{n=0}^{N-1} e^{-i k x_{3_n}}\,f(x_1, x_2, x_{3_n})$ associated
with $N$ transverse slice positions `zs : Fin N → ℝ`. -/
noncomputable def discreteHybridWigner {N : ℕ} (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (zs : Fin N → ℝ) (k : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ n : Fin N, (f (euclid3Mk xy (zs n)) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (zs n : ℂ))

/-- Function-level unfolding of `Papers.«arxiv-2506.18911».discreteHybridWigner`. -/
lemma discreteHybridWigner_def {N : ℕ} (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (zs : Fin N → ℝ) (k : ℝ) :
    discreteHybridWigner f zs k = fun xy ↦
      ∑ n : Fin N, (f (euclid3Mk xy (zs n)) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (zs n : ℂ)) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».discreteHybridWigner`. -/
@[simp, grind =]
theorem discreteHybridWigner_apply {N : ℕ} (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (zs : Fin N → ℝ) (k : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    discreteHybridWigner f zs k xy =
      ∑ n : Fin N, (f (euclid3Mk xy (zs n)) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (zs n : ℂ)) := rfl

end ThreeToTwoAndHybrid

end Papers.arxiv_2506_18911
