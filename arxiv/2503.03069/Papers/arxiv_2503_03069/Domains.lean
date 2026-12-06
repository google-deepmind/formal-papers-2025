module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "Convergence of Ray- and
   Pixel-Driven Discretization Frameworks in the Strong Operator Topology", arXiv:2503.03069,
   https://arxiv.org/abs/2503.03069v1, DOI: https://doi.org/10.3934/ipi.2026007. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.RealPlanar
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Continuous Radon Domains, Lines, Transforms, and Spatial Pixel Basis

This module sets up the planar continuous Radon geometry (`radonSpatialDomain`, `radonUnitCube`,
`limitedSinogramDomain`, `sinogramDomain`, `radonDir`, `radonPerp`, `radonLineParam`, `radonLine`,
`radonFn`, `limitedBackprojectionFn`, `backprojectionFn`), half-turn angular symmetries, and the
uniform spatial pixel partition and piecewise-constant pixel basis (`gridStep`, `gridCenter`,
`pixelCenter`, `pixelSquare`, `pixelBasis`, `pixelSpan`).

## Main declarations

- **Continuous domains and transforms**: `Papers.«arxiv-2503.03069».radonSpatialDomain`,
  `Papers.«arxiv-2503.03069».radonUnitCube`, `Papers.«arxiv-2503.03069».limitedSinogramDomain`,
  `Papers.«arxiv-2503.03069».sinogramDomain`, `Papers.«arxiv-2503.03069».radonDir`,
  `Papers.«arxiv-2503.03069».radonPerp`, `Papers.«arxiv-2503.03069».radonLineParam`,
  `Papers.«arxiv-2503.03069».radonLine`, `Papers.«arxiv-2503.03069».radonFn`,
  `Papers.«arxiv-2503.03069».limitedBackprojectionFn`, `Papers.«arxiv-2503.03069».backprojectionFn`.
- **Spatial pixel partition and basis**: `Papers.«arxiv-2503.03069».gridStep`,
  `Papers.«arxiv-2503.03069».gridCenter`, `Papers.«arxiv-2503.03069».pixelCenter`,
  `Papers.«arxiv-2503.03069».pixelSquare`, `Papers.«arxiv-2503.03069».pixelBasis`,
  `Papers.«arxiv-2503.03069».pixelSpan`.

## Source correspondence

From `balanced_resolutions.tex`:
- `\label{section_Radon_notation}`, `\label{remark_angular_domain}`,
  `\label{equ_def_radon_transform}`, `\label{equ_def_backprojection}`:
  `radonSpatialDomain`, `radonUnitCube`, `limitedSinogramDomain`, `sinogramDomain`, `radonDir`,
  `radonPerp`, `radonLineParam`, `radonLine`, `radonLine_add_pi`, `radonFn`, `radonFn_add_pi`,
  `limitedBackprojectionFn`, `backprojectionFn`.
- `\label{section_Radon_discretization}` and `\label{remark_using_hausdorff_ae}`:
  `gridStep`, `gridCenter`, `pixelCenter`, `pixelSquare`, `pixelBasis`, `pixelSpan`.
-/

public section

namespace Papers.arxiv_2503_03069

open MeasureTheory InnerProductSpace Real Function
open scoped ENNReal NNReal

section DomainsAndContinuousTransforms

/-- The planar spatial domain $\Omega = B(0, 1) \subset \mathbb{R}^2$. -/
noncomputable def radonSpatialDomain : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1

/-- Definitional unfolding of `radonSpatialDomain`. -/
lemma radonSpatialDomain_def :
    radonSpatialDomain = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

/-- Membership characterization for `radonSpatialDomain`. -/
@[simp, grind =]
theorem mem_radonSpatialDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ radonSpatialDomain ↔ ‖x‖ < 1 := by simp [radonSpatialDomain_def]

/-- Openness of `radonSpatialDomain`. -/
theorem isOpen_radonSpatialDomain : IsOpen radonSpatialDomain := Metric.isOpen_ball

/-- Measurability of `radonSpatialDomain`. -/
theorem measurableSet_radonSpatialDomain : MeasurableSet radonSpatialDomain :=
  Metric.isOpen_ball.measurableSet

/-- The bounding unit square $[-1, 1]^2 \subset \mathbb{R}^2$ partitioned by spatial pixels. -/
def radonUnitCube : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x.ofLp 0 ∈ Set.Icc (-1) 1 ∧ x.ofLp 1 ∈ Set.Icc (-1) 1}

/-- Definitional unfolding of `radonUnitCube`. -/
lemma radonUnitCube_def :
    radonUnitCube = {x : EuclideanSpace ℝ (Fin 2) |
      x.ofLp 0 ∈ Set.Icc (-1) 1 ∧ x.ofLp 1 ∈ Set.Icc (-1) 1} := by rfl

/-- Membership characterization for `radonUnitCube`. -/
@[simp, grind =]
theorem mem_radonUnitCube_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ radonUnitCube ↔ x.ofLp 0 ∈ Set.Icc (-1) 1 ∧ x.ofLp 1 ∈ Set.Icc (-1) 1 := by rfl

/-- The open unit ball $\Omega = B(0, 1)$ is contained in $[-1, 1]^2$. -/
theorem radonSpatialDomain_subset_unitCube : radonSpatialDomain ⊆ radonUnitCube := by
  intro x hx
  rw [mem_radonSpatialDomain_iff] at hx
  have hcoord : ∀ i : Fin 2, |x.ofLp i| ≤ ‖x‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  exact ⟨abs_le.mp ((hcoord 0).trans hx.le), abs_le.mp ((hcoord 1).trans hx.le)⟩

/-- The limited-angle parallel-beam sinogram domain $[a, b) \times (-1, 1)$. -/
def limitedSinogramDomain (a b : ℝ) : Set (ℝ × ℝ) := Set.Ico a b ×ˢ Set.Ioo (-1) 1

/-- Definitional unfolding of `limitedSinogramDomain`. -/
lemma limitedSinogramDomain_def (a b : ℝ) :
    limitedSinogramDomain a b = Set.Ico a b ×ˢ Set.Ioo (-1) 1 := by rfl

/-- Membership characterization for `limitedSinogramDomain`. -/
@[simp, grind =]
theorem mem_limitedSinogramDomain_iff (a b : ℝ) (ps : ℝ × ℝ) :
    ps ∈ limitedSinogramDomain a b ↔ ps.1 ∈ Set.Ico a b ∧ ps.2 ∈ Set.Ioo (-1) 1 := by rfl

/-- Measurability of `limitedSinogramDomain a b`. -/
theorem measurableSet_limitedSinogramDomain (a b : ℝ) :
    MeasurableSet (limitedSinogramDomain a b) := measurableSet_Ico.prod measurableSet_Ioo

/-- The full parallel-beam sinogram domain $\mathcal{S} = [0, \pi) \times (-1, 1)$. -/
noncomputable def sinogramDomain : Set (ℝ × ℝ) := limitedSinogramDomain 0 Real.pi

/-- Definitional unfolding of `sinogramDomain`. -/
lemma sinogramDomain_def : sinogramDomain = limitedSinogramDomain 0 Real.pi := by rfl

/-- Membership characterization for `sinogramDomain`. -/
@[simp, grind =]
theorem mem_sinogramDomain_iff (ps : ℝ × ℝ) :
    ps ∈ sinogramDomain ↔ ps.1 ∈ Set.Ico 0 Real.pi ∧ ps.2 ∈ Set.Ioo (-1) 1 := by rfl

/-- Measurability of `sinogramDomain`. -/
theorem measurableSet_sinogramDomain : MeasurableSet sinogramDomain :=
  measurableSet_limitedSinogramDomain 0 Real.pi

/-- The unit direction vector $\vartheta_\phi = (\cos\phi, \sin\phi) \in \mathbb{R}^2$. -/
noncomputable def radonDir (φ : ℝ) : EuclideanSpace ℝ (Fin 2) := (unitCircleMap φ).1

/-- Definitional unfolding of `radonDir`. -/
lemma radonDir_def (φ : ℝ) : radonDir φ = (unitCircleMap φ).1 := by rfl

/-- The counterclockwise orthogonal unit vector $\vartheta_\phi^\perp = (-\sin\phi, \cos\phi)$. -/
noncomputable def radonPerp (φ : ℝ) : EuclideanSpace ℝ (Fin 2) := perpUnit2 (radonDir φ)

/-- Definitional unfolding of `radonPerp`. -/
lemma radonPerp_def (φ : ℝ) : radonPerp φ = perpUnit2 (radonDir φ) := by rfl

/-- Zeroth coordinate $\cos\phi$ of `radonDir`. -/
@[simp, grind =]
theorem radonDir_ofLp_zero (φ : ℝ) : (radonDir φ).ofLp 0 = Real.cos φ := by rfl

/-- First coordinate $\sin\phi$ of `radonDir`. -/
@[simp, grind =]
theorem radonDir_ofLp_one (φ : ℝ) : (radonDir φ).ofLp 1 = Real.sin φ := by rfl

/-- Zeroth coordinate $-\sin\phi$ of `radonPerp`. -/
@[simp, grind =]
theorem radonPerp_ofLp_zero (φ : ℝ) : (radonPerp φ).ofLp 0 = -Real.sin φ := by rfl

/-- First coordinate $\cos\phi$ of `radonPerp`. -/
@[simp, grind =]
theorem radonPerp_ofLp_one (φ : ℝ) : (radonPerp φ).ofLp 1 = Real.cos φ := by rfl

/-- `radonDir φ` has Euclidean norm $1$. -/
@[simp, grind =]
theorem norm_radonDir (φ : ℝ) : ‖radonDir φ‖ = 1 := by simp [radonDir_def]

/-- `radonPerp φ` has Euclidean norm $1$. -/
@[simp, grind =]
theorem norm_radonPerp (φ : ℝ) : ‖radonPerp φ‖ = 1 := by
  rw [radonPerp_def, norm_perpUnit2, norm_radonDir]

/-- Orthogonality $\langle \vartheta_\phi, \vartheta_\phi^\perp \rangle = 0$. -/
@[simp, grind =]
theorem inner_radonDir_radonPerp (φ : ℝ) : ⟪radonDir φ, radonPerp φ⟫_ℝ = 0 := by
  rw [radonPerp_def, inner_perpUnit2_right]

/-- Orthogonality $\langle \vartheta_\phi^\perp, \vartheta_\phi \rangle = 0$. -/
@[simp, grind =]
theorem inner_radonPerp_radonDir (φ : ℝ) : ⟪radonPerp φ, radonDir φ⟫_ℝ = 0 := by
  rw [radonPerp_def, inner_perpUnit2_left]

/-- Half-turn symmetry $\vartheta_{\phi + \pi} = -\vartheta_\phi$. -/
theorem radonDir_add_pi (φ : ℝ) : radonDir (φ + Real.pi) = -radonDir φ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Half-turn symmetry $\vartheta_{\phi + \pi}^\perp = -\vartheta_\phi^\perp$. -/
theorem radonPerp_add_pi (φ : ℝ) : radonPerp (φ + Real.pi) = -radonPerp φ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- $1$-Lipschitz bound $\|\vartheta_\phi - \vartheta_\psi\| \le |\phi - \psi|$. -/
theorem norm_radonDir_sub_le (φ ψ : ℝ) : ‖radonDir φ - radonDir ψ‖ ≤ |φ - ψ| := by
  have hsq : ‖radonDir φ - radonDir ψ‖ ^ 2 = 4 * Real.sin ((φ - ψ) / 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, radonDir_ofLp_zero,
      radonDir_ofLp_one]
    rw [Real.cos_sub_cos, Real.sin_sub_sin]
    have h1 := Real.sin_sq_add_cos_sq ((φ + ψ) / 2)
    nlinarith [sq_nonneg (Real.sin ((φ - ψ) / 2))]
  have hle : 4 * Real.sin ((φ - ψ) / 2) ^ 2 ≤ |φ - ψ| ^ 2 := by
    have hsin : |Real.sin ((φ - ψ) / 2)| ≤ |(φ - ψ) / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin ((φ - ψ) / 2) ^ 2 ≤ ((φ - ψ) / 2) ^ 2 := by
      rw [← sq_abs, ← sq_abs ((φ - ψ) / 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin ((φ - ψ) / 2))]) hsin
    rw [sq_abs]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (hsq.le.trans hle)

/-- $1$-Lipschitz bound $\|\vartheta_\phi^\perp - \vartheta_\psi^\perp\| \le |\phi - \psi|$. -/
theorem norm_radonPerp_sub_le (φ ψ : ℝ) : ‖radonPerp φ - radonPerp ψ‖ ≤ |φ - ψ| := by
  have hsq : ‖radonPerp φ - radonPerp ψ‖ ^ 2 = ‖radonDir φ - radonDir ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, radonPerp_ofLp_zero,
      radonPerp_ofLp_one, radonDir_ofLp_zero, radonDir_ofLp_one]
    ring
  rw [((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)]
  exact norm_radonDir_sub_le φ ψ

/-- Arclength parametrization $t \mapsto s \vartheta_\phi + t \vartheta_\phi^\perp$ of
$L_{\phi, s}$. -/
noncomputable def radonLineParam (φ s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  s • radonDir φ + t • radonPerp φ

/-- Definitional unfolding of `radonLineParam`. -/
lemma radonLineParam_def (φ s : ℝ) :
    radonLineParam φ s = fun t ↦ s • radonDir φ + t • radonPerp φ := by rfl

/-- Pointwise evaluation of `radonLineParam`. -/
@[simp, grind =]
theorem radonLineParam_apply (φ s t : ℝ) :
    radonLineParam φ s t = s • radonDir φ + t • radonPerp φ := by rfl

/-- The affine line $L_{\phi, s} = \{x \in \mathbb{R}^2 \mid \langle x, \vartheta_\phi \rangle =
s\}$. -/
def radonLine (φ s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | ⟪x, radonDir φ⟫_ℝ = s}

/-- Definitional unfolding of `radonLine`. -/
lemma radonLine_def (φ s : ℝ) :
    radonLine φ s = {x : EuclideanSpace ℝ (Fin 2) | ⟪x, radonDir φ⟫_ℝ = s} := by rfl

/-- Membership characterization for `radonLine`. -/
@[simp, grind =]
theorem mem_radonLine_iff (φ s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ radonLine φ s ↔ ⟪x, radonDir φ⟫_ℝ = s := by rfl

/-- `radonLineParam φ s` is an isometry $\mathbb{R} \to \mathbb{R}^2$. -/
theorem isometry_radonLineParam (φ s : ℝ) : Isometry (radonLineParam φ s) := by
  refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, radonLineParam_apply, radonLineParam_apply]
  have hsub : s • radonDir φ + t₁ • radonPerp φ - (s • radonDir φ + t₂ • radonPerp φ) =
      (t₁ - t₂) • radonPerp φ := by rw [sub_smul]; abel
  rw [hsub, norm_smul, norm_radonPerp, mul_one, Real.norm_eq_abs]

/-- $L_{\phi, s}$ coincides with the image of `radonLineParam φ s`. -/
theorem radonLine_eq_range (φ s : ℝ) : radonLine φ s = Set.range (radonLineParam φ s) := by
  ext x
  constructor
  · intro hx
    have hx' : ⟪x, radonDir φ⟫_ℝ = s := (mem_radonLine_iff φ s x).mp hx
    have hsub : x - s • radonDir φ ∈ orthogonalHyperplane (radonDir φ) := by
      rw [mem_orthogonalHyperplane_iff, inner_sub_left, hx', inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_radonDir, one_pow, mul_one,
        sub_self]
    let e := orthogonalHyperplaneEquivReal (radonDir φ) (norm_radonDir φ)
    let t : ℝ := e.symm ⟨x - s • radonDir φ, hsub⟩
    have ht_raw := congrArg Subtype.val (e.apply_symm_apply ⟨x - s • radonDir φ, hsub⟩)
    have ht : t • radonPerp φ = x - s • radonDir φ := by
      simpa only [e, t, radonPerp_def, orthogonalHyperplaneEquivReal_apply] using ht_raw
    exact ⟨t, by rw [radonLineParam_apply, ht, add_sub_cancel]⟩
  · rintro ⟨t, rfl⟩
    rw [mem_radonLine_iff, radonLineParam_apply, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_radonDir,
      one_pow, mul_one, inner_radonPerp_radonDir, mul_zero, add_zero]

/-- Antipodal line symmetry $L_{\phi + \pi, s} = L_{\phi, -s}$. -/
theorem radonLine_add_pi (φ s : ℝ) : radonLine (φ + Real.pi) s = radonLine φ (-s) := by
  ext x; simp only [mem_radonLine_iff, radonDir_add_pi, inner_neg_right]
  constructor <;> intro h <;> linarith

/-- Antipodal line symmetry $L_{\phi + \pi, -s} = L_{\phi, s}$. -/
theorem radonLine_add_pi_neg (φ s : ℝ) : radonLine (φ + Real.pi) (-s) = radonLine φ s := by
  simpa using radonLine_add_pi φ (-s)

/-- $1$-dimensional Hausdorff measure on $L_{\phi, s} \cap Z$ equals Lebesgue measure of the
parameter preimage. -/
theorem hausdorffMeasure_radonLine_inter (φ s : ℝ) (Z : Set (EuclideanSpace ℝ (Fin 2))) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) (radonLine φ s ∩ Z) =
      volume {t : ℝ | radonLineParam φ s t ∈ Z} := by
  rw [Set.inter_comm, radonLine_eq_range, ← Set.image_preimage_eq_inter_range,
    (isometry_radonLineParam φ s).hausdorffMeasure_image (Or.inl zero_le_one),
    MeasureTheory.hausdorffMeasure_real]
  rfl

/-- Function-level planar Radon transform defined as the $\mathcal{H}^1$-integral over $L_{\phi,s}$:
$R f(\phi, s) = \int_{L_{\phi, s}} f(x)\,d\mathcal{H}^1(x)$. -/
noncomputable def radonFn (f : EuclideanSpace ℝ (Fin 2) → ℝ) (φ s : ℝ) : ℝ :=
  ∫ x in radonLine φ s, f x ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `radonFn`. -/
lemma radonFn_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (φ : ℝ) :
    radonFn f φ = fun s ↦
      ∫ x in radonLine φ s, f x ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) := by rfl

/-- Pointwise evaluation of `radonFn`. -/
@[simp, grind =]
theorem radonFn_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (φ s : ℝ) :
    radonFn f φ s = ∫ x in radonLine φ s, f x ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Reduction of the Hausdorff line integral `radonFn` to the parametric Lebesgue integral along
$t \mapsto s\vartheta_\phi + t\vartheta_\phi^\perp$. -/
theorem radonFn_eq_integral_lineParam (f : EuclideanSpace ℝ (Fin 2) → ℝ) (φ s : ℝ) :
    radonFn f φ s = ∫ t : ℝ, f (s • radonDir φ + t • radonPerp φ) := by
  have hiso := isometry_radonLineParam φ s
  have hmap : Measure.map (radonLineParam φ s) volume =
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (radonLine φ s) := by
    rw [← MeasureTheory.hausdorffMeasure_real, hiso.map_hausdorffMeasure (Or.inl zero_le_one),
      radonLine_eq_range]
  rw [radonFn_apply, ← hmap, hiso.isClosedEmbedding.measurableEmbedding.integral_map]
  simp only [radonLineParam_apply]

/-- Identification of `radonFn` with `realRadonTransform` via `unitCircleMap`. -/
theorem radonFn_eq_realRadonTransform (f : EuclideanSpace ℝ (Fin 2) → ℝ) (φ s : ℝ) :
    radonFn f φ s = realRadonTransform f (unitCircleMap φ) s := by
  rw [radonFn_eq_integral_lineParam, realRadonTransform_apply]
  simp only [radonDir_def, radonPerp_def]

/-- Antipodal symmetry $R f(\phi + \pi, s) = R f(\phi, -s)$ of `radonFn`. -/
theorem radonFn_add_pi (f : EuclideanSpace ℝ (Fin 2) → ℝ) (φ s : ℝ) :
    radonFn f (φ + Real.pi) s = radonFn f φ (-s) := by
  rw [radonFn_apply, radonFn_apply, radonLine_add_pi]

/-- Antipodal symmetry $R f(\phi + \pi, -s) = R f(\phi, s)$ of `radonFn`. -/
theorem radonFn_add_pi_neg (f : EuclideanSpace ℝ (Fin 2) → ℝ) (φ s : ℝ) :
    radonFn f (φ + Real.pi) (-s) = radonFn f φ s := by
  rw [radonFn_apply, radonFn_apply, radonLine_add_pi_neg]

/-- Limited-angle backprojection
$(R_{\mathcal{A}}^* g)(x) = \int_a^b g(\phi, x\cdot\vartheta_\phi)\,d\phi$. -/
noncomputable def limitedBackprojectionFn (a b : ℝ) (g : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ φ in Set.Ico a b, g (φ, ⟪x, radonDir φ⟫_ℝ)

/-- Definitional unfolding of `limitedBackprojectionFn`. -/
lemma limitedBackprojectionFn_def (a b : ℝ) (g : ℝ × ℝ → ℝ) :
    limitedBackprojectionFn a b g = fun x ↦ ∫ φ in Set.Ico a b, g (φ, ⟪x, radonDir φ⟫_ℝ) := by
  rfl

/-- Pointwise evaluation of `limitedBackprojectionFn`. -/
@[simp, grind =]
theorem limitedBackprojectionFn_apply (a b : ℝ) (g : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    limitedBackprojectionFn a b g x = ∫ φ in Set.Ico a b, g (φ, ⟪x, radonDir φ⟫_ℝ) := by rfl

/-- Full-angle backprojection $(R^* g)(x) = \int_0^\pi g(\phi, x\cdot\vartheta_\phi)\,d\phi$. -/
noncomputable def backprojectionFn (g : ℝ × ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  limitedBackprojectionFn 0 Real.pi g

/-- Definitional unfolding of `backprojectionFn`. -/
lemma backprojectionFn_def (g : ℝ × ℝ → ℝ) :
    backprojectionFn g = limitedBackprojectionFn 0 Real.pi g := by rfl

/-- Pointwise evaluation of `backprojectionFn`. -/
@[simp, grind =]
theorem backprojectionFn_apply (g : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    backprojectionFn g x = ∫ φ in Set.Ico 0 Real.pi, g (φ, ⟪x, radonDir φ⟫_ℝ) := by rfl

end DomainsAndContinuousTransforms

section SpatialPixelGrid

/-- Grid step size $\delta = 2 / n$ subdividing $[-1, 1]$ into $n$ equal segments. -/
noncomputable def gridStep (n : ℕ) : ℝ := 2 / (n : ℝ)

/-- Definitional unfolding of `gridStep`. -/
lemma gridStep_def (n : ℕ) : gridStep n = 2 / (n : ℝ) := by rfl

/-- Positivity of `gridStep n` when `0 < n`. -/
theorem gridStep_pos {n : ℕ} (hn : 0 < n) : 0 < gridStep n := by rw [gridStep_def]; positivity

/-- One-dimensional pixel/detector center $c_k = (k + \tfrac{1}{2}) \delta - 1$. -/
noncomputable def gridCenter (n : ℕ) (k : Fin n) : ℝ := ((k.1 : ℝ) + 1 / 2) * gridStep n - 1

/-- Definitional unfolding of `gridCenter`. -/
lemma gridCenter_def (n : ℕ) (k : Fin n) :
    gridCenter n k = ((k.1 : ℝ) + 1 / 2) * gridStep n - 1 := by rfl

/-- Lower cell endpoint $c_k - \delta / 2 = k \delta - 1$. -/
theorem gridCenter_sub_half {n : ℕ} (k : Fin n) :
    gridCenter n k - gridStep n / 2 = (k.1 : ℝ) * gridStep n - 1 := by rw [gridCenter_def]; ring

/-- Upper cell endpoint $c_k + \delta / 2 = (k + 1) \delta - 1$. -/
theorem gridCenter_add_half {n : ℕ} (k : Fin n) :
    gridCenter n k + gridStep n / 2 = ((k.1 : ℝ) + 1) * gridStep n - 1 := by
  rw [gridCenter_def]; ring

/-- Every grid center $c_k$ lies in $[-1, 1]$ when $0 < n$. -/
theorem gridCenter_mem_Icc {n : ℕ} (hn : 0 < n) (k : Fin n) :
    gridCenter n k ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [gridCenter_def, gridStep_def, Set.mem_Icc]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk1 : (k.1 : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  refine ⟨by linarith [show 0 ≤ ((k.1 : ℝ) + 1 / 2) * (2 / (n : ℝ)) by positivity], ?_⟩
  have hmul : ((k.1 : ℝ) + 1 / 2) * (2 / (n : ℝ)) ≤ (n : ℝ) * (2 / (n : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul; linarith

/-- Spatial pixel center $x_{ij} \in [-1, 1]^2$. -/
noncomputable def pixelCenter (nx : ℕ) (i j : Fin nx) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun | 0 => gridCenter nx i | 1 => gridCenter nx j

/-- Definitional unfolding of `pixelCenter`. -/
lemma pixelCenter_def (nx : ℕ) (i j : Fin nx) :
    pixelCenter nx i j = WithLp.toLp 2 fun | 0 => gridCenter nx i | 1 => gridCenter nx j := by
  rfl

/-- Zeroth coordinate of `pixelCenter`. -/
@[simp, grind =]
theorem pixelCenter_ofLp_zero (nx : ℕ) (i j : Fin nx) :
    (pixelCenter nx i j).ofLp 0 = gridCenter nx i := by rfl

/-- First coordinate of `pixelCenter`. -/
@[simp, grind =]
theorem pixelCenter_ofLp_one (nx : ℕ) (i j : Fin nx) :
    (pixelCenter nx i j).ofLp 1 = gridCenter nx j := by rfl

/-- Closed spatial pixel square $X_{ij} = x_{ij} + [-\delta_x/2, \delta_x/2]^2$. -/
noncomputable def pixelSquare (nx : ℕ) (i j : Fin nx) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x.ofLp 0 ∈ Set.Icc (gridCenter nx i - gridStep nx / 2) (gridCenter nx i + gridStep nx / 2) ∧
    x.ofLp 1 ∈ Set.Icc (gridCenter nx j - gridStep nx / 2) (gridCenter nx j + gridStep nx / 2)}

/-- Definitional unfolding of `pixelSquare`. -/
lemma pixelSquare_def (nx : ℕ) (i j : Fin nx) :
    pixelSquare nx i j =
      {x : EuclideanSpace ℝ (Fin 2) |
        x.ofLp 0 ∈
            Set.Icc (gridCenter nx i - gridStep nx / 2) (gridCenter nx i + gridStep nx / 2) ∧
          x.ofLp 1 ∈
            Set.Icc (gridCenter nx j - gridStep nx / 2) (gridCenter nx j + gridStep nx / 2)} := by
  rfl

/-- Membership characterization for `pixelSquare`. -/
@[simp, grind =]
theorem mem_pixelSquare_iff (nx : ℕ) (i j : Fin nx) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ pixelSquare nx i j ↔
      x.ofLp 0 ∈ Set.Icc (gridCenter nx i - gridStep nx / 2) (gridCenter nx i + gridStep nx / 2) ∧
      x.ofLp 1 ∈ Set.Icc (gridCenter nx j - gridStep nx / 2) (gridCenter nx j + gridStep nx / 2) :=
  by rfl

/-- Distance from any point in $X_{ij}$ to its center $x_{ij}$ is at most $\delta_x / \sqrt{2}$. -/
theorem norm_sub_pixelCenter_le {nx : ℕ} (hnx : 0 < nx) (i j : Fin nx)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ pixelSquare nx i j) :
    ‖x - pixelCenter nx i j‖ ≤ gridStep nx / Real.sqrt 2 := by
  have hδ : 0 < gridStep nx := gridStep_pos hnx
  rcases mem_pixelSquare_iff nx i j x |>.mp hx with ⟨hx0, hx1⟩
  have h0 : |x.ofLp 0 - gridCenter nx i| ≤ gridStep nx / 2 :=
    abs_le.mpr ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
  have h1 : |x.ofLp 1 - gridCenter nx j| ≤ gridStep nx / 2 :=
    abs_le.mpr ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
  have hsq : ‖x - pixelCenter nx i j‖ ^ 2 ≤ (gridStep nx / Real.sqrt 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, pixelCenter_ofLp_zero,
      pixelCenter_ofLp_one]
    have h0sq : (x.ofLp 0 - gridCenter nx i) ^ 2 ≤ (gridStep nx / 2) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x.ofLp 0 - gridCenter nx i)]) h0
    have h1sq : (x.ofLp 1 - gridCenter nx j) ^ 2 ≤ (gridStep nx / 2) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x.ofLp 1 - gridCenter nx j)]) h1
    rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Pixel centers satisfy $\|x_{ij}\| \le \sqrt{2}$. -/
theorem norm_pixelCenter_le {nx : ℕ} (hnx : 0 < nx) (i j : Fin nx) :
    ‖pixelCenter nx i j‖ ≤ Real.sqrt 2 := by
  have hsq : ‖pixelCenter nx i j‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, pixelCenter_ofLp_zero, pixelCenter_ofLp_one]
    have h0 : gridCenter nx i ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (sq_le_one_iff₀ (abs_nonneg _)).mpr (abs_le.mpr (gridCenter_mem_Icc hnx i))
    have h1 : gridCenter nx j ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (sq_le_one_iff₀ (abs_nonneg _)).mpr (abs_le.mpr (gridCenter_mem_Icc hnx j))
    rw [Real.sq_sqrt (by norm_num)]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

private noncomputable def planeProdHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun x := (x.ofLp 0, x.ofLp 1)
  invFun p := WithLp.toLp 2 fun | 0 => p.1 | 1 => p.2
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by fin_cases i; exacts [continuous_fst, continuous_snd]

private noncomputable def planeToProdMeasEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  planeProdHomeo.toMeasurableEquiv

private lemma measurePreserving_planeToProd :
    MeasurePreserving planeToProdMeasEquiv volume (volume.prod volume) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      volume (volume.prod volume) := volume_preserving_finTwoArrow ℝ
  have hcomp : (planeToProdMeasEquiv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) → ℝ × ℝ) ∘
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm := by ext x <;> rfl
  rw [hcomp]; exact h2.comp h1

private lemma pixelSquare_eq_preimage (nx : ℕ) (i j : Fin nx) :
    pixelSquare nx i j = planeProdHomeo ⁻¹'
      (Set.Icc (gridCenter nx i - gridStep nx / 2) (gridCenter nx i + gridStep nx / 2) ×ˢ
        Set.Icc (gridCenter nx j - gridStep nx / 2) (gridCenter nx j + gridStep nx / 2)) := by
  ext x; simp only [Set.mem_preimage, Set.mem_prod, mem_pixelSquare_iff]
  change _ ↔ (x.ofLp 0 ∈ _ ∧ x.ofLp 1 ∈ _); tauto

/-- Closedness of each spatial pixel square $X_{ij}$. -/
theorem isClosed_pixelSquare (nx : ℕ) (i j : Fin nx) : IsClosed (pixelSquare nx i j) := by
  rw [pixelSquare_eq_preimage]
  exact (isClosed_Icc.prod isClosed_Icc).preimage planeProdHomeo.continuous

/-- Measurability of each spatial pixel square $X_{ij}$. -/
theorem measurableSet_pixelSquare (nx : ℕ) (i j : Fin nx) : MeasurableSet (pixelSquare nx i j) :=
  (isClosed_pixelSquare nx i j).measurableSet

/-- Explicit characterization of the topological interior of `pixelSquare nx i j`. -/
theorem interior_pixelSquare (nx : ℕ) (i j : Fin nx) :
    interior (pixelSquare nx i j) =
      {x : EuclideanSpace ℝ (Fin 2) |
        x.ofLp 0 ∈
            Set.Ioo (gridCenter nx i - gridStep nx / 2) (gridCenter nx i + gridStep nx / 2) ∧
          x.ofLp 1 ∈
            Set.Ioo (gridCenter nx j - gridStep nx / 2) (gridCenter nx j + gridStep nx / 2)} := by
  rw [pixelSquare_eq_preimage, ← planeProdHomeo.preimage_interior, interior_prod_eq,
    interior_Icc, interior_Icc]
  ext x; simp [planeProdHomeo]

/-- Explicit characterization of the frontier $\partial X_{ij}$ of `pixelSquare nx i j`. -/
theorem frontier_pixelSquare {nx : ℕ} (hnx : 0 < nx) (i j : Fin nx) :
    frontier (pixelSquare nx i j) =
      {x : EuclideanSpace ℝ (Fin 2) |
        (x.ofLp 0 ∈
              Set.Icc (gridCenter nx i - gridStep nx / 2) (gridCenter nx i + gridStep nx / 2) ∧
            x.ofLp 1 ∈ ({gridCenter nx j - gridStep nx / 2,
              gridCenter nx j + gridStep nx / 2} : Set ℝ)) ∨
        (x.ofLp 0 ∈ ({gridCenter nx i - gridStep nx / 2,
            gridCenter nx i + gridStep nx / 2} : Set ℝ) ∧
          x.ofLp 1 ∈
            Set.Icc (gridCenter nx j - gridStep nx / 2) (gridCenter nx j + gridStep nx / 2))} := by
  have hδ : 0 < gridStep nx := gridStep_pos hnx
  have hi : gridCenter nx i - gridStep nx / 2 ≤ gridCenter nx i + gridStep nx / 2 := by linarith
  have hj : gridCenter nx j - gridStep nx / 2 ≤ gridCenter nx j + gridStep nx / 2 := by linarith
  rw [pixelSquare_eq_preimage, ← planeProdHomeo.preimage_frontier, frontier_prod_eq,
    closure_Icc, closure_Icc, frontier_Icc hi, frontier_Icc hj]
  ext x; simp [planeProdHomeo]

/-- The topological frontier $\partial X_{ij}$ has zero $2$-dimensional Lebesgue measure. -/
theorem volume_frontier_pixelSquare {nx : ℕ} (hnx : 0 < nx) (i j : Fin nx) :
    volume (frontier (pixelSquare nx i j)) = 0 := by
  have hδ : 0 < gridStep nx := gridStep_pos hnx
  have hi : gridCenter nx i - gridStep nx / 2 ≤ gridCenter nx i + gridStep nx / 2 := by linarith
  have hj : gridCenter nx j - gridStep nx / 2 ≤ gridCenter nx j + gridStep nx / 2 := by linarith
  let S : Set (ℝ × ℝ) :=
    Set.Icc (gridCenter nx i - gridStep nx / 2) (gridCenter nx i + gridStep nx / 2) ×ˢ
      ({gridCenter nx j - gridStep nx / 2, gridCenter nx j + gridStep nx / 2} : Set ℝ) ∪
    ({gridCenter nx i - gridStep nx / 2, gridCenter nx i + gridStep nx / 2} : Set ℝ) ×ˢ
      Set.Icc (gridCenter nx j - gridStep nx / 2) (gridCenter nx j + gridStep nx / 2)
  have hpre : frontier (pixelSquare nx i j) = planeToProdMeasEquiv ⁻¹' S := by
    rw [pixelSquare_eq_preimage, ← planeProdHomeo.preimage_frontier, frontier_prod_eq,
      closure_Icc, closure_Icc, frontier_Icc hi, frontier_Icc hj]; rfl
  have hfin1 : ({gridCenter nx j - gridStep nx / 2,
      gridCenter nx j + gridStep nx / 2} : Set ℝ).Finite := Set.toFinite _
  have hfin2 : ({gridCenter nx i - gridStep nx / 2,
      gridCenter nx i + gridStep nx / 2} : Set ℝ).Finite := Set.toFinite _
  have hS : (volume.prod volume) S = 0 := by
    rw [measure_union_null]
    · rw [Measure.prod_prod, hfin1.measure_zero, mul_zero]
    · rw [Measure.prod_prod, hfin2.measure_zero, zero_mul]
  rw [hpre, measurePreserving_planeToProd.measure_preimage]
  · exact hS
  · exact ((measurableSet_Icc.prod hfin1.measurableSet).union
      (hfin2.measurableSet.prod measurableSet_Icc)).nullMeasurableSet

/-- Each spatial pixel square $X_{ij}$ has $2$-dimensional Lebesgue volume $\delta_x^2$. -/
theorem volume_pixelSquare {nx : ℕ} (hnx : 0 < nx) (i j : Fin nx) :
    volume (pixelSquare nx i j) = ENNReal.ofReal (gridStep nx ^ 2) := by
  have hδ : 0 < gridStep nx := gridStep_pos hnx
  let R : Set (ℝ × ℝ) :=
    Set.Icc (gridCenter nx i - gridStep nx / 2) (gridCenter nx i + gridStep nx / 2) ×ˢ
      Set.Icc (gridCenter nx j - gridStep nx / 2) (gridCenter nx j + gridStep nx / 2)
  have hpre : pixelSquare nx i j = planeToProdMeasEquiv ⁻¹' R := by
    ext x; simp only [Set.mem_preimage, R, Set.mem_prod, mem_pixelSquare_iff]
    change _ ↔ (x.ofLp 0 ∈ _ ∧ x.ofLp 1 ∈ _); tauto
  rw [hpre, measurePreserving_planeToProd.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have h1 : gridCenter nx i + gridStep nx / 2 - (gridCenter nx i - gridStep nx / 2) =
      gridStep nx := by ring
  have h2 : gridCenter nx j + gridStep nx / 2 - (gridCenter nx j - gridStep nx / 2) =
      gridStep nx := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul hδ.le, sq]

/-- Distinct pixel squares $X_{i_1 j_1}$ and $X_{i_2 j_2}$ are almost everywhere disjoint. -/
theorem aeDisjoint_pixelSquare {nx : ℕ} (hnx : 0 < nx) {i₁ j₁ i₂ j₂ : Fin nx}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    AEDisjoint volume (pixelSquare nx i₁ j₁) (pixelSquare nx i₂ j₂) := by
  rw [AEDisjoint]
  have hδ : 0 < gridStep nx := gridStep_pos hnx
  have hinter : pixelSquare nx i₁ j₁ ∩ pixelSquare nx i₂ j₂ ⊆
      frontier (pixelSquare nx i₁ j₁) := by
    intro x ⟨hx1, hx2⟩
    rcases mem_pixelSquare_iff nx i₁ j₁ x |>.mp hx1 with ⟨h10, h11⟩
    rcases mem_pixelSquare_iff nx i₂ j₂ x |>.mp hx2 with ⟨h20, h21⟩
    rw [frontier_pixelSquare hnx i₁ j₁]
    by_cases hi : i₁ = i₂
    · have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext hi h)
      left; refine ⟨h10, ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · have hle : gridCenter nx j₁ + gridStep nx / 2 ≤ gridCenter nx j₂ - gridStep nx / 2 := by
          rw [gridCenter_add_half, gridCenter_sub_half]
          nlinarith [show (j₁.1 : ℝ) + 1 ≤ j₂.1 by exact_mod_cast hlt]
        exact Or.inr (le_antisymm h11.2 (hle.trans h21.1))
      · have hle : gridCenter nx j₂ + gridStep nx / 2 ≤ gridCenter nx j₁ - gridStep nx / 2 := by
          rw [gridCenter_add_half, gridCenter_sub_half]
          nlinarith [show (j₂.1 : ℝ) + 1 ≤ j₁.1 by exact_mod_cast hgt]
        exact Or.inl (le_antisymm (h21.2.trans hle) h11.1)
    · right; refine ⟨?_, h11⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
      · have hle : gridCenter nx i₁ + gridStep nx / 2 ≤ gridCenter nx i₂ - gridStep nx / 2 := by
          rw [gridCenter_add_half, gridCenter_sub_half]
          nlinarith [show (i₁.1 : ℝ) + 1 ≤ i₂.1 by exact_mod_cast hlt]
        exact Or.inr (le_antisymm h10.2 (hle.trans h20.1))
      · have hle : gridCenter nx i₂ + gridStep nx / 2 ≤ gridCenter nx i₁ - gridStep nx / 2 := by
          rw [gridCenter_add_half, gridCenter_sub_half]
          nlinarith [show (i₂.1 : ℝ) + 1 ≤ i₁.1 by exact_mod_cast hgt]
        exact Or.inl (le_antisymm (h20.2.trans hle) h10.1)
  exact measure_mono_null hinter (volume_frontier_pixelSquare hnx i₁ j₁)

private lemma exists_fin_mem_Icc_gridCenter {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) :
    ∃ k : Fin n,
      x ∈ Set.Icc (gridCenter n k - gridStep n / 2) (gridCenter n k + gridStep n / 2) := by
  have hδ : 0 < gridStep n := gridStep_pos hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_mul : (n : ℝ) * gridStep n = 2 := by rw [gridStep_def, mul_div_cancel₀ _ hn_pos.ne']
  by_cases hx1 : x = 1
  · subst hx1
    refine ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, ?_⟩
    rw [gridCenter_sub_half, gridCenter_add_half]
    change (((n - 1 : ℕ) : ℝ) * gridStep n - 1) ≤ 1 ∧
      1 ≤ ((((n - 1 : ℕ) : ℝ) + 1) * gridStep n - 1)
    rw [Nat.cast_sub hn, Nat.cast_one]
    have hk : ((n : ℝ) - 1) * gridStep n ≤ n * gridStep n :=
      mul_le_mul_of_nonneg_right (by linarith) hδ.le
    constructor <;> linarith
  · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
    let m : ℕ := Nat.floor ((x + 1) / gridStep n)
    have hnonneg : 0 ≤ (x + 1) / gridStep n := div_nonneg (by linarith [hx.1]) hδ.le
    have hm_lt_real : (m : ℝ) < n :=
      (Nat.floor_le hnonneg).trans_lt ((div_lt_iff₀ hδ).mpr (by linarith))
    have hm_lt : m < n := by exact_mod_cast hm_lt_real
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    rw [gridCenter_sub_half, gridCenter_add_half]
    have hlow := (le_div_iff₀ hδ).mp (Nat.floor_le hnonneg)
    have hhigh := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((x + 1) / gridStep n))
    constructor <;> linarith

/-- The union of all spatial pixel squares $X_{ij}$ covers $[-1, 1]^2$. -/
theorem iUnion_pixelSquare {nx : ℕ} (hnx : 0 < nx) :
    (⋃ (i : Fin nx) (j : Fin nx), pixelSquare nx i j) = radonUnitCube := by
  have hδ : 0 < gridStep nx := gridStep_pos hnx
  have hnx_pos : (0 : ℝ) < nx := Nat.cast_pos.mpr hnx
  have hmul : (nx : ℝ) * gridStep nx = 2 := by rw [gridStep_def, mul_div_cancel₀ _ hnx_pos.ne']
  ext x
  simp only [Set.mem_iUnion, mem_pixelSquare_iff, mem_radonUnitCube_iff]
  constructor
  · rintro ⟨i, j, hx0, hx1⟩
    have bound_coord : ∀ k : Fin nx, ∀ t : ℝ,
        t ∈ Set.Icc (gridCenter nx k - gridStep nx / 2)
          (gridCenter nx k + gridStep nx / 2) → t ∈ Set.Icc (-1) 1 := fun k t ht ↦ by
      rw [gridCenter_sub_half, gridCenter_add_half] at ht
      have hk0 : (0 : ℝ) ≤ k.1 * gridStep nx := by positivity
      have hk1 : ((k.1 : ℝ) + 1) * gridStep nx ≤ (nx : ℝ) * gridStep nx :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast k.2) hδ.le
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨bound_coord i (x.ofLp 0) hx0, bound_coord j (x.ofLp 1) hx1⟩
  · rintro ⟨hx0, hx1⟩
    obtain ⟨i, hi⟩ := exists_fin_mem_Icc_gridCenter hnx hx0
    obtain ⟨j, hj⟩ := exists_fin_mem_Icc_gridCenter hnx hx1
    exact ⟨i, j, hi, hj⟩

/-- Spatial pixel basis function $u_{ij} = \chi_{X_{ij}} - \frac{1}{2} \chi_{\partial X_{ij}}$. -/
noncomputable def pixelBasis (nx : ℕ) (i j : Fin nx) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  Set.indicator (pixelSquare nx i j) 1 -
    (1 / 2 : ℝ) • Set.indicator (frontier (pixelSquare nx i j)) 1

/-- Definitional unfolding of `pixelBasis`. -/
lemma pixelBasis_def (nx : ℕ) (i j : Fin nx) :
    pixelBasis nx i j =
      Set.indicator (pixelSquare nx i j) 1 -
        (1 / 2 : ℝ) • Set.indicator (frontier (pixelSquare nx i j)) 1 := by rfl

/-- Pointwise evaluation of `pixelBasis`. -/
@[simp, grind =]
theorem pixelBasis_apply (nx : ℕ) (i j : Fin nx) (x : EuclideanSpace ℝ (Fin 2)) :
    pixelBasis nx i j x =
      Set.indicator (pixelSquare nx i j) 1 x -
        (1 / 2 : ℝ) * Set.indicator (frontier (pixelSquare nx i j)) 1 x := by rfl

/-- `pixelBasis nx i j` equals $\chi_{X_{ij}}$ Lebesgue almost everywhere. -/
theorem pixelBasis_ae_eq_indicator {nx : ℕ} (hnx : 0 < nx) (i j : Fin nx) :
    pixelBasis nx i j =ᵐ[volume] Set.indicator (pixelSquare nx i j) 1 := by
  have hnull : ∀ᵐ x ∂volume, x ∉ frontier (pixelSquare nx i j) := by
    rw [ae_iff]
    simpa only [not_not] using (show volume {a | a ∈ frontier (pixelSquare nx i j)} = 0 from
      volume_frontier_pixelSquare hnx i j)
  filter_upwards [hnull] with x hx
  simp [pixelBasis_apply, Set.indicator_of_notMem hx]

/-- On the interior of $X_{ij}$, $u_{ij}(x) = 1$. -/
theorem pixelBasis_of_mem_interior (nx : ℕ) (i j : Fin nx)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior (pixelSquare nx i j)) :
    pixelBasis nx i j x = 1 := by
  have hmem : x ∈ pixelSquare nx i j := interior_subset hx
  have hnot : x ∉ frontier (pixelSquare nx i j) := fun hf ↦ hf.2 hx
  simp [pixelBasis_apply, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]

/-- On the frontier $\partial X_{ij}$, $u_{ij}(x) = \frac{1}{2}$. -/
theorem pixelBasis_of_mem_frontier (nx : ℕ) (i j : Fin nx)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier (pixelSquare nx i j)) :
    pixelBasis nx i j x = 1 / 2 := by
  have hmem : x ∈ pixelSquare nx i j :=
    (isClosed_pixelSquare nx i j).closure_eq ▸ frontier_subset_closure hx
  simp [pixelBasis_apply, Set.indicator_of_mem hmem, Set.indicator_of_mem hx]
  norm_num

/-- Outside $X_{ij}$, $u_{ij}(x) = 0$. -/
theorem pixelBasis_of_notMem (nx : ℕ) (i j : Fin nx)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ pixelSquare nx i j) :
    pixelBasis nx i j x = 0 := by
  have hnot : x ∉ frontier (pixelSquare nx i j) := fun hf ↦
    hx ((isClosed_pixelSquare nx i j).closure_eq ▸ frontier_subset_closure hf)
  simp [pixelBasis_apply, Set.indicator_of_notMem hx, Set.indicator_of_notMem hnot]

/-- Measurability of `pixelBasis nx i j`. -/
theorem measurable_pixelBasis (nx : ℕ) (i j : Fin nx) : Measurable (pixelBasis nx i j) := by
  rw [pixelBasis_def]
  exact (measurable_const.indicator (measurableSet_pixelSquare nx i j)).sub
    ((measurable_const.indicator isClosed_frontier.measurableSet).const_smul _)

/-- The finite-dimensional subspace $U_\delta = \mathrm{span}\{u_{ij}\}_{i,j \in [N_x]}$. -/
noncomputable def pixelSpan (nx : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  Submodule.span ℝ (Set.range (fun p : Fin nx × Fin nx ↦ pixelBasis nx p.1 p.2))

/-- Definitional unfolding of `pixelSpan`. -/
lemma pixelSpan_def (nx : ℕ) :
    pixelSpan nx = Submodule.span ℝ (Set.range (fun p : Fin nx × Fin nx ↦ pixelBasis nx p.1 p.2)) :=
  by rfl

end SpatialPixelGrid

end Papers.arxiv_2503_03069
