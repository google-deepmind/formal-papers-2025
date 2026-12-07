module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Extension of a problem of Euler in Lorentz-Minkowski plane", arXiv:2508.17314
   (arXiv:2508.17314v1), https://arxiv.org/abs/2508.17314,
   DOI: https://doi.org/10.1016/j.exmath.2026.125811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17314.MovingFrame

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Constant-Curvature Models and $\alpha$-Stationary Classification

Constant-curvature model curves in $\mathbb{L}^2$ — affine straight lines, hyperbolic circles
$\mathbb{H}^1(p_0; r)$, and pseudocircles $\mathbb{S}^1_1(p_0; r)$ — together with their moving
frames, curvatures, origin-centered examples, and complete bidirectional classification of
$\alpha$-stationary constant-curvature curves for `arXiv:2508.17314v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_17314.affineLineParam`, `Papers.arxiv_2508_17314.hyperbolicCircleParam`,
  `Papers.arxiv_2508_17314.pseudocircleParam`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_affineLineParam_iff`,
  `Papers.arxiv_2508_17314.counterexample_affineLineParam_alpha_zero`
- `Papers.arxiv_2508_17314.isAlphaStationaryOn_hyperbolicCircleParam_negLorentzCone_iff`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_hyperbolicCircleParam_posLorentzCone_iff`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_pseudocircleParam_posLorentzCone_iff`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_pseudocircleParam_negLorentzCone_iff`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`):
  Section 2 (lines 158--169), Example 2.2 (lines 171--177), and Proposition 2.3 (`\label{pr1}`,
  lines 184--232).

## Formalization Notes

In Proposition 2.3(1) (lines 186 and 201 of `arXiv:2508.17314v1`), the converse asserting that
every $\alpha$-stationary non-degenerate straight line crosses $(0, 0)$ requires $\alpha \ne 0$:
for $\alpha = 0$, Eq. `(eq1)` reduces to $\kappa = 0$ (`isAlphaStationaryOn_zero_affineLineParam`
and `counterexample_affineLineParam_alpha_zero`). The sharp characterization for $\alpha \ne 0$ is
proved in `isAlphaStationaryOn_affineLineParam_iff`.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_17314

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Constant-Curvature Model Sets and Parametrizations -/

section ConstantCurvatureModels

/-- Affine line parametrization $s \mapsto p_0 + s \cdot v$ in $\mathbb{L}^2$. -/
def affineLineParam (p₀ v : ℝ × ℝ) (s : ℝ) : ℝ × ℝ := p₀ + s • v

theorem affineLineParam_def (p₀ v : ℝ × ℝ) : affineLineParam p₀ v = fun s ↦ p₀ + s • v := by rfl

@[simp, grind =] theorem affineLineParam_apply (p₀ v : ℝ × ℝ) (s : ℝ) :
    affineLineParam p₀ v s = p₀ + s • v := by rfl

theorem hasDerivAt_affineLineParam (p₀ v : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (affineLineParam p₀ v) v s := by
  rw [affineLineParam_def]
  exact ((hasDerivAt_const s p₀).add ((hasDerivAt_id s).smul_const v)).congr_deriv (by simp)

@[simp] theorem deriv_affineLineParam (p₀ v : ℝ × ℝ) (s : ℝ) :
    deriv (affineLineParam p₀ v) s = v := (hasDerivAt_affineLineParam p₀ v s).deriv

theorem isSpacelikeCurveOn_affineLineParam (I : Set ℝ) (p₀ : ℝ × ℝ) {v : ℝ × ℝ}
    (hv : 0 < lorentzPlaneQuad v) : IsSpacelikeCurveOn I (affineLineParam p₀ v) :=
  isSpacelikeCurveOn_iff.mpr
    ⟨by rw [affineLineParam_def]; exact contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const),
      fun s _ ↦ by simpa using hv⟩

theorem isTimelikeCurveOn_affineLineParam (I : Set ℝ) (p₀ : ℝ × ℝ) {v : ℝ × ℝ}
    (hv : lorentzPlaneQuad v < 0) : IsTimelikeCurveOn I (affineLineParam p₀ v) :=
  isTimelikeCurveOn_iff.mpr
    ⟨by rw [affineLineParam_def]; exact contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const),
      fun s _ ↦ by simpa using hv⟩

theorem lorentzCurvature_affineLineParam (p₀ v : ℝ × ℝ) (s : ℝ) :
    lorentzCurvature (affineLineParam p₀ v) s = 0 := by
  have hd : deriv (affineLineParam p₀ v) = fun _ ↦ v := funext (deriv_affineLineParam p₀ v)
  rw [lorentzCurvature_apply, hd, deriv_const]; simp

/-- Hyperbolic circle locus $\mathbb{H}^1(p_0; r) = \{p \in \mathbb{L}^2 : Q(p - p_0) = -r^2\}$. -/
def hyperbolicCircleSet (p₀ : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | lorentzPlaneQuad (p - p₀) = -r ^ 2}

theorem hyperbolicCircleSet_def (p₀ : ℝ × ℝ) (r : ℝ) :
    hyperbolicCircleSet p₀ r = {p | lorentzPlaneQuad (p - p₀) = -r ^ 2} := by rfl

@[simp, grind =] theorem mem_hyperbolicCircleSet_iff {p₀ : ℝ × ℝ} {r : ℝ} {p : ℝ × ℝ} :
    p ∈ hyperbolicCircleSet p₀ r ↔ lorentzPlaneQuad (p - p₀) = -r ^ 2 := Iff.rfl

/-- Branch parametrization $s \mapsto (x_0 + r \sinh s, y_0 + \sigma r \cosh s)$ of
$\mathbb{H}^1(p_0; r)$ for $\sigma \in \{\pm 1\}$. -/
def hyperbolicCircleParam (p₀ : ℝ × ℝ) (r σ : ℝ) (s : ℝ) : ℝ × ℝ :=
  (p₀.1 + r * Real.sinh s, p₀.2 + σ * r * Real.cosh s)

theorem hyperbolicCircleParam_def (p₀ : ℝ × ℝ) (r σ : ℝ) :
    hyperbolicCircleParam p₀ r σ =
      fun s ↦ (p₀.1 + r * Real.sinh s, p₀.2 + σ * r * Real.cosh s) := by rfl

@[simp, grind =] theorem hyperbolicCircleParam_apply (p₀ : ℝ × ℝ) (r σ s : ℝ) :
    hyperbolicCircleParam p₀ r σ s =
      (p₀.1 + r * Real.sinh s, p₀.2 + σ * r * Real.cosh s) := by rfl

theorem hasDerivAt_hyperbolicCircleParam (p₀ : ℝ × ℝ) (r σ s : ℝ) :
    HasDerivAt (hyperbolicCircleParam p₀ r σ) (r * Real.cosh s, σ * r * Real.sinh s) s := by
  rw [hyperbolicCircleParam_def]
  exact (((hasDerivAt_const s p₀.1).add ((Real.hasDerivAt_sinh s).const_mul r)).congr_deriv
    (by simp)).prodMk (((hasDerivAt_const s p₀.2).add
      ((Real.hasDerivAt_cosh s).const_mul (σ * r))).congr_deriv (by simp))

theorem deriv_hyperbolicCircleParam (p₀ : ℝ × ℝ) (r σ s : ℝ) :
    deriv (hyperbolicCircleParam p₀ r σ) s = (r * Real.cosh s, σ * r * Real.sinh s) :=
  (hasDerivAt_hyperbolicCircleParam p₀ r σ s).deriv

theorem deriv_deriv_hyperbolicCircleParam (p₀ : ℝ × ℝ) (r σ s : ℝ) :
    deriv (deriv (hyperbolicCircleParam p₀ r σ)) s = hyperbolicCircleParam p₀ r σ s - p₀ := by
  have hd : deriv (hyperbolicCircleParam p₀ r σ) =
      fun u ↦ (r * Real.cosh u, σ * r * Real.sinh u) := funext (deriv_hyperbolicCircleParam p₀ r σ)
  rw [hd, (HasDerivAt.prodMk ((Real.hasDerivAt_cosh s).const_mul r)
    ((Real.hasDerivAt_sinh s).const_mul (σ * r))).deriv]; ext <;> simp

private theorem lorentzPlaneQuad_deriv_hyperbolicCircleParam (p₀ : ℝ × ℝ) (r : ℝ) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (s : ℝ) :
    lorentzPlaneQuad (deriv (hyperbolicCircleParam p₀ r σ) s) = r ^ 2 := by
  rw [deriv_hyperbolicCircleParam, lorentzPlaneQuad_apply]
  linear_combination r ^ 2 * Real.cosh_sq_sub_sinh_sq s - r ^ 2 * Real.sinh s ^ 2 * hσ

/-- Membership of `hyperbolicCircleParam p₀ r σ` ($\sigma^2 = 1$) in $\mathbb{H}^1(p_0; r)$. -/
theorem hyperbolicCircleParam_mem_hyperbolicCircleSet (p₀ : ℝ × ℝ) (r : ℝ) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (s : ℝ) :
    hyperbolicCircleParam p₀ r σ s ∈ hyperbolicCircleSet p₀ r := by
  rw [mem_hyperbolicCircleSet_iff, hyperbolicCircleParam_apply, lorentzPlaneQuad_apply]
  simp only [Prod.fst_sub, Prod.snd_sub]
  linear_combination -r ^ 2 * Real.cosh_sq_sub_sinh_sq s - r ^ 2 * Real.cosh s ^ 2 * hσ

/-- For $r > 0$ and $\sigma^2 = 1$, `hyperbolicCircleParam p₀ r σ` is spacelike on $\mathbb{R}$. -/
theorem isSpacelikeCurveOn_hyperbolicCircleParam (p₀ : ℝ × ℝ) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) :
    IsSpacelikeCurveOn univ (hyperbolicCircleParam p₀ r σ) := by
  refine isSpacelikeCurveOn_iff.mpr ⟨?_, fun s _ ↦ ?_⟩
  · rw [hyperbolicCircleParam_def]
    exact (contDiffOn_const.add (contDiffOn_const.mul Real.contDiff_sinh.contDiffOn)).prodMk
      (contDiffOn_const.add (contDiffOn_const.mul Real.contDiff_cosh.contDiffOn))
  · rw [lorentzPlaneQuad_deriv_hyperbolicCircleParam p₀ r hσ s]; exact sq_pos_of_pos hr

/-- Canonical unit normal along `hyperbolicCircleParam p₀ r σ` for $r > 0$ and $\sigma^2 = 1$. -/
theorem lorentzUnitNormal_hyperbolicCircleParam (p₀ : ℝ × ℝ) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) (s : ℝ) :
    lorentzUnitNormal (hyperbolicCircleParam p₀ r σ) s = (σ * Real.sinh s, Real.cosh s) := by
  rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply, lorentzSpeed_apply,
    lorentzPlaneQuad_deriv_hyperbolicCircleParam p₀ r hσ s, abs_of_pos (sq_pos_of_pos hr),
    Real.sqrt_sq hr.le, deriv_hyperbolicCircleParam]
  ext <;> simp only [coneSymmetry_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    <;> field_simp [hr.ne']

/-- Canonical curvature $\kappa = \sigma / r$ of `hyperbolicCircleParam p₀ r σ`. -/
theorem lorentzCurvature_hyperbolicCircleParam (p₀ : ℝ × ℝ) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) (s : ℝ) :
    lorentzCurvature (hyperbolicCircleParam p₀ r σ) s = σ / r := by
  rw [lorentzCurvature_apply, lorentzUnitNormal_hyperbolicCircleParam p₀ hr hσ s,
    deriv_deriv_hyperbolicCircleParam, lorentzPlaneQuad_deriv_hyperbolicCircleParam p₀ r hσ s,
    abs_of_pos (sq_pos_of_pos hr), hyperbolicCircleParam_apply, lorentzPlaneBilin_apply]
  simp only [Prod.fst_sub, Prod.snd_sub]; field_simp [hr.ne']
  linear_combination σ * r * Real.cosh_sq_sub_sinh_sq s

/-- Geodesic curvature $1 / r$ of `hyperbolicCircleParam` for $N(s) = r^{-1}(\gamma(s) - p_0)$. -/
theorem curvature_hyperbolicCircleParam_radialNormal (p₀ : ℝ × ℝ) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) (s : ℝ) :
    -lorentzPlaneBilin (r⁻¹ • (hyperbolicCircleParam p₀ r σ s - p₀))
        (deriv (deriv (hyperbolicCircleParam p₀ r σ)) s) /
      |lorentzPlaneQuad (deriv (hyperbolicCircleParam p₀ r σ) s)| = 1 / r := by
  have hmem := mem_hyperbolicCircleSet_iff.mp
    (hyperbolicCircleParam_mem_hyperbolicCircleSet p₀ r hσ s)
  rw [deriv_deriv_hyperbolicCircleParam, lorentzPlaneQuad_deriv_hyperbolicCircleParam p₀ r hσ s,
    abs_of_pos (sq_pos_of_pos hr), LinearMap.map_smul₂, smul_eq_mul,
    ← lorentzPlaneQuad_eq_bilin_self, hmem]
  field_simp [hr.ne']

/-- Pseudocircle locus $\mathbb{S}^1_1(p_0; r) = \{p \in \mathbb{L}^2 : Q(p - p_0) = r^2\}$. -/
def pseudocircleSet (p₀ : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | lorentzPlaneQuad (p - p₀) = r ^ 2}

theorem pseudocircleSet_def (p₀ : ℝ × ℝ) (r : ℝ) :
    pseudocircleSet p₀ r = {p | lorentzPlaneQuad (p - p₀) = r ^ 2} := by rfl

@[simp, grind =] theorem mem_pseudocircleSet_iff {p₀ : ℝ × ℝ} {r : ℝ} {p : ℝ × ℝ} :
    p ∈ pseudocircleSet p₀ r ↔ lorentzPlaneQuad (p - p₀) = r ^ 2 := Iff.rfl

/-- Branch parametrization $s \mapsto (x_0 + \sigma r \cosh s, y_0 + r \sinh s)$ of
$\mathbb{S}^1_1(p_0; r)$ for $\sigma \in \{\pm 1\}$. -/
def pseudocircleParam (p₀ : ℝ × ℝ) (r σ : ℝ) (s : ℝ) : ℝ × ℝ :=
  (p₀.1 + σ * r * Real.cosh s, p₀.2 + r * Real.sinh s)

theorem pseudocircleParam_def (p₀ : ℝ × ℝ) (r σ : ℝ) :
    pseudocircleParam p₀ r σ =
      fun s ↦ (p₀.1 + σ * r * Real.cosh s, p₀.2 + r * Real.sinh s) := by rfl

@[simp, grind =] theorem pseudocircleParam_apply (p₀ : ℝ × ℝ) (r σ s : ℝ) :
    pseudocircleParam p₀ r σ s =
      (p₀.1 + σ * r * Real.cosh s, p₀.2 + r * Real.sinh s) := by rfl

theorem hasDerivAt_pseudocircleParam (p₀ : ℝ × ℝ) (r σ s : ℝ) :
    HasDerivAt (pseudocircleParam p₀ r σ) (σ * r * Real.sinh s, r * Real.cosh s) s := by
  rw [pseudocircleParam_def]
  exact (((hasDerivAt_const s p₀.1).add
      ((Real.hasDerivAt_cosh s).const_mul (σ * r))).congr_deriv (by simp)).prodMk
    (((hasDerivAt_const s p₀.2).add ((Real.hasDerivAt_sinh s).const_mul r)).congr_deriv (by simp))

theorem deriv_pseudocircleParam (p₀ : ℝ × ℝ) (r σ s : ℝ) :
    deriv (pseudocircleParam p₀ r σ) s = (σ * r * Real.sinh s, r * Real.cosh s) :=
  (hasDerivAt_pseudocircleParam p₀ r σ s).deriv

theorem deriv_deriv_pseudocircleParam (p₀ : ℝ × ℝ) (r σ s : ℝ) :
    deriv (deriv (pseudocircleParam p₀ r σ)) s = pseudocircleParam p₀ r σ s - p₀ := by
  have hd : deriv (pseudocircleParam p₀ r σ) =
      fun u ↦ (σ * r * Real.sinh u, r * Real.cosh u) := funext (deriv_pseudocircleParam p₀ r σ)
  rw [hd, (HasDerivAt.prodMk ((Real.hasDerivAt_sinh s).const_mul (σ * r))
    ((Real.hasDerivAt_cosh s).const_mul r)).deriv]; ext <;> simp

private theorem lorentzPlaneQuad_deriv_pseudocircleParam (p₀ : ℝ × ℝ) (r : ℝ) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (s : ℝ) :
    lorentzPlaneQuad (deriv (pseudocircleParam p₀ r σ) s) = -r ^ 2 := by
  rw [deriv_pseudocircleParam, lorentzPlaneQuad_apply]
  linear_combination -r ^ 2 * Real.cosh_sq_sub_sinh_sq s + r ^ 2 * Real.sinh s ^ 2 * hσ

/-- Membership of `pseudocircleParam p₀ r σ` ($\sigma^2 = 1$) in $\mathbb{S}^1_1(p_0; r)$. -/
theorem pseudocircleParam_mem_pseudocircleSet (p₀ : ℝ × ℝ) (r : ℝ) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (s : ℝ) :
    pseudocircleParam p₀ r σ s ∈ pseudocircleSet p₀ r := by
  rw [mem_pseudocircleSet_iff, pseudocircleParam_apply, lorentzPlaneQuad_apply]
  simp only [Prod.fst_sub, Prod.snd_sub]
  linear_combination r ^ 2 * Real.cosh_sq_sub_sinh_sq s + r ^ 2 * Real.cosh s ^ 2 * hσ

/-- For $r > 0$ and $\sigma^2 = 1$, `pseudocircleParam p₀ r σ` is timelike on $\mathbb{R}$. -/
theorem isTimelikeCurveOn_pseudocircleParam (p₀ : ℝ × ℝ) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) :
    IsTimelikeCurveOn univ (pseudocircleParam p₀ r σ) := by
  refine isTimelikeCurveOn_iff.mpr ⟨?_, fun s _ ↦ ?_⟩
  · rw [pseudocircleParam_def]
    exact (contDiffOn_const.add (contDiffOn_const.mul Real.contDiff_cosh.contDiffOn)).prodMk
      (contDiffOn_const.add (contDiffOn_const.mul Real.contDiff_sinh.contDiffOn))
  · rw [lorentzPlaneQuad_deriv_pseudocircleParam p₀ r hσ s]
    exact neg_neg_of_pos (sq_pos_of_pos hr)

/-- Canonical unit normal along `pseudocircleParam p₀ r σ` for $r > 0$ and $\sigma^2 = 1$. -/
theorem lorentzUnitNormal_pseudocircleParam (p₀ : ℝ × ℝ) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) (s : ℝ) :
    lorentzUnitNormal (pseudocircleParam p₀ r σ) s = (Real.cosh s, σ * Real.sinh s) := by
  rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply, lorentzSpeed_apply,
    lorentzPlaneQuad_deriv_pseudocircleParam p₀ r hσ s, abs_neg, abs_of_pos (sq_pos_of_pos hr),
    Real.sqrt_sq hr.le, deriv_pseudocircleParam]
  ext <;> simp only [coneSymmetry_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    <;> field_simp [hr.ne']

/-- Canonical curvature $\kappa = -\sigma / r$ of `pseudocircleParam p₀ r σ`. -/
theorem lorentzCurvature_pseudocircleParam (p₀ : ℝ × ℝ) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) (s : ℝ) :
    lorentzCurvature (pseudocircleParam p₀ r σ) s = -σ / r := by
  rw [lorentzCurvature_apply, lorentzUnitNormal_pseudocircleParam p₀ hr hσ s,
    deriv_deriv_pseudocircleParam, lorentzPlaneQuad_deriv_pseudocircleParam p₀ r hσ s, abs_neg,
    abs_of_pos (sq_pos_of_pos hr), pseudocircleParam_apply, lorentzPlaneBilin_apply]
  simp only [Prod.fst_sub, Prod.snd_sub]; field_simp [hr.ne']
  linear_combination -σ * r * Real.cosh_sq_sub_sinh_sq s

/-- Geodesic curvature $1 / r$ of `pseudocircleParam` for $N(s) = -r^{-1}(\gamma(s) - p_0)$. -/
theorem curvature_pseudocircleParam_radialNormal (p₀ : ℝ × ℝ) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) (s : ℝ) :
    -lorentzPlaneBilin (-(r⁻¹ • (pseudocircleParam p₀ r σ s - p₀)))
        (deriv (deriv (pseudocircleParam p₀ r σ)) s) /
      |lorentzPlaneQuad (deriv (pseudocircleParam p₀ r σ) s)| = 1 / r := by
  have hmem := mem_pseudocircleSet_iff.mp
    (pseudocircleParam_mem_pseudocircleSet p₀ r hσ s)
  rw [deriv_deriv_pseudocircleParam, lorentzPlaneQuad_deriv_pseudocircleParam p₀ r hσ s, abs_neg,
    abs_of_pos (sq_pos_of_pos hr), LinearMap.map_neg₂, neg_neg, LinearMap.map_smul₂, smul_eq_mul,
    ← lorentzPlaneQuad_eq_bilin_self, hmem]
  field_simp [hr.ne']

end ConstantCurvatureModels

/-! ### 2. Origin-Centered Stationary Curves of Constant Curvature -/

section StationaryExamples

private theorem isNonDegenerateCurveOn_mono {I J : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsNonDegenerateCurveOn J γ) (hsub : I ⊆ J) : IsNonDegenerateCurveOn I γ :=
  (isNonDegenerateCurveOn_iff.mp hγ).elim
    (fun h ↦ isNonDegenerateCurveOn_iff.mpr (Or.inl (isSpacelikeCurveOn_iff.mpr
      ⟨(isSpacelikeCurveOn_iff.mp h).1.mono hsub,
        fun t ht ↦ (isSpacelikeCurveOn_iff.mp h).2 t (hsub ht)⟩)))
    (fun h ↦ isNonDegenerateCurveOn_iff.mpr (Or.inr (isTimelikeCurveOn_iff.mpr
      ⟨(isTimelikeCurveOn_iff.mp h).1.mono hsub,
        fun t ht ↦ (isTimelikeCurveOn_iff.mp h).2 t (hsub ht)⟩)))

private theorem isAlphaStationaryOn_mono {α : ℝ} {I J : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsAlphaStationaryOn α J γ) (hsub : I ⊆ J) : IsAlphaStationaryOn α I γ := by
  rcases isAlphaStationaryOn_iff.mp hγ with ⟨hnd, hcone, hstat⟩
  exact isAlphaStationaryOn_iff.mpr ⟨isNonDegenerateCurveOn_mono hnd hsub,
    fun t ht ↦ hcone t (hsub ht), fun t ht ↦ hstat t (hsub ht)⟩

/-- Lightlike-cone duality between `pseudocircleParam` and `hyperbolicCircleParam`. -/
theorem pseudocircleParam_eq_coneSymmetry_hyperbolicCircleParam (p₀ : ℝ × ℝ) (r σ s : ℝ) :
    pseudocircleParam p₀ r σ s =
      coneSymmetry (hyperbolicCircleParam (coneSymmetry p₀) r σ s) := by ext <;> simp

private theorem isAlphaStationaryOn_pseudocircleParam_iff_hyperbolicCircleParam {α : ℝ} {I : Set ℝ}
    {p₀ : ℝ × ℝ} {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) :
    IsAlphaStationaryOn α I (pseudocircleParam p₀ r σ) ↔
      IsAlphaStationaryOn α I (hyperbolicCircleParam (coneSymmetry p₀) r σ) := by
  have hnd_p := isNonDegenerateCurveOn_mono
    (isNonDegenerateCurveOn_iff.mpr (Or.inr (isTimelikeCurveOn_pseudocircleParam p₀ hr hσ)))
    (subset_univ I)
  have hnd_h := isNonDegenerateCurveOn_mono
    (isNonDegenerateCurveOn_iff.mpr
      (Or.inl (isSpacelikeCurveOn_hyperbolicCircleParam (coneSymmetry p₀) hr hσ))) (subset_univ I)
  have hcone_iff : (∀ t ∈ I, pseudocircleParam p₀ r σ t ∉ lightlikeCone) ↔
      ∀ t ∈ I, hyperbolicCircleParam (coneSymmetry p₀) r σ t ∉ lightlikeCone :=
    forall₂_congr fun t _ ↦ by
      rw [pseudocircleParam_eq_coneSymmetry_hyperbolicCircleParam,
        coneSymmetry_mem_lightlikeCone_iff]
  have heq_iff : ∀ t : ℝ, IsAlphaStationaryEqAt α (pseudocircleParam p₀ r σ) t ↔
      IsAlphaStationaryEqAt α (hyperbolicCircleParam (coneSymmetry p₀) r σ) t := fun t ↦ by
    have hN : lorentzUnitNormal (pseudocircleParam p₀ r σ) t =
        coneSymmetry (lorentzUnitNormal (hyperbolicCircleParam (coneSymmetry p₀) r σ) t) := by
      rw [lorentzUnitNormal_pseudocircleParam p₀ hr hσ t,
        lorentzUnitNormal_hyperbolicCircleParam (coneSymmetry p₀) hr hσ t, coneSymmetry_apply]
    rw [isAlphaStationaryEqAt_iff, isAlphaStationaryEqAt_iff,
      lorentzCurvature_pseudocircleParam p₀ hr hσ t,
      lorentzCurvature_hyperbolicCircleParam (coneSymmetry p₀) hr hσ t, hN,
      pseudocircleParam_eq_coneSymmetry_hyperbolicCircleParam, lorentzPlaneBilin_coneSymmetry,
      abs_lorentzPlaneQuad_coneSymmetry]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  rw [isAlphaStationaryOn_iff, isAlphaStationaryOn_iff]
  exact and_congr (iff_of_true hnd_p hnd_h)
    (and_congr hcone_iff (forall₂_congr fun t _ ↦ heq_iff t))

/-- Every affine straight line with $Q(v) \ne 0$ is a non-degenerate curve on `I`. -/
theorem isNonDegenerateCurveOn_affineLineParam (I : Set ℝ) (p₀ : ℝ × ℝ) {v : ℝ × ℝ}
    (hv : lorentzPlaneQuad v ≠ 0) : IsNonDegenerateCurveOn I (affineLineParam p₀ v) :=
  (lt_or_gt_of_ne hv).elim
    (fun h ↦ isNonDegenerateCurveOn_iff.mpr (Or.inr (isTimelikeCurveOn_affineLineParam I p₀ h)))
    (fun h ↦ isNonDegenerateCurveOn_iff.mpr (Or.inl (isSpacelikeCurveOn_affineLineParam I p₀ h)))

/-- Canonical unit normal along `affineLineParam p₀ v`. -/
theorem lorentzUnitNormal_affineLineParam (p₀ v : ℝ × ℝ) (s : ℝ) :
    lorentzUnitNormal (affineLineParam p₀ v) s =
      (Real.sqrt |lorentzPlaneQuad v|)⁻¹ • coneSymmetry v := by
  rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply, lorentzSpeed_apply, deriv_affineLineParam,
    map_smul]

private theorem lorentzPlaneBilin_unitNormal_affineLineParam (p₀ v : ℝ × ℝ) (s : ℝ) :
    lorentzPlaneBilin (lorentzUnitNormal (affineLineParam p₀ v) s) (affineLineParam p₀ v s) =
      (Real.sqrt |lorentzPlaneQuad v|)⁻¹ * lorentzPlaneBilin (coneSymmetry v) p₀ := by
  rw [lorentzUnitNormal_affineLineParam, affineLineParam_apply, LinearMap.map_smul₂, smul_eq_mul,
    map_add, map_smul, lorentzPlaneBilin_coneSymmetry_self, smul_zero, add_zero]

private theorem lorentzPlaneBilin_coneSymmetry_eq_zero_iff_origin_mem {p₀ v : ℝ × ℝ}
    (hv : lorentzPlaneQuad v ≠ 0) :
    lorentzPlaneBilin (coneSymmetry v) p₀ = 0 ↔ ∃ t₀ : ℝ, affineLineParam p₀ v t₀ = 0 := by
  refine ⟨fun hdet ↦ ?_, fun ⟨t₀, ht₀⟩ ↦ ?_⟩
  · rw [coneSymmetry_apply, lorentzPlaneBilin_apply] at hdet
    by_cases hv1 : v.1 = 0
    · have hv2 : v.2 ≠ 0 := fun hv2 ↦ hv (by rw [lorentzPlaneQuad_apply, hv1, hv2]; norm_num)
      have hp1 : p₀.1 = 0 := by
        rw [hv1, zero_mul, sub_zero] at hdet; exact (mul_eq_zero.mp hdet).resolve_left hv2
      exact ⟨-p₀.2 / v.2, by
        rw [affineLineParam_apply]; ext <;> simp [hp1, hv1]; field_simp [hv2]; ring⟩
    · exact ⟨-p₀.1 / v.1, by rw [affineLineParam_apply]; ext <;> simp <;> field_simp [hv1] <;>
        [ring; linarith]⟩
  · rw [affineLineParam_apply] at ht₀
    rw [eq_neg_of_add_eq_zero_left ht₀, ← neg_smul, map_smul, lorentzPlaneBilin_coneSymmetry_self,
      smul_zero]

/-- Non-degenerate affine lines through $(0, 0)$ avoiding $\mathcal{C}$ are $\alpha$-stationary. -/
theorem isAlphaStationaryOn_affineLineParam_of_origin_mem (α : ℝ) {I : Set ℝ} {p₀ v : ℝ × ℝ}
    (hv : lorentzPlaneQuad v ≠ 0) (hcone : ∀ s ∈ I, affineLineParam p₀ v s ∉ lightlikeCone)
    (horigin : ∃ t₀ : ℝ, affineLineParam p₀ v t₀ = 0) :
    IsAlphaStationaryOn α I (affineLineParam p₀ v) :=
  isAlphaStationaryOn_iff.mpr ⟨isNonDegenerateCurveOn_affineLineParam I p₀ hv, hcone, fun s _ ↦ by
    rw [isAlphaStationaryEqAt_iff, lorentzCurvature_affineLineParam,
      lorentzPlaneBilin_unitNormal_affineLineParam,
      (lorentzPlaneBilin_coneSymmetry_eq_zero_iff_origin_mem hv).mpr horigin, mul_zero, mul_zero,
      zero_div]⟩

/-- Non-degenerate lines `affineLineParam 0 v` are $\alpha$-stationary on any `I` avoiding `0`. -/
theorem isAlphaStationaryOn_affineLineParam_zero (α : ℝ) {I : Set ℝ} {v : ℝ × ℝ}
    (hv : lorentzPlaneQuad v ≠ 0) (hI : ∀ s ∈ I, s ≠ 0) :
    IsAlphaStationaryOn α I (affineLineParam 0 v) :=
  isAlphaStationaryOn_affineLineParam_of_origin_mem α hv (fun s hs ↦ by
    rw [affineLineParam_apply, zero_add, mem_lightlikeCone_iff, lorentzPlaneQuad_smul]
    exact mul_ne_zero (pow_ne_zero 2 (hI s hs)) hv) ⟨0, by simp⟩

theorem isAlphaStationaryOn_affineLineParam_zero_Ioi (α : ℝ) {v : ℝ × ℝ}
    (hv : lorentzPlaneQuad v ≠ 0) : IsAlphaStationaryOn α (Ioi 0) (affineLineParam 0 v) :=
  isAlphaStationaryOn_affineLineParam_zero α hv fun _ hs ↦ ne_of_gt hs

theorem isAlphaStationaryOn_affineLineParam_zero_Iio (α : ℝ) {v : ℝ × ℝ}
    (hv : lorentzPlaneQuad v ≠ 0) : IsAlphaStationaryOn α (Iio 0) (affineLineParam 0 v) :=
  isAlphaStationaryOn_affineLineParam_zero α hv fun _ hs ↦ ne_of_lt hs

/-- Every non-degenerate affine line avoiding $\mathcal{C}$ on `I` is $0$-stationary. -/
theorem isAlphaStationaryOn_zero_affineLineParam {I : Set ℝ} {p₀ v : ℝ × ℝ}
    (hv : lorentzPlaneQuad v ≠ 0) (hcone : ∀ s ∈ I, affineLineParam p₀ v s ∉ lightlikeCone) :
    IsAlphaStationaryOn 0 I (affineLineParam p₀ v) :=
  isAlphaStationaryOn_iff.mpr ⟨isNonDegenerateCurveOn_affineLineParam I p₀ hv, hcone, fun s _ ↦ by
    rw [isAlphaStationaryEqAt_iff, lorentzCurvature_affineLineParam, neg_zero, zero_mul, zero_div]⟩

/-- Origin-centered hyperbolic circle branches lie in $\mathcal{C}^-$ on all of $\mathbb{R}$. -/
theorem mapsTo_hyperbolicCircleParam_zero_negLorentzCone {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) :
    MapsTo (hyperbolicCircleParam 0 r σ) univ negLorentzCone := fun s _ ↦ by
  have h := mem_hyperbolicCircleSet_iff.mp (hyperbolicCircleParam_mem_hyperbolicCircleSet 0 r hσ s)
  rw [sub_zero] at h; rw [mem_negLorentzCone_iff, h]; exact neg_neg_of_pos (sq_pos_of_pos hr)

/-- Origin-centered hyperbolic circle branches are $1$-stationary on all of $\mathbb{R}$. -/
theorem isAlphaStationaryOn_one_hyperbolicCircleParam_zero {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) :
    IsAlphaStationaryOn 1 univ (hyperbolicCircleParam 0 r σ) := by
  have hcone := mapsTo_hyperbolicCircleParam_zero_negLorentzCone hr hσ
  refine isAlphaStationaryOn_iff.mpr
    ⟨isNonDegenerateCurveOn_iff.mpr (Or.inl (isSpacelikeCurveOn_hyperbolicCircleParam 0 hr hσ)),
      fun s hs ↦ notMem_lightlikeCone_of_mem_negLorentzCone (hcone hs), fun s _ ↦ ?_⟩
  have hq : lorentzPlaneQuad (hyperbolicCircleParam 0 r σ s) = -r ^ 2 := by
    simpa [mem_hyperbolicCircleSet_iff] using hyperbolicCircleParam_mem_hyperbolicCircleSet 0 r hσ s
  rw [isAlphaStationaryEqAt_iff, lorentzCurvature_hyperbolicCircleParam 0 hr hσ s,
    lorentzUnitNormal_hyperbolicCircleParam 0 hr hσ s, hq, abs_neg, abs_of_pos (sq_pos_of_pos hr),
    hyperbolicCircleParam_apply, lorentzPlaneBilin_apply]
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add]; field_simp [hr.ne']
  linear_combination -σ * Real.cosh_sq_sub_sinh_sq s

/-- Origin-centered pseudocircle branches lie in $\mathcal{C}^+$ on all of $\mathbb{R}$. -/
theorem mapsTo_pseudocircleParam_zero_posLorentzCone {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) :
    MapsTo (pseudocircleParam 0 r σ) univ posLorentzCone := fun s _ ↦ by
  have hmem := mem_pseudocircleSet_iff.mp (pseudocircleParam_mem_pseudocircleSet 0 r hσ s)
  rw [sub_zero] at hmem; rw [mem_posLorentzCone_iff, hmem]; exact sq_pos_of_pos hr

/-- Origin-centered pseudocircle branches are $1$-stationary on all of $\mathbb{R}$. -/
theorem isAlphaStationaryOn_one_pseudocircleParam_zero {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) :
    IsAlphaStationaryOn 1 univ (pseudocircleParam 0 r σ) := by
  rw [isAlphaStationaryOn_pseudocircleParam_iff_hyperbolicCircleParam hr hσ, map_zero]
  exact isAlphaStationaryOn_one_hyperbolicCircleParam_zero hr hσ

end StationaryExamples

/-! ### 3. Complete Classification of Constant-Curvature $\alpha$-Stationary Curves -/

section ConstantCurvatureClassification

/-- For $\alpha \ne 0$, a non-degenerate affine straight line on nonempty `I` is $\alpha$-stationary
iff it avoids $\mathcal{C}$ on `I` and its affine line passes through $(0, 0)$. -/
theorem isAlphaStationaryOn_affineLineParam_iff {α : ℝ} {I : Set ℝ} {p₀ v : ℝ × ℝ}
    (hα : α ≠ 0) (hv : lorentzPlaneQuad v ≠ 0) (hI : I.Nonempty) :
    IsAlphaStationaryOn α I (affineLineParam p₀ v) ↔
      (∀ s ∈ I, affineLineParam p₀ v s ∉ lightlikeCone) ∧
        ∃ t₀ : ℝ, affineLineParam p₀ v t₀ = 0 := by
  refine ⟨fun hstat ↦ ?_, fun ⟨hcone, horigin⟩ ↦
    isAlphaStationaryOn_affineLineParam_of_origin_mem α hv hcone horigin⟩
  rcases isAlphaStationaryOn_iff.mp hstat with ⟨_, hcone, heq⟩
  obtain ⟨s₀, hs₀⟩ := hI
  have hs := isAlphaStationaryEqAt_iff.mp (heq s₀ hs₀)
  rw [lorentzCurvature_affineLineParam, lorentzPlaneBilin_unitNormal_affineLineParam, eq_comm,
    div_eq_zero_iff] at hs
  have hm := (mul_eq_zero.mp (hs.resolve_right
    (abs_ne_zero.mpr (mt mem_lightlikeCone_iff.mpr (hcone s₀ hs₀))))).resolve_left
    (neg_ne_zero.mpr hα)
  exact ⟨hcone, (lorentzPlaneBilin_coneSymmetry_eq_zero_iff_origin_mem hv).mp
    ((mul_eq_zero.mp hm).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr hv)).ne'))⟩

/-- Genuine-carrier counterexample at $\alpha = 0$: the spacelike line $s \mapsto (s, 1)$ on
$(-1/2, 1/2)$ lies in $\mathcal{C}^-$ and is $0$-stationary, yet never crosses $(0, 0)$. -/
theorem counterexample_affineLineParam_alpha_zero :
    let γ := affineLineParam (0, 1) (1, 0); let I := Ioo (-(1 : ℝ) / 2) (1 / 2)
    IsSpacelikeCurveOn I γ ∧ MapsTo γ I negLorentzCone ∧ IsAlphaStationaryOn 0 I γ ∧
      ∀ s : ℝ, γ s ≠ 0 := by
  intro γ I
  have hv : 0 < lorentzPlaneQuad ((1 : ℝ), (0 : ℝ)) := by rw [lorentzPlaneQuad_apply]; norm_num
  have hcone : MapsTo γ I negLorentzCone := fun s hs ↦ by
    rw [mem_negLorentzCone_iff]; simp only [γ, affineLineParam_apply, lorentzPlaneQuad_apply,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hs.1, hs.2]
  refine ⟨isSpacelikeCurveOn_affineLineParam I (0, 1) hv, hcone,
    isAlphaStationaryOn_zero_affineLineParam hv.ne'
      (fun s hs ↦ notMem_lightlikeCone_of_mem_negLorentzCone (hcone hs)), fun s h0 ↦ ?_⟩
  have h2 := congr_arg Prod.snd h0; simp [γ] at h2

/-- Linear independence of $\{1, \sinh, \cosh\}$ on any nonempty open $I \subseteq \mathbb{R}$. -/
theorem eq_zero_of_sinh_cosh_linear_comb {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    {A B C : ℝ} (h : ∀ s ∈ I, A * Real.sinh s + B * Real.cosh s + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hderiv1 : ∀ s ∈ I, A * Real.cosh s + B * Real.sinh s = 0 := fun s hs ↦ by
    have hev : (fun u ↦ A * Real.sinh u + B * Real.cosh u + C) =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [hI_open.mem_nhds hs] with u hu using h u hu
    exact ((((Real.hasDerivAt_sinh s).const_mul A).add
      ((Real.hasDerivAt_cosh s).const_mul B)).add_const C).unique
        (hev.hasDerivAt_iff.mpr (hasDerivAt_const s 0))
  obtain ⟨s₀, hs₀⟩ := hI_ne
  have hderiv2 : A * Real.sinh s₀ + B * Real.cosh s₀ = 0 := by
    have hev : (fun u ↦ A * Real.cosh u + B * Real.sinh u) =ᶠ[𝓝 s₀] fun _ ↦ 0 := by
      filter_upwards [hI_open.mem_nhds hs₀] with u hu using hderiv1 u hu
    exact (((Real.hasDerivAt_cosh s₀).const_mul A).add
      ((Real.hasDerivAt_sinh s₀).const_mul B)).unique
        (hev.hasDerivAt_iff.mpr (hasDerivAt_const s₀ 0))
  have h1 := hderiv1 s₀ hs₀; have h0 := h s₀ hs₀; have hcs := Real.cosh_sq_sub_sinh_sq s₀
  have hA : A = 0 := by linear_combination Real.cosh s₀ * h1 - Real.sinh s₀ * hderiv2 - A * hcs
  have hB : B = 0 := by linear_combination Real.cosh s₀ * hderiv2 - Real.sinh s₀ * h1 - B * hcs
  exact ⟨hA, hB, by linarith⟩

private theorem lorentzPlaneQuad_hyperbolicCircleParam_expand (p₀ : ℝ × ℝ) (r : ℝ) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (s : ℝ) :
    lorentzPlaneQuad (hyperbolicCircleParam p₀ r σ s) = lorentzPlaneQuad p₀ - r ^ 2 +
      2 * r * p₀.1 * Real.sinh s - 2 * σ * r * p₀.2 * Real.cosh s := by
  rw [hyperbolicCircleParam_apply, lorentzPlaneQuad_apply, lorentzPlaneQuad_apply]
  linear_combination -r ^ 2 * Real.cosh_sq_sub_sinh_sq s - r ^ 2 * Real.cosh s ^ 2 * hσ

private theorem lorentzPlaneBilin_unitNormal_hyperbolicCircleParam_expand (p₀ : ℝ × ℝ) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) (s : ℝ) :
    lorentzPlaneBilin (lorentzUnitNormal (hyperbolicCircleParam p₀ r σ) s)
        (hyperbolicCircleParam p₀ r σ s) =
      σ * p₀.1 * Real.sinh s - p₀.2 * Real.cosh s - σ * r := by
  rw [lorentzUnitNormal_hyperbolicCircleParam p₀ hr hσ s, hyperbolicCircleParam_apply,
    lorentzPlaneBilin_apply]
  linear_combination -σ * r * Real.cosh_sq_sub_sinh_sq s

private theorem exists_rapidity_of_quad_eq_neg_sq {x y r : ℝ} (hr : 0 < r)
    (hq : x ^ 2 - y ^ 2 = -r ^ 2) (hy : 0 < y) :
    ∃ s₀ : ℝ, x = r * Real.sinh s₀ ∧ y = r * Real.cosh s₀ := by
  have hy_gt : |x| < y := by
    simpa [abs_of_pos hy] using sq_lt_sq.mp (by linarith [sq_pos_of_pos hr] : x ^ 2 < y ^ 2)
  let s₀ := Real.log ((y + x) / r)
  have hexp : Real.exp s₀ = (y + x) / r := Real.exp_log (div_pos (by linarith [neg_abs_le x]) hr)
  have hexp_neg : Real.exp (-s₀) = (y - x) / r := by
    rw [Real.exp_neg, hexp]; exact inv_eq_of_mul_eq_one_right (by field_simp [hr.ne']; linarith)
  exact ⟨s₀, by rw [Real.sinh_eq, hexp, hexp_neg]; field_simp [hr.ne']; ring,
    by rw [Real.cosh_eq, hexp, hexp_neg]; field_simp [hr.ne']; ring⟩

/-- When $Q(p_0) = -r^2$, `hyperbolicCircleParam p₀ r σ` avoids $0$ iff $0 < \sigma p_{0, 2}$. -/
theorem hyperbolicCircleParam_ne_zero_iff_pos {p₀ : ℝ × ℝ} {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) (hq : lorentzPlaneQuad p₀ = -r ^ 2) :
    (∀ s : ℝ, hyperbolicCircleParam p₀ r σ s ≠ 0) ↔ 0 < σ * p₀.2 := by
  have hqy : p₀.1 ^ 2 - (σ * p₀.2) ^ 2 = -r ^ 2 := by
    rw [lorentzPlaneQuad_apply] at hq; linear_combination hq - p₀.2 ^ 2 * hσ
  have hσy_ne : σ * p₀.2 ≠ 0 := fun h0 ↦ by
    rw [h0] at hqy; nlinarith [sq_nonneg p₀.1, sq_pos_of_pos hr]
  refine ⟨fun hne ↦ ?_, fun hpos s hs0 ↦ ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨s₀, hx, hy⟩ := exists_rapidity_of_quad_eq_neg_sq hr
      (by linear_combination hqy : (-p₀.1) ^ 2 - (-(σ * p₀.2)) ^ 2 = -r ^ 2)
      (lt_of_le_of_ne (neg_nonneg.mpr hle) (neg_ne_zero.mpr hσy_ne).symm)
    have hy' : p₀.2 = -(σ * r * Real.cosh s₀) := by linear_combination -σ * hy - p₀.2 * hσ
    exact hne s₀ (by rw [hyperbolicCircleParam_apply]; ext <;> simp <;> linarith)
  · have h2 : p₀.2 + σ * r * Real.cosh s = 0 := by simpa using congr_arg Prod.snd hs0
    linarith [show σ * p₀.2 + r * Real.cosh s = 0 by
      linear_combination σ * h2 - r * Real.cosh s * hσ, mul_pos hr (Real.cosh_pos s)]

/-- When $Q(p_0) = -r^2$ and $0 < \sigma p_{0, 2}$, `hyperbolicCircleParam p₀ r σ` maps $\mathbb{R}$
into $\mathcal{C}^-$ and is $2$-stationary on $\mathbb{R}$. -/
theorem mapsTo_negLorentzCone_and_isAlphaStationaryOn_two_hyperbolicCircleParam {p₀ : ℝ × ℝ}
    {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hq : lorentzPlaneQuad p₀ = -r ^ 2)
    (hpos : 0 < σ * p₀.2) :
    MapsTo (hyperbolicCircleParam p₀ r σ) univ negLorentzCone ∧
      IsAlphaStationaryOn 2 univ (hyperbolicCircleParam p₀ r σ) := by
  have hqy : p₀.1 ^ 2 - (σ * p₀.2) ^ 2 = -r ^ 2 := by
    rw [lorentzPlaneQuad_apply] at hq; linear_combination hq - p₀.2 ^ 2 * hσ
  obtain ⟨s₀, hx, hy⟩ := exists_rapidity_of_quad_eq_neg_sq hr hqy hpos
  have hp2 : p₀.2 = σ * r * Real.cosh s₀ := by linear_combination σ * hy - p₀.2 * hσ
  have hcone : MapsTo (hyperbolicCircleParam p₀ r σ) univ negLorentzCone := fun s _ ↦ by
    rw [mem_negLorentzCone_iff, hyperbolicCircleParam_apply, lorentzPlaneQuad_apply, hx, hp2]
    have hexp : (r * Real.sinh s₀ + r * Real.sinh s) ^ 2 -
        (σ * r * Real.cosh s₀ + σ * r * Real.cosh s) ^ 2 = -2 * r ^ 2 * (Real.cosh (s - s₀) + 1) :=
      by rw [Real.cosh_sub]; linear_combination -r ^ 2 * Real.cosh_sq_sub_sinh_sq s -
          r ^ 2 * Real.cosh_sq_sub_sinh_sq s₀ - r ^ 2 * (Real.cosh s₀ + Real.cosh s) ^ 2 * hσ
    rw [hexp]; nlinarith [sq_pos_of_pos hr, Real.cosh_pos (s - s₀)]
  refine ⟨hcone, isAlphaStationaryOn_iff.mpr
    ⟨isNonDegenerateCurveOn_iff.mpr (Or.inl (isSpacelikeCurveOn_hyperbolicCircleParam p₀ hr hσ)),
      fun s hs ↦ notMem_lightlikeCone_of_mem_negLorentzCone (hcone hs), fun s _ ↦ ?_⟩⟩
  have hneg_s := mem_negLorentzCone_iff.mp (hcone (mem_univ s))
  rw [isAlphaStationaryEqAt_iff, lorentzCurvature_hyperbolicCircleParam p₀ hr hσ s,
    abs_of_neg hneg_s, lorentzPlaneBilin_unitNormal_hyperbolicCircleParam_expand p₀ hr hσ s,
    div_eq_div_iff hr.ne' (neg_ne_zero.mpr hneg_s.ne),
    lorentzPlaneQuad_hyperbolicCircleParam_expand p₀ r hσ s, hq]
  linear_combination 2 * r * p₀.2 * Real.cosh s * hσ

/-- When `hyperbolicCircleParam p₀ r σ s₀ = 0`, away from `s₀` the branch lies in $\mathcal{C}^+$
and is $(-2)$-stationary. -/
theorem mapsTo_posLorentzCone_and_isAlphaStationaryOn_neg_two_hyperbolicCircleParam {p₀ : ℝ × ℝ}
    {r σ s₀ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hs₀ : hyperbolicCircleParam p₀ r σ s₀ = 0) :
    MapsTo (hyperbolicCircleParam p₀ r σ) {s | s ≠ s₀} posLorentzCone ∧
      IsAlphaStationaryOn (-2) {s | s ≠ s₀} (hyperbolicCircleParam p₀ r σ) := by
  have hx : p₀.1 = -r * Real.sinh s₀ := by
    linarith [show p₀.1 + r * Real.sinh s₀ = 0 by simpa using congr_arg Prod.fst hs₀]
  have hy : p₀.2 = -σ * r * Real.cosh s₀ := by
    linarith [show p₀.2 + σ * r * Real.cosh s₀ = 0 by simpa using congr_arg Prod.snd hs₀]
  have hq : lorentzPlaneQuad p₀ = -r ^ 2 := by
    rw [lorentzPlaneQuad_apply, hx, hy]
    linear_combination -r ^ 2 * Real.cosh_sq_sub_sinh_sq s₀ - r ^ 2 * Real.cosh s₀ ^ 2 * hσ
  have hcone : MapsTo (hyperbolicCircleParam p₀ r σ) {s | s ≠ s₀} posLorentzCone := fun s hs ↦ by
    rw [mem_posLorentzCone_iff, hyperbolicCircleParam_apply, lorentzPlaneQuad_apply, hx, hy]
    have hexp : (-r * Real.sinh s₀ + r * Real.sinh s) ^ 2 -
        (-σ * r * Real.cosh s₀ + σ * r * Real.cosh s) ^ 2 = 2 * r ^ 2 * (Real.cosh (s - s₀) - 1) :=
      by rw [Real.cosh_sub]; linear_combination -r ^ 2 * Real.cosh_sq_sub_sinh_sq s -
          r ^ 2 * Real.cosh_sq_sub_sinh_sq s₀ - r ^ 2 * (Real.cosh s - Real.cosh s₀) ^ 2 * hσ
    rw [hexp]; nlinarith [sq_pos_of_pos hr, Real.one_lt_cosh.mpr (sub_ne_zero.mpr hs)]
  refine ⟨hcone, isAlphaStationaryOn_iff.mpr ⟨isNonDegenerateCurveOn_mono
    (isNonDegenerateCurveOn_iff.mpr (Or.inl (isSpacelikeCurveOn_hyperbolicCircleParam p₀ hr hσ)))
    (subset_univ _), fun s hs ↦ notMem_lightlikeCone_of_mem_posLorentzCone (hcone hs),
    fun s hs ↦ ?_⟩⟩
  have hpos_s := mem_posLorentzCone_iff.mp (hcone hs)
  rw [isAlphaStationaryEqAt_iff, lorentzCurvature_hyperbolicCircleParam p₀ hr hσ s,
    abs_of_pos hpos_s, lorentzPlaneBilin_unitNormal_hyperbolicCircleParam_expand p₀ hr hσ s,
    div_eq_div_iff hr.ne' hpos_s.ne', lorentzPlaneQuad_hyperbolicCircleParam_expand p₀ r hσ s, hq]
  linear_combination -2 * r * p₀.2 * Real.cosh s * hσ

private theorem hyperbolicCircle_stat_coeffs {α ε r σ : ℝ} {I : Set ℝ} {p₀ : ℝ × ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hstat : IsAlphaStationaryOn α I (hyperbolicCircleParam p₀ r σ))
    (habs : ∀ s ∈ I, |lorentzPlaneQuad (hyperbolicCircleParam p₀ r σ s)| =
      ε * lorentzPlaneQuad (hyperbolicCircleParam p₀ r σ s)) :
    (2 * ε + α) * r * p₀.1 = 0 ∧ -(2 * ε + α) * σ * r * p₀.2 = 0 ∧
      ε * lorentzPlaneQuad p₀ - (ε + α) * r ^ 2 = 0 := by
  rcases isAlphaStationaryOn_iff.mp hstat with ⟨_, hcone, heq⟩
  refine eq_zero_of_sinh_cosh_linear_comb hI_open hI_ne fun s hs ↦ ?_
  have hs_eq := isAlphaStationaryEqAt_iff.mp (heq s hs)
  rw [lorentzCurvature_hyperbolicCircleParam p₀ hr hσ s,
    lorentzPlaneBilin_unitNormal_hyperbolicCircleParam_expand p₀ hr hσ s,
    div_eq_div_iff hr.ne' (abs_ne_zero.mpr (mt mem_lightlikeCone_iff.mpr (hcone s hs))), habs s hs,
    lorentzPlaneQuad_hyperbolicCircleParam_expand p₀ r hσ s] at hs_eq
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> linarith

private theorem eq_zero_of_mul_coords_eq_zero {c r σ : ℝ} {p₀ : ℝ × ℝ} (hr : 0 < r)
    (hσ : σ ^ 2 = 1) (hp₀ : p₀ ≠ 0) (hA : c * r * p₀.1 = 0) (hB : -c * σ * r * p₀.2 = 0) :
    c = 0 := by
  by_contra hc
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ; norm_num at hσ
  exact hp₀ (Prod.ext ((mul_eq_zero.mp hA).resolve_left (mul_ne_zero hc hr.ne'))
    ((mul_eq_zero.mp hB).resolve_left
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) hσ_ne) hr.ne')))

/-- Complete classification of $\alpha$-stationary hyperbolic circle branches in $\mathcal{C}^-$. -/
theorem isAlphaStationaryOn_hyperbolicCircleParam_negLorentzCone_iff {α : ℝ} {I : Set ℝ}
    {p₀ : ℝ × ℝ} {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hcone : MapsTo (hyperbolicCircleParam p₀ r σ) I negLorentzCone) :
    IsAlphaStationaryOn α I (hyperbolicCircleParam p₀ r σ) ↔
      (p₀ = 0 ∧ α = 1) ∨ (p₀ ≠ 0 ∧ α = 2 ∧ lorentzPlaneQuad p₀ = -r ^ 2 ∧
        ∀ s : ℝ, hyperbolicCircleParam p₀ r σ s ≠ 0) := by
  refine ⟨fun hstat ↦ ?_, ?_⟩
  · obtain ⟨hA, hB, hC⟩ := hyperbolicCircle_stat_coeffs (ε := -1) hr hσ hI_open hI_ne hstat
      fun s hs ↦ by rw [abs_lorentzPlaneQuad_of_mem_negLorentzCone (hcone hs)]; ring
    by_cases hp₀ : p₀ = 0
    · rw [hp₀, lorentzPlaneQuad_apply] at hC; simp only [Prod.fst_zero, Prod.snd_zero] at hC
      exact Or.inl ⟨hp₀, by nlinarith [sq_pos_of_pos hr]⟩
    · have hα2 : α = 2 := by
        linarith [eq_zero_of_mul_coords_eq_zero hr hσ hp₀ hA (by linear_combination hB)]
      have hqp₀ : lorentzPlaneQuad p₀ = -r ^ 2 := by rw [hα2] at hC; linarith
      refine Or.inr ⟨hp₀, hα2, hqp₀, fun s hs0 ↦ ?_⟩
      obtain ⟨s₁, hs₁⟩ := hI_ne
      exact lt_asymm (mem_negLorentzCone_iff.mp (hcone hs₁)) (mem_posLorentzCone_iff.mp
        ((mapsTo_posLorentzCone_and_isAlphaStationaryOn_neg_two_hyperbolicCircleParam hr hσ hs0).1
          fun heq_s ↦ (mem_negLorentzCone_iff.mp (hcone hs₁)).ne
            (by rw [heq_s, hs0, lorentzPlaneQuad_apply]; norm_num)))
  · rintro (⟨rfl, rfl⟩ | ⟨_, rfl, hqp₀, hne0⟩)
    · exact isAlphaStationaryOn_mono (isAlphaStationaryOn_one_hyperbolicCircleParam_zero hr hσ)
        (subset_univ I)
    · exact isAlphaStationaryOn_mono
        (mapsTo_negLorentzCone_and_isAlphaStationaryOn_two_hyperbolicCircleParam hr hσ hqp₀
          ((hyperbolicCircleParam_ne_zero_iff_pos hr hσ hqp₀).mp hne0)).2 (subset_univ I)

/-- Complete classification of $\alpha$-stationary hyperbolic circle branches in $\mathcal{C}^+$. -/
theorem isAlphaStationaryOn_hyperbolicCircleParam_posLorentzCone_iff {α : ℝ} {I : Set ℝ}
    {p₀ : ℝ × ℝ} {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hcone : MapsTo (hyperbolicCircleParam p₀ r σ) I posLorentzCone) :
    IsAlphaStationaryOn α I (hyperbolicCircleParam p₀ r σ) ↔
      p₀ ≠ 0 ∧ α = -2 ∧ lorentzPlaneQuad p₀ = -r ^ 2 ∧
        (0 : ℝ × ℝ) ∈ range (hyperbolicCircleParam p₀ r σ) := by
  refine ⟨fun hstat ↦ ?_, ?_⟩
  · obtain ⟨hA, hB, hC⟩ := hyperbolicCircle_stat_coeffs (ε := 1) hr hσ hI_open hI_ne hstat
      fun s hs ↦ by rw [abs_lorentzPlaneQuad_of_mem_posLorentzCone (hcone hs), one_mul]
    obtain ⟨s₁, hs₁⟩ := hI_ne
    have hp₀ : p₀ ≠ 0 := fun h0 ↦ lt_asymm
      (mem_negLorentzCone_iff.mp (mapsTo_hyperbolicCircleParam_zero_negLorentzCone hr hσ
        (mem_univ s₁))) (mem_posLorentzCone_iff.mp (h0 ▸ hcone hs₁))
    have hα_neg2 : α = -2 := by
      linarith [eq_zero_of_mul_coords_eq_zero hr hσ hp₀ hA (by linear_combination hB)]
    have hqp₀ : lorentzPlaneQuad p₀ = -r ^ 2 := by rw [hα_neg2] at hC; linarith
    refine ⟨hp₀, hα_neg2, hqp₀, by_contra fun hnot_mem ↦ lt_asymm (mem_negLorentzCone_iff.mp
      ((mapsTo_negLorentzCone_and_isAlphaStationaryOn_two_hyperbolicCircleParam hr hσ hqp₀
        ((hyperbolicCircleParam_ne_zero_iff_pos hr hσ hqp₀).mp fun s hs0 ↦ hnot_mem ⟨s, hs0⟩)).1
        (mem_univ s₁))) (mem_posLorentzCone_iff.mp (hcone hs₁))⟩
  · rintro ⟨_, rfl, _, ⟨s₀, hs₀⟩⟩
    refine isAlphaStationaryOn_mono
      (mapsTo_posLorentzCone_and_isAlphaStationaryOn_neg_two_hyperbolicCircleParam hr hσ hs₀).2
      fun s hs heq_s ↦ ?_
    have hpos_s := mem_posLorentzCone_iff.mp (hcone hs)
    rw [heq_s, hs₀, lorentzPlaneQuad_apply] at hpos_s; norm_num at hpos_s

/-- When $Q(p_0) = r^2$, `pseudocircleParam p₀ r σ` avoids $0$ iff $0 < \sigma p_{0, 1}$. -/
theorem pseudocircleParam_ne_zero_iff_pos {p₀ : ℝ × ℝ} {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) (hq : lorentzPlaneQuad p₀ = r ^ 2) :
    (∀ s : ℝ, pseudocircleParam p₀ r σ s ≠ 0) ↔ 0 < σ * p₀.1 := by
  simp only [pseudocircleParam_eq_coneSymmetry_hyperbolicCircleParam, coneSymmetry.map_ne_zero_iff]
  exact (hyperbolicCircleParam_ne_zero_iff_pos hr hσ
    (by rw [lorentzPlaneQuad_coneSymmetry, hq])).trans (by simp)

/-- For $Q(p_0) = r^2$ and $0 < \sigma p_{0, 1}$, `pseudocircleParam p₀ r σ` is $2$-stationary
in $\mathcal{C}^+$ on $\mathbb{R}$. -/
theorem mapsTo_posLorentzCone_and_isAlphaStationaryOn_two_pseudocircleParam {p₀ : ℝ × ℝ}
    {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hq : lorentzPlaneQuad p₀ = r ^ 2)
    (hpos : 0 < σ * p₀.1) :
    MapsTo (pseudocircleParam p₀ r σ) univ posLorentzCone ∧
      IsAlphaStationaryOn 2 univ (pseudocircleParam p₀ r σ) := by
  rcases mapsTo_negLorentzCone_and_isAlphaStationaryOn_two_hyperbolicCircleParam hr hσ
    (by rw [lorentzPlaneQuad_coneSymmetry, hq]) (by simpa using hpos) with ⟨hcone, hstat⟩
  exact ⟨fun s hs ↦ pseudocircleParam_eq_coneSymmetry_hyperbolicCircleParam p₀ r σ s ▸
    coneSymmetry_mem_posLorentzCone_iff.mpr (hcone hs),
    (isAlphaStationaryOn_pseudocircleParam_iff_hyperbolicCircleParam hr hσ).mpr hstat⟩

/-- Away from `s₀` with `pseudocircleParam p₀ r σ s₀ = 0`, the branch is $(-2)$-stationary in
$\mathcal{C}^-$. -/
theorem mapsTo_negLorentzCone_and_isAlphaStationaryOn_neg_two_pseudocircleParam {p₀ : ℝ × ℝ}
    {r σ s₀ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hs₀ : pseudocircleParam p₀ r σ s₀ = 0) :
    MapsTo (pseudocircleParam p₀ r σ) {s | s ≠ s₀} negLorentzCone ∧
      IsAlphaStationaryOn (-2) {s | s ≠ s₀} (pseudocircleParam p₀ r σ) := by
  rw [pseudocircleParam_eq_coneSymmetry_hyperbolicCircleParam, coneSymmetry.map_eq_zero_iff] at hs₀
  rcases mapsTo_posLorentzCone_and_isAlphaStationaryOn_neg_two_hyperbolicCircleParam hr hσ hs₀
    with ⟨hcone, hstat⟩
  exact ⟨fun s hs ↦ pseudocircleParam_eq_coneSymmetry_hyperbolicCircleParam p₀ r σ s ▸
    coneSymmetry_mem_negLorentzCone_iff.mpr (hcone hs),
    (isAlphaStationaryOn_pseudocircleParam_iff_hyperbolicCircleParam hr hσ).mpr hstat⟩

/-- Complete classification of $\alpha$-stationary pseudocircle branches in $\mathcal{C}^+$. -/
theorem isAlphaStationaryOn_pseudocircleParam_posLorentzCone_iff {α : ℝ} {I : Set ℝ}
    {p₀ : ℝ × ℝ} {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hcone : MapsTo (pseudocircleParam p₀ r σ) I posLorentzCone) :
    IsAlphaStationaryOn α I (pseudocircleParam p₀ r σ) ↔
      (p₀ = 0 ∧ α = 1) ∨ (p₀ ≠ 0 ∧ α = 2 ∧ lorentzPlaneQuad p₀ = r ^ 2 ∧
        ∀ s : ℝ, pseudocircleParam p₀ r σ s ≠ 0) := by
  rw [isAlphaStationaryOn_pseudocircleParam_iff_hyperbolicCircleParam hr hσ,
    isAlphaStationaryOn_hyperbolicCircleParam_negLorentzCone_iff hr hσ hI_open hI_ne fun s hs ↦
      coneSymmetry_mem_posLorentzCone_iff.mp
        (pseudocircleParam_eq_coneSymmetry_hyperbolicCircleParam p₀ r σ s ▸ hcone hs)]
  simp only [coneSymmetry.map_eq_zero_iff, coneSymmetry.map_ne_zero_iff,
    lorentzPlaneQuad_coneSymmetry, neg_inj, pseudocircleParam_eq_coneSymmetry_hyperbolicCircleParam]

/-- Complete classification of $\alpha$-stationary pseudocircle branches in $\mathcal{C}^-$. -/
theorem isAlphaStationaryOn_pseudocircleParam_negLorentzCone_iff {α : ℝ} {I : Set ℝ}
    {p₀ : ℝ × ℝ} {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hcone : MapsTo (pseudocircleParam p₀ r σ) I negLorentzCone) :
    IsAlphaStationaryOn α I (pseudocircleParam p₀ r σ) ↔
      p₀ ≠ 0 ∧ α = -2 ∧ lorentzPlaneQuad p₀ = r ^ 2 ∧
        (0 : ℝ × ℝ) ∈ range (pseudocircleParam p₀ r σ) := by
  rw [isAlphaStationaryOn_pseudocircleParam_iff_hyperbolicCircleParam hr hσ,
    isAlphaStationaryOn_hyperbolicCircleParam_posLorentzCone_iff hr hσ hI_open hI_ne fun s hs ↦
      coneSymmetry_mem_negLorentzCone_iff.mp
        (pseudocircleParam_eq_coneSymmetry_hyperbolicCircleParam p₀ r σ s ▸ hcone hs)]
  simp only [mem_range, coneSymmetry.map_eq_zero_iff, coneSymmetry.map_ne_zero_iff,
    lorentzPlaneQuad_coneSymmetry, neg_inj, pseudocircleParam_eq_coneSymmetry_hyperbolicCircleParam]

end ConstantCurvatureClassification

end Papers.arxiv_2508_17314
end
