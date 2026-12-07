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

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Lorentz--Minkowski Plane Metric, Causal Cones, and Linear Isometries

Foundational metric, causal-cone, and symmetry API on the Lorentz--Minkowski plane
$\mathbb{L}^2 = (\mathbb{R} \times \mathbb{R}, dx^2 - dy^2)$ for `arXiv:2508.17314v1` under
standard Lean axioms:

- Lorentzian bilinear and quadratic forms bridged to `TauCeti.Manifold.minkowskiMetric2`,
  `TauCeti.lorentzForm`, `TauCeti.minkowskiNormSq`, and `PseudoEuclidean.signedBilinForm`;
- Lightlike cone $\mathcal{C}$, negative and positive cones $\mathcal{C}^-$ and $\mathcal{C}^+$,
  their four connected components, shifted cones, and causal-future characterization via
  `TauCeti.Manifold.CausalLe` on `TauCeti.Manifold.minkowskiTimeOrientation2`;
- Lightlike-cone symmetry $\Phi(x, y) = (y, x)$, spatial/temporal reflections, hyperbolic boosts,
  and the complete classification of linear Lorentzian isometries $O(1, 1)$.

## Main declarations

- `Papers.arxiv_2508_17314.lorentzPlaneBilin`, `Papers.arxiv_2508_17314.lorentzPlaneQuad`,
  `Papers.arxiv_2508_17314.lorentzPlaneBilin_eq_minkowskiMetric2`,
  `Papers.arxiv_2508_17314.lorentzPlaneIsometryEquivSignedBilin`
- `Papers.arxiv_2508_17314.lightlikeCone`, `Papers.arxiv_2508_17314.negLorentzCone`,
  `Papers.arxiv_2508_17314.posLorentzCone`, `Papers.arxiv_2508_17314.upperNegCone`,
  `Papers.arxiv_2508_17314.lowerNegCone`, `Papers.arxiv_2508_17314.rightPosCone`,
  `Papers.arxiv_2508_17314.leftPosCone`, `Papers.arxiv_2508_17314.literalShiftedCone`,
  `Papers.arxiv_2508_17314.upperShiftedCone`, `Papers.arxiv_2508_17314.farFromLightlikeCone`,
  `Papers.arxiv_2508_17314.causalLe_minkowskiTimeOrientation2_of_mem_upperShiftedCone`
- `Papers.arxiv_2508_17314.coneSymmetry`, `Papers.arxiv_2508_17314.reflectX`,
  `Papers.arxiv_2508_17314.reflectY`, `Papers.arxiv_2508_17314.lorentzBoost`,
  `Papers.arxiv_2508_17314.isIsometry_lorentzPlaneBilin_iff`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`):
  - Section 1 (lines 73--82): `lorentzPlaneBilin`, `lorentzPlaneQuad`, `lightlikeCone`,
    `negLorentzCone`, `posLorentzCone`, `upperNegCone`, `lowerNegCone`, `rightPosCone`,
    `leftPosCone`.
  - Section 2 (lines 248--257): `literalShiftedCone`, `upperShiftedCone`, `farFromLightlikeCone`,
    `causalLe_minkowskiTimeOrientation2_of_mem_upperShiftedCone`.
  - Section 3 (lines 274--277, 311--312) and Section 4 (lines 392--393): `coneSymmetry`,
    `reflectX`, `reflectY`, `lorentzBoost`, `isIsometry_lorentzPlaneBilin_iff`.

## Formalization Notes

In Section 2 (lines 248--256 of `arXiv:2508.17314v1`), the literal shifted set
$\mathcal{C}_\delta = \{(x, y) : x^2 - (y - \delta)^2 < 0\}$ (`literalShiftedCone`) widens rather
than narrows the lower timelike cone $y < 0$ when $\delta > 0$; `literalShiftedCone`, its upper
component `upperShiftedCone` ($y \ge \delta$), and the reflection-symmetric locus
`farFromLightlikeCone` ($|y| - |x| > \delta$) are formalized and related explicitly here.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_17314

open Filter Manifold PseudoEuclidean Set TauCeti.Manifold
open scoped ContDiff Topology

/-! ### 1. Lorentz--Minkowski Plane $\mathbb{L}^2 = (\mathbb{R} \times \mathbb{R}, dx^2 - dy^2)$ -/

section LorentzPlaneMetric

/-- The Lorentz--Minkowski symmetric bilinear form $\langle p, q\rangle = p_1 q_1 - p_2 q_2$. -/
def lorentzPlaneBilin : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.BilinForm.comp (LinearMap.mul ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) -
    LinearMap.BilinForm.comp (LinearMap.mul ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)

theorem lorentzPlaneBilin_def :
    lorentzPlaneBilin =
      LinearMap.BilinForm.comp (LinearMap.mul ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) -
        LinearMap.BilinForm.comp (LinearMap.mul ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)
          (LinearMap.snd ℝ ℝ ℝ) := by rfl

@[simp, grind =] theorem lorentzPlaneBilin_apply (p q : ℝ × ℝ) :
    lorentzPlaneBilin p q = p.1 * q.1 - p.2 * q.2 := by rfl

theorem lorentzPlaneBilin_comm (p q : ℝ × ℝ) :
    lorentzPlaneBilin p q = lorentzPlaneBilin q p := by simp [mul_comm]

/-- The Lorentz--Minkowski bilinear form is symmetric. -/
theorem isSymm_lorentzPlaneBilin : lorentzPlaneBilin.IsSymm := ⟨lorentzPlaneBilin_comm⟩

/-- The Lorentz--Minkowski bilinear form is left-separating. -/
theorem separatingLeft_lorentzPlaneBilin : lorentzPlaneBilin.SeparatingLeft := fun p hp ↦ by
  have h1 := hp (1, 0); have h2 := hp (0, 1)
  simp only [lorentzPlaneBilin_apply, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
  exact Prod.ext h1 h2

/-- The Lorentz--Minkowski bilinear form is nondegenerate. -/
theorem nondegenerate_lorentzPlaneBilin : lorentzPlaneBilin.Nondegenerate :=
  ⟨separatingLeft_lorentzPlaneBilin, fun q hq ↦
    separatingLeft_lorentzPlaneBilin q fun p ↦ (lorentzPlaneBilin_comm q p).trans (hq p)⟩

/-- Identification of `lorentzPlaneBilin` with the canonical smooth Lorentzian metric
`TauCeti.Manifold.minkowskiMetric2` on `ℝ × ℝ` at every basepoint `x`. -/
theorem lorentzPlaneBilin_eq_minkowskiMetric2 (x : ℝ × ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    lorentzPlaneBilin (v : ℝ × ℝ) (w : ℝ × ℝ) = minkowskiMetric2 x v w := by
  rw [minkowskiMetric2_apply]; rfl

/-- Product rule for `HasDerivWithinAt` of `lorentzPlaneBilin` along two curves. -/
theorem hasDerivWithinAt_lorentzPlaneBilin {u v : ℝ → ℝ × ℝ} {u' v' : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r ↦ lorentzPlaneBilin (u r) (v r))
      (lorentzPlaneBilin u' (v t) + lorentzPlaneBilin (u t) v') s t := by
  have hu1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu
  have hv1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hv
  have hu2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu
  have hv2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hv
  exact ((hu1.mul hv1).sub (hu2.mul hv2)).congr_deriv (by simp; ring)

/-- Product rule for `HasDerivAt` of `lorentzPlaneBilin` along two curves. -/
theorem hasDerivAt_lorentzPlaneBilin {u v : ℝ → ℝ × ℝ} {u' v' : ℝ × ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ lorentzPlaneBilin (u s) (v s))
      (lorentzPlaneBilin u' (v t) + lorentzPlaneBilin (u t) v') t := by
  rw [← hasDerivWithinAt_univ] at hu hv ⊢; exact hasDerivWithinAt_lorentzPlaneBilin hu hv

/-- Lorentz--Minkowski quadratic form $Q(p) = p_1^2 - p_2^2$ on $\mathbb{R} \times \mathbb{R}$. -/
def lorentzPlaneQuad (p : ℝ × ℝ) : ℝ := p.1 ^ 2 - p.2 ^ 2

theorem lorentzPlaneQuad_def : lorentzPlaneQuad = fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2 := by rfl

@[simp, grind =] theorem lorentzPlaneQuad_apply (p : ℝ × ℝ) :
    lorentzPlaneQuad p = p.1 ^ 2 - p.2 ^ 2 := by rfl

theorem lorentzPlaneQuad_eq_bilin_self (p : ℝ × ℝ) :
    lorentzPlaneQuad p = lorentzPlaneBilin p p := by simp [sq]

theorem lorentzPlaneQuad_smul (c : ℝ) (p : ℝ × ℝ) :
    lorentzPlaneQuad (c • p) = c ^ 2 * lorentzPlaneQuad p := by simp; ring

theorem lorentzPlaneQuad_neg (p : ℝ × ℝ) : lorentzPlaneQuad (-p) = lorentzPlaneQuad p := by simp

theorem lorentzPlaneQuad_add (p q : ℝ × ℝ) :
    lorentzPlaneQuad (p + q) =
      lorentzPlaneQuad p + 2 * lorentzPlaneBilin p q + lorentzPlaneQuad q := by simp; ring

theorem lorentzPlaneQuad_sub (p q : ℝ × ℝ) :
    lorentzPlaneQuad (p - q) =
      lorentzPlaneQuad p - 2 * lorentzPlaneBilin p q + lorentzPlaneQuad q := by simp; ring

@[fun_prop] theorem continuous_lorentzPlaneQuad : Continuous lorentzPlaneQuad := by
  rw [lorentzPlaneQuad_def]; fun_prop

/-- Fréchet derivative of `lorentzPlaneQuad` at `p`, equal to $v \mapsto 2\langle p, v\rangle$. -/
theorem hasFDerivAt_lorentzPlaneQuad (p : ℝ × ℝ) :
    HasFDerivAt lorentzPlaneQuad (2 • lorentzPlaneBilin p).toContinuousLinearMap p := by
  rw [lorentzPlaneQuad_def]
  exact (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).sub
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp; ring)

/-- Chain rule for `HasDerivWithinAt` of `lorentzPlaneQuad` along a curve. -/
theorem hasDerivWithinAt_lorentzPlaneQuad {u : ℝ → ℝ × ℝ} {u' : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r ↦ lorentzPlaneQuad (u r)) (2 * lorentzPlaneBilin (u t) u') s t :=
  ((hasDerivWithinAt_lorentzPlaneBilin hu hu).congr
    (fun r _ ↦ lorentzPlaneQuad_eq_bilin_self (u r))
    (lorentzPlaneQuad_eq_bilin_self (u t))).congr_deriv (by simp; ring)

/-- Chain rule for `HasDerivAt` of `lorentzPlaneQuad` along a curve. -/
theorem hasDerivAt_lorentzPlaneQuad {u : ℝ → ℝ × ℝ} {u' : ℝ × ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ lorentzPlaneQuad (u s)) (2 * lorentzPlaneBilin (u t) u') t := by
  rw [← hasDerivWithinAt_univ] at hu ⊢; exact hasDerivWithinAt_lorentzPlaneQuad hu

/-- Identification of `lorentzPlaneQuad` with `TauCeti.minkowskiNormSq`. -/
theorem lorentzPlaneQuad_eq_minkowskiNormSq (p : ℝ × ℝ) :
    lorentzPlaneQuad p = TauCeti.minkowskiNormSq p := by
  rw [TauCeti.minkowskiNormSq_def, lorentzPlaneQuad_apply, Real.norm_eq_abs, sq_abs]

/-- Identification of `lorentzPlaneBilin` with `TauCeti.lorentzForm`. -/
theorem lorentzPlaneBilin_eq_neg_lorentzForm_swap (p q : ℝ × ℝ) :
    lorentzPlaneBilin p q = -TauCeti.lorentzForm p q ∧
      lorentzPlaneBilin p q = TauCeti.lorentzForm p.swap q.swap := by
  constructor <;> simp [mul_comm]

private def prodEquivFin2 : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun u := (u 0, u 1)
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by simp
  right_inv u := by ext i; fin_cases i <;> simp

/-- Isometric equivalence between `lorentzPlaneBilin` and
`PseudoEuclidean.signedBilinForm (pseudoEuclideanSign 2 1)`. -/
def lorentzPlaneIsometryEquivSignedBilin :
    LinearMap.BilinForm.IsometryEquiv lorentzPlaneBilin
      (signedBilinForm (pseudoEuclideanSign 2 1)) where
  toLinearEquiv := prodEquivFin2
  map_app' p q := by
    rw [signedBilinForm_apply, Fin.sum_univ_two, lorentzPlaneBilin_apply]
    change pseudoEuclideanSign 2 1 0 * p.1 * q.1 + pseudoEuclideanSign 2 1 1 * p.2 * q.2 = _
    rw [pseudoEuclideanSign_apply, pseudoEuclideanSign_apply]; norm_num; ring

theorem lorentzPlaneIsometryEquivSignedBilin_def (p : ℝ × ℝ) :
    (lorentzPlaneIsometryEquivSignedBilin : (ℝ × ℝ) → (Fin 2 → ℝ)) p = ![p.1, p.2] := by rfl

@[simp, grind =] theorem lorentzPlaneIsometryEquivSignedBilin_apply (p : ℝ × ℝ) :
    lorentzPlaneIsometryEquivSignedBilin p = ![p.1, p.2] := by rfl

@[simp, grind =] theorem lorentzPlaneIsometryEquivSignedBilin_symm_apply (u : Fin 2 → ℝ) :
    lorentzPlaneIsometryEquivSignedBilin.symm u = (u 0, u 1) := by rfl

/-- `lorentzPlaneBilin` is equivalent to `signedBilinForm (pseudoEuclideanSign 2 1)`. -/
theorem equivalent_lorentzPlaneBilin_signedBilinForm :
    lorentzPlaneBilin.Equivalent (signedBilinForm (pseudoEuclideanSign 2 1)) :=
  ⟨lorentzPlaneIsometryEquivSignedBilin⟩

end LorentzPlaneMetric

/-! ### 2. Lightlike Cone, Causal Regions & Shifted Cones -/

section CausalRegions

/-- The lightlike cone $\mathcal{C} = \{p \in \mathbb{L}^2 : \langle p, p\rangle = 0\}$. -/
def lightlikeCone : Set (ℝ × ℝ) := {p | lorentzPlaneQuad p = 0}

theorem lightlikeCone_def : lightlikeCone = {p | lorentzPlaneQuad p = 0} := by rfl

@[simp, grind =] theorem mem_lightlikeCone_iff {p : ℝ × ℝ} :
    p ∈ lightlikeCone ↔ lorentzPlaneQuad p = 0 := Iff.rfl

theorem mem_lightlikeCone_iff_abs_eq {p : ℝ × ℝ} : p ∈ lightlikeCone ↔ |p.1| = |p.2| := by
  rw [mem_lightlikeCone_iff, lorentzPlaneQuad_apply, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]

theorem zero_mem_lightlikeCone : (0 : ℝ × ℝ) ∈ lightlikeCone := by simp

theorem isClosed_lightlikeCone : IsClosed lightlikeCone :=
  isClosed_eq continuous_lorentzPlaneQuad continuous_const

/-- Negative Lorentzian cone $\mathcal{C}^- = \{p \in \mathbb{L}^2 : \langle p, p\rangle < 0\}$. -/
def negLorentzCone : Set (ℝ × ℝ) := {p | lorentzPlaneQuad p < 0}

theorem negLorentzCone_def : negLorentzCone = {p | lorentzPlaneQuad p < 0} := by rfl

@[simp, grind =] theorem mem_negLorentzCone_iff {p : ℝ × ℝ} :
    p ∈ negLorentzCone ↔ lorentzPlaneQuad p < 0 := Iff.rfl

theorem mem_negLorentzCone_iff_abs_lt {p : ℝ × ℝ} : p ∈ negLorentzCone ↔ |p.1| < |p.2| := by
  rw [mem_negLorentzCone_iff, lorentzPlaneQuad_apply, sub_neg, sq_lt_sq]

/-- Openness of $\mathcal{C}^-$. -/
theorem isOpen_negLorentzCone : IsOpen negLorentzCone :=
  isOpen_lt continuous_lorentzPlaneQuad continuous_const

theorem abs_lorentzPlaneQuad_of_mem_negLorentzCone {p : ℝ × ℝ} (hp : p ∈ negLorentzCone) :
    |lorentzPlaneQuad p| = -lorentzPlaneQuad p := abs_of_neg (mem_negLorentzCone_iff.mp hp)

theorem notMem_lightlikeCone_of_mem_negLorentzCone {p : ℝ × ℝ} (hp : p ∈ negLorentzCone) :
    p ∉ lightlikeCone := fun h0 ↦ (mem_negLorentzCone_iff.mp hp).ne (mem_lightlikeCone_iff.mp h0)

/-- Positive Lorentzian cone $\mathcal{C}^+ = \{p \in \mathbb{L}^2 : \langle p, p\rangle > 0\}$. -/
def posLorentzCone : Set (ℝ × ℝ) := {p | 0 < lorentzPlaneQuad p}

theorem posLorentzCone_def : posLorentzCone = {p | 0 < lorentzPlaneQuad p} := by rfl

@[simp, grind =] theorem mem_posLorentzCone_iff {p : ℝ × ℝ} :
    p ∈ posLorentzCone ↔ 0 < lorentzPlaneQuad p := Iff.rfl

theorem mem_posLorentzCone_iff_abs_lt {p : ℝ × ℝ} : p ∈ posLorentzCone ↔ |p.2| < |p.1| := by
  rw [mem_posLorentzCone_iff, lorentzPlaneQuad_apply, sub_pos, sq_lt_sq]

/-- Openness of $\mathcal{C}^+$. -/
theorem isOpen_posLorentzCone : IsOpen posLorentzCone :=
  isOpen_lt continuous_const continuous_lorentzPlaneQuad

theorem abs_lorentzPlaneQuad_of_mem_posLorentzCone {p : ℝ × ℝ} (hp : p ∈ posLorentzCone) :
    |lorentzPlaneQuad p| = lorentzPlaneQuad p := abs_of_pos (mem_posLorentzCone_iff.mp hp)

theorem notMem_lightlikeCone_of_mem_posLorentzCone {p : ℝ × ℝ} (hp : p ∈ posLorentzCone) :
    p ∉ lightlikeCone := fun h0 ↦ (mem_posLorentzCone_iff.mp hp).ne' (mem_lightlikeCone_iff.mp h0)

/-- Causal cone trichotomy on $\mathbb{L}^2$. -/
theorem mem_lightlikeCone_or_negLorentzCone_or_posLorentzCone (p : ℝ × ℝ) :
    p ∈ lightlikeCone ∨ p ∈ negLorentzCone ∨ p ∈ posLorentzCone := by
  rcases lt_trichotomy (lorentzPlaneQuad p) 0 with h | h | h
  · exact Or.inr (Or.inl (mem_negLorentzCone_iff.mpr h))
  · exact Or.inl (mem_lightlikeCone_iff.mpr h)
  · exact Or.inr (Or.inr (mem_posLorentzCone_iff.mpr h))

theorem compl_lightlikeCone_eq : lightlikeConeᶜ = negLorentzCone ∪ posLorentzCone := by
  ext p; simp only [Set.mem_compl_iff, Set.mem_union, mem_lightlikeCone_iff, mem_negLorentzCone_iff,
    mem_posLorentzCone_iff, ne_iff_lt_or_gt]

theorem disjoint_negLorentzCone_posLorentzCone : Disjoint negLorentzCone posLorentzCone :=
  Set.disjoint_left.mpr fun _ hneg hpos ↦
    lt_asymm (mem_negLorentzCone_iff.mp hneg) (mem_posLorentzCone_iff.mp hpos)

/-- Upper connected component $\{p \in \mathbb{L}^2 : |p_1| < p_2\}$ of $\mathcal{C}^-$. -/
def upperNegCone : Set (ℝ × ℝ) := {p | |p.1| < p.2}

theorem upperNegCone_def : upperNegCone = {p | |p.1| < p.2} := by rfl

@[simp, grind =] theorem mem_upperNegCone_iff {p : ℝ × ℝ} : p ∈ upperNegCone ↔ |p.1| < p.2 :=
  Iff.rfl

theorem isOpen_upperNegCone : IsOpen upperNegCone := by
  rw [upperNegCone_def]; exact isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd

/-- Lower connected component $\{p \in \mathbb{L}^2 : p_2 < -|p_1|\}$ of $\mathcal{C}^-$. -/
def lowerNegCone : Set (ℝ × ℝ) := {p | p.2 < -|p.1|}

theorem lowerNegCone_def : lowerNegCone = {p | p.2 < -|p.1|} := by rfl

@[simp, grind =] theorem mem_lowerNegCone_iff {p : ℝ × ℝ} : p ∈ lowerNegCone ↔ p.2 < -|p.1| :=
  Iff.rfl

theorem isOpen_lowerNegCone : IsOpen lowerNegCone := by
  rw [lowerNegCone_def]; exact isOpen_lt continuous_snd (continuous_abs.comp continuous_fst).neg

/-- Right connected component $\{p \in \mathbb{L}^2 : |p_2| < p_1\}$ of $\mathcal{C}^+$. -/
def rightPosCone : Set (ℝ × ℝ) := {p | |p.2| < p.1}

theorem rightPosCone_def : rightPosCone = {p | |p.2| < p.1} := by rfl

@[simp, grind =] theorem mem_rightPosCone_iff {p : ℝ × ℝ} : p ∈ rightPosCone ↔ |p.2| < p.1 :=
  Iff.rfl

theorem isOpen_rightPosCone : IsOpen rightPosCone := by
  rw [rightPosCone_def]; exact isOpen_lt (continuous_abs.comp continuous_snd) continuous_fst

/-- Left connected component $\{p \in \mathbb{L}^2 : p_1 < -|p_2|\}$ of $\mathcal{C}^+$. -/
def leftPosCone : Set (ℝ × ℝ) := {p | p.1 < -|p.2|}

theorem leftPosCone_def : leftPosCone = {p | p.1 < -|p.2|} := by rfl

@[simp, grind =] theorem mem_leftPosCone_iff {p : ℝ × ℝ} : p ∈ leftPosCone ↔ p.1 < -|p.2| :=
  Iff.rfl

theorem isOpen_leftPosCone : IsOpen leftPosCone := by
  rw [leftPosCone_def]; exact isOpen_lt continuous_fst (continuous_abs.comp continuous_snd).neg

/-- Decomposition of $\mathcal{C}^-$ into `upperNegCone` and `lowerNegCone`. -/
theorem negLorentzCone_eq_union : negLorentzCone = upperNegCone ∪ lowerNegCone := by
  ext p; rw [mem_negLorentzCone_iff_abs_lt, lt_abs, Set.mem_union, mem_upperNegCone_iff,
    mem_lowerNegCone_iff, lt_neg]

theorem disjoint_upperNegCone_lowerNegCone : Disjoint upperNegCone lowerNegCone :=
  Set.disjoint_left.mpr fun p hup hlow ↦ by
    rw [mem_upperNegCone_iff] at hup; rw [mem_lowerNegCone_iff] at hlow; linarith [abs_nonneg p.1]

/-- Decomposition of $\mathcal{C}^+$ into `rightPosCone` and `leftPosCone`. -/
theorem posLorentzCone_eq_union : posLorentzCone = rightPosCone ∪ leftPosCone := by
  ext p; rw [mem_posLorentzCone_iff_abs_lt, lt_abs, Set.mem_union, mem_rightPosCone_iff,
    mem_leftPosCone_iff, lt_neg]

theorem disjoint_rightPosCone_leftPosCone : Disjoint rightPosCone leftPosCone :=
  Set.disjoint_left.mpr fun p hright hleft ↦ by
    rw [mem_rightPosCone_iff] at hright; rw [mem_leftPosCone_iff] at hleft
    linarith [abs_nonneg p.2]

private theorem mapsTo_or_mapsTo_of_isPreconnected {X : Type*} [TopologicalSpace X] {I : Set X}
    {U V : Set (ℝ × ℝ)} {γ : X → ℝ × ℝ} (hI : IsPreconnected I) (hγ : ContinuousOn γ I)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V) (hsub : MapsTo γ I (U ∪ V)) :
    MapsTo γ I U ∨ MapsTo γ I V := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hnotU, hnotV⟩
  unfold MapsTo at hnotU hnotV; push Not at hnotU hnotV
  rcases hnotU with ⟨t₁, ht₁, h₁⟩; rcases hnotV with ⟨t₂, ht₂, h₂⟩
  obtain ⟨p, _, hpUV⟩ := (hI.image γ hγ) U V hU hV hsub.image_subset
    ⟨γ t₂, ⟨t₂, ht₂, rfl⟩, (hsub ht₂).resolve_right h₂⟩
    ⟨γ t₁, ⟨t₁, ht₁, rfl⟩, (hsub ht₁).resolve_left h₁⟩
  exact Set.disjoint_left.mp hdisj hpUV.1 hpUV.2

/-- Preconnected-image dichotomy for continuous maps into $\mathcal{C}^-$. -/
theorem mapsTo_upperNegCone_or_lowerNegCone_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {I : Set X} {γ : X → ℝ × ℝ} (hI : IsPreconnected I) (hγ : ContinuousOn γ I)
    (hcone : MapsTo γ I negLorentzCone) :
    MapsTo γ I upperNegCone ∨ MapsTo γ I lowerNegCone := by
  rw [negLorentzCone_eq_union] at hcone
  exact mapsTo_or_mapsTo_of_isPreconnected hI hγ isOpen_upperNegCone isOpen_lowerNegCone
    disjoint_upperNegCone_lowerNegCone hcone

/-- Preconnected-image dichotomy for continuous maps into $\mathcal{C}^+$. -/
theorem mapsTo_rightPosCone_or_leftPosCone_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {I : Set X} {γ : X → ℝ × ℝ} (hI : IsPreconnected I) (hγ : ContinuousOn γ I)
    (hcone : MapsTo γ I posLorentzCone) :
    MapsTo γ I rightPosCone ∨ MapsTo γ I leftPosCone := by
  rw [posLorentzCone_eq_union] at hcone
  exact mapsTo_or_mapsTo_of_isPreconnected hI hγ isOpen_rightPosCone isOpen_leftPosCone
    disjoint_rightPosCone_leftPosCone hcone

/-- Literal vertically shifted cone $\mathcal{C}_\delta = \{(x, y) : x^2 - (y - \delta)^2 < 0\}$. -/
def literalShiftedCone (δ : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 - (p.2 - δ) ^ 2 < 0}

theorem literalShiftedCone_def (δ : ℝ) :
    literalShiftedCone δ = {p | p.1 ^ 2 - (p.2 - δ) ^ 2 < 0} := by rfl

@[simp, grind =] theorem mem_literalShiftedCone_iff {δ : ℝ} {p : ℝ × ℝ} :
    p ∈ literalShiftedCone δ ↔ p.1 ^ 2 - (p.2 - δ) ^ 2 < 0 := Iff.rfl

/-- Upper component $\mathcal{C}_\delta^+ = \{p \in \mathcal{C}_\delta : \delta \le p_2\}$. -/
def upperShiftedCone (δ : ℝ) : Set (ℝ × ℝ) := {p ∈ literalShiftedCone δ | δ ≤ p.2}

theorem upperShiftedCone_def (δ : ℝ) :
    upperShiftedCone δ = {p ∈ literalShiftedCone δ | δ ≤ p.2} := by rfl

@[simp, grind =] theorem mem_upperShiftedCone_iff {δ : ℝ} {p : ℝ × ℝ} :
    p ∈ upperShiftedCone δ ↔ p ∈ literalShiftedCone δ ∧ δ ≤ p.2 := Iff.rfl

theorem upperShiftedCone_subset_literalShiftedCone (δ : ℝ) :
    upperShiftedCone δ ⊆ literalShiftedCone δ := fun _ hp ↦ (mem_upperShiftedCone_iff.mp hp).1

/-- Reflection-symmetric causal separation locus $\{p : \delta < |p_2| - |p_1|\}$. -/
def farFromLightlikeCone (δ : ℝ) : Set (ℝ × ℝ) := {p | δ < |p.2| - |p.1|}

theorem farFromLightlikeCone_def (δ : ℝ) : farFromLightlikeCone δ = {p | δ < |p.2| - |p.1|} := by
  rfl

@[simp, grind =] theorem mem_farFromLightlikeCone_iff {δ : ℝ} {p : ℝ × ℝ} :
    p ∈ farFromLightlikeCone δ ↔ δ < |p.2| - |p.1| := Iff.rfl

/-- Characterization $p \in \mathcal{C}_\delta^+ \iff \delta < p_2 - |p_1|$. -/
theorem mem_upperShiftedCone_iff_lt {δ : ℝ} {p : ℝ × ℝ} :
    p ∈ upperShiftedCone δ ↔ δ < p.2 - |p.1| := by
  rw [mem_upperShiftedCone_iff, mem_literalShiftedCone_iff, sub_neg, sq_lt_sq]
  refine ⟨fun ⟨hlt, hle⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlt; linarith
  · have hle : δ ≤ p.2 := by linarith [abs_nonneg p.1]
    exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith, hle⟩

theorem upperShiftedCone_subset_upperNegCone {δ : ℝ} (hδ : 0 < δ) :
    upperShiftedCone δ ⊆ upperNegCone := fun p hp ↦ by
  rw [mem_upperShiftedCone_iff_lt] at hp; rw [mem_upperNegCone_iff]; linarith

/-- For $\delta > 0$, `farFromLightlikeCone δ` is contained in $\mathcal{C}^-$. -/
theorem farFromLightlikeCone_subset_negLorentzCone {δ : ℝ} (hδ : 0 < δ) :
    farFromLightlikeCone δ ⊆ negLorentzCone := fun p hp ↦ by
  rw [mem_farFromLightlikeCone_iff] at hp; rw [mem_negLorentzCone_iff_abs_lt]; linarith

/-- Decomposition of `farFromLightlikeCone δ` into `upperShiftedCone δ` and $(x, -y)$. -/
theorem mem_farFromLightlikeCone_iff_upperShiftedCone {δ : ℝ} {p : ℝ × ℝ} :
    p ∈ farFromLightlikeCone δ ↔
      p ∈ upperShiftedCone δ ∨ (p.1, -p.2) ∈ upperShiftedCone δ := by
  rw [mem_farFromLightlikeCone_iff, mem_upperShiftedCone_iff_lt, mem_upperShiftedCone_iff_lt]
  simp only [lt_sub_iff_add_lt]; rw [lt_abs]

/-- Every point of `upperShiftedCone δ` lies in the canonical causal future $J^+((0, \delta))$
(`TauCeti.Manifold.CausalLe minkowskiTimeOrientation2 (0, δ) p`) on $\mathbb{L}^2$. -/
theorem causalLe_minkowskiTimeOrientation2_of_mem_upperShiftedCone {δ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ upperShiftedCone δ) :
    CausalLe minkowskiTimeOrientation2 (0, δ) p := by
  rw [mem_upperShiftedCone_iff] at hp
  rcases hp with ⟨hlit, _⟩
  rw [mem_literalShiftedCone_iff] at hlit
  have hp2 : δ < p.2 := by
    have hlt := sq_lt_sq.mp (sub_neg.mp hlit)
    by_contra hle; push Not at hle
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hlt
    linarith [abs_nonneg p.1]
  let v : ℝ × ℝ := (p.1, p.2 - δ)
  let γ : ℝ → ℝ × ℝ := fun t ↦ (0, δ) + t • v
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add (contDiff_id.smul contDiff_const))
  have htl : IsFutureTimelikeCurve minkowskiTimeOrientation2 γ := by
    rw [isFutureTimelikeCurve_def]
    refine ⟨hsmooth, fun t ↦ ?_⟩
    have hd : HasDerivAt γ v t :=
      ((hasDerivAt_const t ((0 : ℝ), δ)).add ((hasDerivAt_id t).smul_const v)).congr_deriv
        (by simp)
    have hvel : (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t : ℝ × ℝ) = v := by
      rw [curveVelocity_eq_deriv, hd.deriv]
    rw [isFutureTimelikeVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
      minkowskiTimeOrientation2_apply, hvel]
    dsimp [v]
    exact ⟨by nlinarith [hlit], by linarith⟩
  rw [causalLe_iff]
  exact Or.inr ⟨γ, 0, 1, htl.isFutureCausalCurveOn zero_lt_one,
    by simp [γ], by ext <;> simp [γ, v]⟩

end CausalRegions

/-! ### 3. Symmetries, Boosts & Classification of Linear Lorentzian Isometries -/

section SymmetriesAndIsometries

/-- The lightlike-cone reflection $\Phi(x, y) = (y, x)$ as an $\mathbb{R}$-linear equivalence. -/
def coneSymmetry : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.prodComm ℝ ℝ ℝ

theorem coneSymmetry_def : coneSymmetry = LinearEquiv.prodComm ℝ ℝ ℝ := by rfl

@[simp, grind =] theorem coneSymmetry_apply (p : ℝ × ℝ) : coneSymmetry p = (p.2, p.1) := by rfl

@[simp] theorem coneSymmetry_symm : coneSymmetry.symm = coneSymmetry := by rfl

theorem coneSymmetry_coneSymmetry (p : ℝ × ℝ) : coneSymmetry (coneSymmetry p) = p := by rfl

/-- `coneSymmetry` reverses the sign of `lorentzPlaneBilin`. -/
theorem lorentzPlaneBilin_coneSymmetry (p q : ℝ × ℝ) :
    lorentzPlaneBilin (coneSymmetry p) (coneSymmetry q) = -lorentzPlaneBilin p q := by simp

theorem lorentzPlaneBilin_coneSymmetry_self (v : ℝ × ℝ) :
    lorentzPlaneBilin (coneSymmetry v) v = 0 := by simp [mul_comm]

theorem lorentzPlaneBilin_self_coneSymmetry (v : ℝ × ℝ) :
    lorentzPlaneBilin v (coneSymmetry v) = 0 := by simp [mul_comm]

theorem lorentzPlaneQuad_coneSymmetry (p : ℝ × ℝ) :
    lorentzPlaneQuad (coneSymmetry p) = -lorentzPlaneQuad p := by simp

theorem abs_lorentzPlaneQuad_coneSymmetry (p : ℝ × ℝ) :
    |lorentzPlaneQuad (coneSymmetry p)| = |lorentzPlaneQuad p| := by
  rw [lorentzPlaneQuad_coneSymmetry, abs_neg]

theorem coneSymmetry_mem_negLorentzCone_iff {p : ℝ × ℝ} :
    coneSymmetry p ∈ negLorentzCone ↔ p ∈ posLorentzCone := by
  rw [mem_negLorentzCone_iff, lorentzPlaneQuad_coneSymmetry, neg_lt_zero, mem_posLorentzCone_iff]

theorem coneSymmetry_mem_posLorentzCone_iff {p : ℝ × ℝ} :
    coneSymmetry p ∈ posLorentzCone ↔ p ∈ negLorentzCone := by
  rw [mem_posLorentzCone_iff, lorentzPlaneQuad_coneSymmetry, neg_pos, mem_negLorentzCone_iff]

theorem coneSymmetry_mem_lightlikeCone_iff {p : ℝ × ℝ} :
    coneSymmetry p ∈ lightlikeCone ↔ p ∈ lightlikeCone := by
  rw [mem_lightlikeCone_iff, lorentzPlaneQuad_coneSymmetry, neg_eq_zero, mem_lightlikeCone_iff]

/-- Spatial reflection $(x, y) \mapsto (-x, y)$ on $\mathbb{L}^2$. -/
def reflectX : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp
  left_inv p := by simp
  right_inv p := by simp

theorem reflectX_def (p : ℝ × ℝ) : (reflectX : ℝ × ℝ → ℝ × ℝ) p = (-p.1, p.2) := by rfl

@[simp, grind =] theorem reflectX_apply (p : ℝ × ℝ) : reflectX p = (-p.1, p.2) := by rfl

@[simp] theorem reflectX_symm : reflectX.symm = reflectX := by rfl

theorem reflectX_reflectX (p : ℝ × ℝ) : reflectX (reflectX p) = p := by simp

/-- `reflectX` is a linear Lorentzian isometry of `lorentzPlaneBilin`. -/
theorem isIsometry_reflectX :
    TauCeti.BilinForm.IsIsometry lorentzPlaneBilin reflectX.toLinearMap :=
  TauCeti.BilinForm.isIsometry_iff.mpr fun p q ↦ by simp

theorem reflectX_mem_isometryGroup : reflectX ∈ lorentzPlaneBilin.isometryGroup :=
  LinearMap.BilinForm.mem_isometryGroup.mpr isIsometry_reflectX

/-- Temporal reflection $(x, y) \mapsto (x, -y)$ on $\mathbb{L}^2$. -/
def reflectY : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp
  left_inv p := by simp
  right_inv p := by simp

theorem reflectY_def (p : ℝ × ℝ) : (reflectY : ℝ × ℝ → ℝ × ℝ) p = (p.1, -p.2) := by rfl

@[simp, grind =] theorem reflectY_apply (p : ℝ × ℝ) : reflectY p = (p.1, -p.2) := by rfl

@[simp] theorem reflectY_symm : reflectY.symm = reflectY := by rfl

theorem reflectY_reflectY (p : ℝ × ℝ) : reflectY (reflectY p) = p := by simp

/-- `reflectY` is a linear Lorentzian isometry of `lorentzPlaneBilin`. -/
theorem isIsometry_reflectY :
    TauCeti.BilinForm.IsIsometry lorentzPlaneBilin reflectY.toLinearMap :=
  TauCeti.BilinForm.isIsometry_iff.mpr fun p q ↦ by simp

theorem reflectY_mem_isometryGroup : reflectY ∈ lorentzPlaneBilin.isometryGroup :=
  LinearMap.BilinForm.mem_isometryGroup.mpr isIsometry_reflectY

/-- Hyperbolic boost $R_t(x, y) = (x \cosh t + y \sinh t, x \sinh t + y \cosh t)$. -/
def lorentzBoost (t : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 * Real.cosh t + p.2 * Real.sinh t, p.1 * Real.sinh t + p.2 * Real.cosh t)
  invFun p := (p.1 * Real.cosh t - p.2 * Real.sinh t, -p.1 * Real.sinh t + p.2 * Real.cosh t)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> dsimp <;> ring
  left_inv p := by
    ext <;> dsimp <;> [linear_combination p.1 * Real.cosh_sq_sub_sinh_sq t;
      linear_combination p.2 * Real.cosh_sq_sub_sinh_sq t]
  right_inv p := by
    ext <;> dsimp <;> [linear_combination p.1 * Real.cosh_sq_sub_sinh_sq t;
      linear_combination p.2 * Real.cosh_sq_sub_sinh_sq t]

theorem lorentzBoost_def (t : ℝ) (p : ℝ × ℝ) :
    (lorentzBoost t : ℝ × ℝ → ℝ × ℝ) p =
      (p.1 * Real.cosh t + p.2 * Real.sinh t, p.1 * Real.sinh t + p.2 * Real.cosh t) := by rfl

@[simp, grind =] theorem lorentzBoost_apply (t : ℝ) (p : ℝ × ℝ) :
    lorentzBoost t p =
      (p.1 * Real.cosh t + p.2 * Real.sinh t, p.1 * Real.sinh t + p.2 * Real.cosh t) := by rfl

@[simp] theorem lorentzBoost_zero : lorentzBoost 0 = LinearEquiv.refl ℝ (ℝ × ℝ) := by
  ext p <;> simp

theorem lorentzBoost_add (s t : ℝ) :
    lorentzBoost (s + t) = (lorentzBoost s).trans (lorentzBoost t) := by
  ext p <;> simp [Real.cosh_add, Real.sinh_add] <;> ring

@[simp] theorem lorentzBoost_symm (t : ℝ) : (lorentzBoost t).symm = lorentzBoost (-t) := by
  ext p
  · have h : ((lorentzBoost t).symm p).1 = p.1 * Real.cosh t - p.2 * Real.sinh t := by rfl
    rw [h]; simp [sub_eq_add_neg]
  · have h : ((lorentzBoost t).symm p).2 = -p.1 * Real.sinh t + p.2 * Real.cosh t := by rfl
    rw [h]; simp

/-- `lorentzBoost t` is a linear Lorentzian isometry of `lorentzPlaneBilin`. -/
theorem isIsometry_lorentzBoost (t : ℝ) :
    TauCeti.BilinForm.IsIsometry lorentzPlaneBilin (lorentzBoost t).toLinearMap :=
  TauCeti.BilinForm.isIsometry_iff.mpr fun p q ↦ by
    simp only [LinearEquiv.coe_coe, lorentzBoost_apply, lorentzPlaneBilin_apply]
    linear_combination (p.1 * q.1 - p.2 * q.2) * Real.cosh_sq_sub_sinh_sq t

theorem lorentzBoost_mem_isometryGroup (t : ℝ) : lorentzBoost t ∈ lorentzPlaneBilin.isometryGroup :=
  LinearMap.BilinForm.mem_isometryGroup.mpr (isIsometry_lorentzBoost t)

theorem isIsometry_lorentzPlaneBilin_comp {L₁ L₂ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (h₁ : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L₁)
    (h₂ : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L₂) :
    TauCeti.BilinForm.IsIsometry lorentzPlaneBilin (L₁ ∘ₗ L₂) := h₁.comp h₂

/-- Every linear isometry of `lorentzPlaneBilin` is automatically bijective. -/
theorem bijective_of_isIsometry_lorentzPlaneBilin {L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (hL : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L) : Function.Bijective L :=
  hL.bijective separatingLeft_lorentzPlaneBilin

/-- Complete classification of linear Lorentzian isometries $O(1, 1)$ of $\mathbb{L}^2$. -/
theorem isIsometry_lorentzPlaneBilin_iff (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L ↔
      ∃ ε₁ ε₂ t : ℝ, ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧
        ∀ p : ℝ × ℝ, L p =
          (ε₁ * (lorentzBoost t (p.1, ε₂ * p.2)).1,
           ε₁ * (lorentzBoost t (p.1, ε₂ * p.2)).2) := by
  constructor
  · intro hL
    set u := L (1, 0); set v := L (0, 1)
    have hu : u.1 ^ 2 - u.2 ^ 2 = 1 := by simpa [u, sq] using hL.apply (1, 0) (1, 0)
    have hv : v.1 ^ 2 - v.2 ^ 2 = -1 := by simpa [v, sq] using hL.apply (0, 1) (0, 1)
    have huv : u.1 * v.1 - u.2 * v.2 = 0 := by simpa [u, v] using hL.apply (1, 0) (0, 1)
    let ε₁ : ℝ := if 0 ≤ u.1 then 1 else -1
    have hε₁_sq : ε₁ ^ 2 = 1 := by dsimp [ε₁]; split_ifs <;> norm_num
    have hsum_sq : (ε₁ * u.1 + ε₁ * u.2) * (ε₁ * u.1 - ε₁ * u.2) = 1 := by
      linear_combination (u.1 ^ 2 - u.2 ^ 2) * hε₁_sq + hu
    have hplus_pos : 0 < ε₁ * u.1 + ε₁ * u.2 := by
      have hε₁u1_pos : 0 < ε₁ * u.1 := by
        have hu1_sq : 1 ≤ u.1 ^ 2 := by nlinarith [sq_nonneg u.2]
        dsimp [ε₁]; split_ifs <;> nlinarith
      by_contra hle; push Not at hle
      have hminus_pos : 0 < ε₁ * u.1 - ε₁ * u.2 := by linarith
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hminus_pos.le]
    let r := ε₁ * u.1 + ε₁ * u.2; let t := Real.log r
    have hexp_t : Real.exp t = r := Real.exp_log hplus_pos
    have hexp_neg_t : Real.exp (-t) = ε₁ * u.1 - ε₁ * u.2 := by
      rw [Real.exp_neg, hexp_t]; exact inv_eq_of_mul_eq_one_right hsum_sq
    have hcosh : Real.cosh t = ε₁ * u.1 := by
      rw [Real.cosh_eq, hexp_t, hexp_neg_t]; dsimp [r]; ring
    have hsinh : Real.sinh t = ε₁ * u.2 := by
      rw [Real.sinh_eq, hexp_t, hexp_neg_t]; dsimp [r]; ring
    have hu1 : u.1 = ε₁ * Real.cosh t := by rw [hcosh, ← mul_assoc, ← sq, hε₁_sq, one_mul]
    have hu2 : u.2 = ε₁ * Real.sinh t := by rw [hsinh, ← mul_assoc, ← sq, hε₁_sq, one_mul]
    have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hrel_v : v.1 * Real.cosh t = v.2 * Real.sinh t := by
      have h' : ε₁ * (u.1 * v.1 - u.2 * v.2) = 0 := by rw [huv, mul_zero]
      rw [hu1, hu2] at h'
      linear_combination h' - (v.1 * Real.cosh t - v.2 * Real.sinh t) * hε₁_sq
    have hv1_eq : v.1 = v.2 * Real.sinh t / Real.cosh t := eq_div_of_mul_eq hcosh_ne hrel_v
    have hv2_sq : v.2 ^ 2 = Real.cosh t ^ 2 := by
      have hcs := Real.cosh_sq_sub_sinh_sq t
      have hv' : (v.2 * Real.sinh t / Real.cosh t) ^ 2 - v.2 ^ 2 = -1 := by rwa [← hv1_eq]
      field_simp [hcosh_ne] at hv'; nlinarith
    let ε₂ := ε₁ * (v.2 / Real.cosh t)
    have hε₂_sq : ε₂ ^ 2 = 1 := by
      dsimp [ε₂]; rw [mul_pow, hε₁_sq, one_mul, div_pow, hv2_sq, div_self (pow_ne_zero 2 hcosh_ne)]
    have hv2 : v.2 = ε₁ * ε₂ * Real.cosh t := by
      dsimp [ε₂]; rw [← mul_assoc, ← sq, hε₁_sq, one_mul, div_mul_cancel₀ _ hcosh_ne]
    have hv1 : v.1 = ε₁ * ε₂ * Real.sinh t := by rw [hv1_eq, hv2]; field_simp [hcosh_ne]
    refine ⟨ε₁, ε₂, t, hε₁_sq, hε₂_sq, fun p ↦ ?_⟩
    have hp_decomp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [hp_decomp]
    rw [map_add, map_smul, map_smul]; change p.1 • u + p.2 • v = _
    ext <;> simp [hu1, hu2, hv1, hv2] <;> ring
  · rintro ⟨ε₁, ε₂, t, hε₁, hε₂, hL⟩
    rw [TauCeti.BilinForm.isIsometry_iff]; intro p q
    rw [hL p, hL q, lorentzPlaneBilin_apply, lorentzPlaneBilin_apply, lorentzBoost_apply,
      lorentzBoost_apply]
    linear_combination
      ε₁ ^ 2 * (p.1 * q.1 - ε₂ ^ 2 * p.2 * q.2) * Real.cosh_sq_sub_sinh_sq t +
        (p.1 * q.1 - ε₂ ^ 2 * p.2 * q.2) * hε₁ - p.2 * q.2 * hε₂

end SymmetriesAndIsometries

end Papers.arxiv_2508_17314
end
