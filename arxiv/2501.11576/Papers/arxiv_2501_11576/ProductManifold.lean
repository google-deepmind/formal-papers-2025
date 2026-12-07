module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Renfeng Peng, Bin Gao, Xin
   Wang, "Riemannian Optimization for Holevo Capacity", arXiv:2501.11576 (v1),
   https://arxiv.org/abs/2501.11576. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import PaperLib.InformationTheory.QuantumChannel.Channel

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Product Manifold Geometry for Holevo Capacity Optimization

Riemannian geometry of the product search space
$\mathcal{M}_{d_A^2 + 1} = \Delta_+^{d_A^2 - 1} \times (\mathrm{S}^{d_A - 1})^{d_A^2}$
used to formulate Holevo capacity evaluation as smooth Riemannian optimization over pure-state
ensembles:

1. **Relative interior of the probability simplex (`OpenSimplex`)**: positive probability
   distributions summing to `1`, conversion `OpenSimplex.toStdSimplex` into Mathlib's
   `Convexity.StdSimplex ℝ (Fin N)`, uniform distribution `OpenSimplex.uniform`, tangent space
   `SimplexTangent`, Euclidean inner product `simplexInner`, orthogonal tangent projection
   `simplexProj`, and positive-preserving quadratic-plus-normalization retraction `simplexRetract`
   with first-order tangency (`hasDerivAt_simplexRetract_apply`).
2. **Complex unit sphere (`PureStateSphere`)**: unit vectors in `EuclideanSpace ℂ n`, rank-one
   density-matrix embedding `PureStateSphere.toDensityMatrix` into `CStarMatrix n n ℂ`, real
   tangent space `SphereTangent`, real Riemannian metric `sphereInner`, real orthogonal projection
   `sphereProjReal`, agreement with complex projection `(I - |ψ⟩⟨ψ|) v` when
   `RCLike.im ⟪ψ.1, v⟫_ℂ = 0` (`sphereProjReal_eq_complexProj_of_im_zero`), and normalization
   retraction `sphereRetract` with first-order tangency (`hasDerivAt_sphereRetract`).
3. **Product manifold (`HolevoManifold`, `HolevoSearchSpace`)**: Cartesian product
   `OpenSimplex N × (Fin N → PureStateSphere n)`, tangent bundle `HolevoTangent`, product
   Riemannian metric `holevoInner`, Riemannian gradient `holevoRGrad` via componentwise orthogonal
   projections (`holevoInner_holevoRGrad`), and product retraction `holevoRetract` with descent
   property along the negative Riemannian gradient (`holevoInner_rgrad_neg_rgrad_nonpos`).

## Main declarations

- `OpenSimplex`, `OpenSimplex.toStdSimplex`, `OpenSimplex.uniform`, `SimplexTangent`,
  `simplexInner`, `simplexProj`, `simplexInner_simplexProj`, `simplexRetract`,
  `simplexRetract_zero`, `hasDerivAt_simplexRetract_apply`.
- `PureStateSphere`, `PureStateSphere.toDensityMatrix`,
  `PureStateSphere.isDensityMatrix_toDensityMatrix`, `SphereTangent`, `sphereInner`,
  `sphereProjReal`, `sphereInner_sphereProjReal`, `sphereProjReal_eq_complexProj_of_im_zero`,
  `sphereRetract`, `sphereRetract_zero`, `hasDerivAt_sphereRetract`.
- `HolevoManifold`, `HolevoSearchSpace`, `HolevoTangent`, `holevoInner`, `holevoNormSq`,
  `holevoRGrad`, `holevoInner_holevoRGrad`, `holevoRetract`, `holevoRetract_zero`,
  `holevoInner_rgrad_neg_rgrad`, `holevoInner_rgrad_neg_rgrad_nonpos`.

## Source correspondence

- `arxiv_v1.tex` (`arXiv:2501.11576v1`), Section III:
  - Product manifold $\mathcal{M}_{d_A^2 + 1}$ (`figure/product_manifold.pdf`, line 103).
  - Tangent space $\mathrm{T}_m \mathcal{M}_{d_A^2 + 1}$ and Riemannian metric
    $\langle \cdot, \cdot \rangle_m$ (`fig:optim_manifold`, lines 118–124).
  - Riemannian gradient via orthogonal projections (`Eq:Riemannian_gradient`, lines 127–133).
  - Product retraction $\mathrm{R}_m(\dot{m})$ (`Eq:retraction`, lines 136–139).

## Formalization notes

- In `arXiv:2501.11576v1` (Section III, lines 124 and 133), the tangent space to the complex unit
  sphere $\mathrm{S}^{d_A-1} \subset \mathbb{C}^{d_A}$ and its orthogonal projection are written
  using the complex inner product $\langle\psi|\dot{\psi}\rangle = 0$ and
  $(\mathbb{I} - |\psi\rangle\langle\psi|)|v\rangle$. Viewing $\mathrm{S}^{d_A-1}$ as a real
  Riemannian submanifold of $\mathbb{C}^{d_A}$ uses the real inner product
  $\mathrm{Re}\,\langle\psi, \dot{\psi}\rangle = 0$ and
  $\mathrm{Proj}_\psi^{\mathbb{R}}(v) = v - (\mathrm{Re}\,\langle\psi, v\rangle)\psi$, which
  agrees with $(\mathbb{I} - |\psi\rangle\langle\psi|)v$ whenever
  $\mathrm{Im}\,\langle\psi, v\rangle = 0$ (`sphereProjReal_eq_complexProj_of_im_zero`).
-/

public section

namespace Papers.arxiv_2501_11576

noncomputable section

open scoped InnerProductSpace

/-! ### 1. Relative interior of the probability simplex and tangent space -/

/-- The relative interior $\Delta_+^{N-1}$ of the probability simplex in $\mathbb{R}^N$,
consisting of strictly positive vectors whose coordinates sum to `1`. -/
@[expose] def OpenSimplex (N : ℕ) : Type :=
  { p : Fin N → ℝ // (∀ i, 0 < p i) ∧ ∑ i, p i = 1 }

namespace OpenSimplex

/-- Extensionality for points in `OpenSimplex N`. -/
@[ext] theorem ext {N : ℕ} {p q : OpenSimplex N} (h : ∀ i, p.1 i = q.1 i) : p = q := by
  exact Subtype.ext (funext h)

/-- Every coordinate of `p : OpenSimplex N` is strictly positive. -/
theorem pos {N : ℕ} (p : OpenSimplex N) (i : Fin N) : 0 < p.1 i := by exact p.2.1 i

/-- Every coordinate of `p : OpenSimplex N` is nonnegative. -/
theorem nonneg {N : ℕ} (p : OpenSimplex N) (i : Fin N) : 0 ≤ p.1 i := by exact le_of_lt (p.pos i)

/-- The coordinates of `p : OpenSimplex N` sum to `1`. -/
@[simp] theorem sum_eq_one {N : ℕ} (p : OpenSimplex N) : ∑ i, p.1 i = 1 := by exact p.2.2

/-- Every coordinate of `p : OpenSimplex N` is at most `1`. -/
theorem le_one {N : ℕ} (p : OpenSimplex N) (i : Fin N) : p.1 i ≤ 1 := by
  calc p.1 i ≤ ∑ j, p.1 j := Finset.single_le_sum (fun j _ ↦ p.nonneg j) (Finset.mem_univ i)
    _ = 1 := p.sum_eq_one

/-- Any point `p : OpenSimplex N` witnesses `0 < N`. -/
theorem pos_dim {N : ℕ} (p : OpenSimplex N) : 0 < N := by
  by_contra h
  have h0 : N = 0 := Nat.eq_zero_of_not_pos h
  subst h0
  have hsum := p.sum_eq_one
  simp at hsum

/-- Any point `p : OpenSimplex N` provides `NeZero N`. -/
theorem neZero {N : ℕ} (p : OpenSimplex N) : NeZero N := ⟨Nat.ne_of_gt p.pos_dim⟩

/-- Canonical embedding of `OpenSimplex N` into Mathlib's `Convexity.StdSimplex ℝ (Fin N)`. -/
def toStdSimplex {N : ℕ} (p : OpenSimplex N) : Convexity.StdSimplex ℝ (Fin N) where
  weights := Finsupp.equivFunOnFinite.symm p.1
  nonneg i := by simpa using p.nonneg i
  total := by simp [Finsupp.sum_fintype]

/-- Evaluation of `p.toStdSimplex.weights` at coordinate `i`. -/
@[simp] theorem toStdSimplex_weights_apply {N : ℕ} (p : OpenSimplex N) (i : Fin N) :
    p.toStdSimplex.weights i = p.1 i := by
  simp [toStdSimplex]

/-- The embedding `OpenSimplex.toStdSimplex` is injective. -/
theorem toStdSimplex_injective (N : ℕ) : Function.Injective (@toStdSimplex N) := by
  intro p q h
  ext i
  have hi := congrArg (fun s : Convexity.StdSimplex ℝ (Fin N) ↦ s.weights i) h
  simpa using hi

/-- The uniform distribution `(N : ℝ)⁻¹` on `Fin N` for `[NeZero N]`. -/
def uniform (N : ℕ) [NeZero N] : OpenSimplex N :=
  ⟨fun _ ↦ (N : ℝ)⁻¹,
   fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)),
   by
     have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
     simp [mul_inv_cancel₀ hN]⟩

/-- Coordinate value of the uniform distribution in `OpenSimplex N`. -/
@[simp] theorem uniform_apply (N : ℕ) [NeZero N] (i : Fin N) :
    (uniform N).1 i = (N : ℝ)⁻¹ := by rfl

instance instNonempty (N : ℕ) [NeZero N] : Nonempty (OpenSimplex N) := ⟨uniform N⟩

end OpenSimplex

/-- The tangent space $\mathrm{T}_p \Delta_+^{N-1}$ to the relative interior of the simplex,
consisting of vectors in $\mathbb{R}^N$ whose coordinates sum to `0`. -/
@[expose] def SimplexTangent (N : ℕ) : Type :=
  { dp : Fin N → ℝ // ∑ i, dp i = 0 }

namespace SimplexTangent

/-- Extensionality for tangent vectors in `SimplexTangent N`. -/
@[ext] theorem ext {N : ℕ} {dp dq : SimplexTangent N} (h : ∀ i, dp.1 i = dq.1 i) : dp = dq := by
  exact Subtype.ext (funext h)

/-- The coordinates of any `dp : SimplexTangent N` sum to `0`. -/
@[simp] theorem sum_eq_zero {N : ℕ} (dp : SimplexTangent N) : ∑ i, dp.1 i = 0 := by exact dp.2

instance instZero (N : ℕ) : Zero (SimplexTangent N) := ⟨⟨0, by simp⟩⟩

instance instAdd (N : ℕ) : Add (SimplexTangent N) :=
  ⟨fun dp dq ↦ ⟨dp.1 + dq.1, by simp [Finset.sum_add_distrib]⟩⟩

instance instNeg (N : ℕ) : Neg (SimplexTangent N) :=
  ⟨fun dp ↦ ⟨-dp.1, by simp⟩⟩

instance instSub (N : ℕ) : Sub (SimplexTangent N) :=
  ⟨fun dp dq ↦ ⟨dp.1 - dq.1, by simp [Finset.sum_sub_distrib]⟩⟩

instance instSMul (N : ℕ) : SMul ℝ (SimplexTangent N) :=
  ⟨fun c dp ↦ ⟨c • dp.1, by simp [← Finset.mul_sum]⟩⟩

/-- Coordinate evaluation of `0 : SimplexTangent N`. -/
@[simp] theorem zero_apply {N : ℕ} (i : Fin N) : (0 : SimplexTangent N).1 i = 0 := by rfl

/-- Coordinate evaluation of `dp + dq` in `SimplexTangent N`. -/
@[simp] theorem add_apply {N : ℕ} (dp dq : SimplexTangent N) (i : Fin N) :
    (dp + dq).1 i = dp.1 i + dq.1 i := by rfl

/-- Coordinate evaluation of `-dp` in `SimplexTangent N`. -/
@[simp] theorem neg_apply {N : ℕ} (dp : SimplexTangent N) (i : Fin N) :
    (-dp).1 i = -dp.1 i := by rfl

/-- Coordinate evaluation of `dp - dq` in `SimplexTangent N`. -/
@[simp] theorem sub_apply {N : ℕ} (dp dq : SimplexTangent N) (i : Fin N) :
    (dp - dq).1 i = dp.1 i - dq.1 i := by rfl

/-- Coordinate evaluation of `c • dp` in `SimplexTangent N`. -/
@[simp] theorem smul_apply {N : ℕ} (c : ℝ) (dp : SimplexTangent N) (i : Fin N) :
    (c • dp).1 i = c * dp.1 i := by rfl

instance instAddCommGroup (N : ℕ) : AddCommGroup (SimplexTangent N) where
  add_assoc a b c := by exact Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := by exact Subtype.ext (zero_add a.1)
  add_zero a := by exact Subtype.ext (add_zero a.1)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by exact Subtype.ext (neg_add_cancel a.1)
  add_comm a b := by exact Subtype.ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := by exact Subtype.ext (sub_eq_add_neg a.1 b.1)

instance instModule (N : ℕ) : Module ℝ (SimplexTangent N) where
  one_smul a := by exact Subtype.ext (one_smul ℝ a.1)
  mul_smul c d a := by exact Subtype.ext (mul_smul c d a.1)
  smul_zero c := by exact Subtype.ext (smul_zero c)
  smul_add c a b := by exact Subtype.ext (smul_add c a.1 b.1)
  add_smul c d a := by exact Subtype.ext (add_smul c d a.1)
  zero_smul a := by exact Subtype.ext (zero_smul ℝ a.1)

end SimplexTangent

/-- Euclidean inner product on the simplex tangent space `SimplexTangent N`. -/
def simplexInner {N : ℕ} (dp dq : SimplexTangent N) : ℝ :=
  ∑ i, dp.1 i * dq.1 i

/-- Symmetry of `simplexInner`. -/
theorem simplexInner_comm {N : ℕ} (dp dq : SimplexTangent N) :
    simplexInner dp dq = simplexInner dq dp :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Left additivity of `simplexInner`. -/
theorem simplexInner_add_left {N : ℕ} (dp₁ dp₂ dq : SimplexTangent N) :
    simplexInner (dp₁ + dp₂) dq = simplexInner dp₁ dq + simplexInner dp₂ dq := by
  simp only [simplexInner, SimplexTangent.add_apply, add_mul, Finset.sum_add_distrib]

/-- Left homogeneity of `simplexInner`. -/
theorem simplexInner_smul_left {N : ℕ} (c : ℝ) (dp dq : SimplexTangent N) :
    simplexInner (c • dp) dq = c * simplexInner dp dq := by
  simp only [simplexInner, SimplexTangent.smul_apply, mul_assoc, Finset.mul_sum]

/-- Right negation of `simplexInner`. -/
theorem simplexInner_neg_right {N : ℕ} (dp dq : SimplexTangent N) :
    simplexInner dp (-dq) = -simplexInner dp dq := by
  simp only [simplexInner, SimplexTangent.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Nonnegativity of the squared norm `simplexInner dp dp`. -/
theorem simplexInner_self_nonneg {N : ℕ} (dp : SimplexTangent N) :
    0 ≤ simplexInner dp dp :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Definiteness of `simplexInner`: `simplexInner dp dp = 0` iff `dp = 0`. -/
theorem simplexInner_self_eq_zero_iff {N : ℕ} (dp : SimplexTangent N) :
    simplexInner dp dp = 0 ↔ dp = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [simplexInner]⟩
  ext i
  have hi : dp.1 i * dp.1 i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (dp.1 j)).mp h i
      (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

/-- Orthogonal projection of `x : Fin N → ℝ` onto `SimplexTangent N`, subtracting the mean
`(∑ j, x j) / N` from each coordinate. -/
def simplexProj {N : ℕ} (x : Fin N → ℝ) : SimplexTangent N :=
  ⟨fun i ↦ x i - (∑ j, x j) / (N : ℝ), by
    by_cases hN : N = 0
    · subst hN; simp
    · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN), sub_self]⟩

/-- Coordinate evaluation of `simplexProj x`. -/
@[simp] theorem simplexProj_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    (simplexProj x).1 i = x i - (∑ j, x j) / (N : ℝ) := by rfl

/-- The coordinates of `simplexProj x` sum to `0`. -/
theorem simplexProj_sum_eq_zero {N : ℕ} (x : Fin N → ℝ) :
    ∑ i, (simplexProj x).1 i = 0 := (simplexProj x).2

/-- `simplexProj` restricts to the identity on `SimplexTangent N`. -/
@[simp] theorem simplexProj_coe_tangent {N : ℕ} (dp : SimplexTangent N) :
    simplexProj dp.1 = dp := by
  ext i
  simp

/-- Orthogonal projection identity: pairing any tangent vector `dp : SimplexTangent N` with
`simplexProj x` equals the Euclidean pairing `∑ i, dp.1 i * x i`. -/
theorem simplexInner_simplexProj {N : ℕ} (dp : SimplexTangent N) (x : Fin N → ℝ) :
    simplexInner dp (simplexProj x) = ∑ i, dp.1 i * x i := by
  simp only [simplexInner, simplexProj_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    SimplexTangent.sum_eq_zero, zero_mul, sub_zero]

lemma simplexRetractNum_eq {N : ℕ} (p : OpenSimplex N) (dp : SimplexTangent N)
    (i : Fin N) :
    p.1 i + dp.1 i + (dp.1 i) ^ 2 / (2 * p.1 i) =
      ((p.1 i + dp.1 i) ^ 2 + (p.1 i) ^ 2) / (2 * p.1 i) := by
  have hp : p.1 i ≠ 0 := ne_of_gt (p.pos i)
  field_simp [hp]
  ring

lemma simplexRetractNum_pos {N : ℕ} (p : OpenSimplex N) (dp : SimplexTangent N)
    (i : Fin N) :
    0 < p.1 i + dp.1 i + (dp.1 i) ^ 2 / (2 * p.1 i) := by
  rw [simplexRetractNum_eq]
  exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (p.pos i)))
    (mul_pos two_pos (p.pos i))

lemma sum_simplexRetractNum_pos {N : ℕ} (p : OpenSimplex N) (dp : SimplexTangent N) :
    0 < ∑ j, (p.1 j + dp.1 j + (dp.1 j) ^ 2 / (2 * p.1 j)) := by
  have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp p.pos_dim
  exact Finset.sum_pos (fun j _ ↦ simplexRetractNum_pos p dp j)
    (Finset.univ_nonempty_iff.mpr hne)

/-- Retraction $\mathrm{R}_p(\dot{p}) = \hat{p} / \sum_j \hat{p}_j$ on the open simplex
$\Delta_+^{N-1}$, where $\hat{p}_i = p_i + \dot{p}_i + \dot{p}_i^2 / (2 p_i)$. -/
def simplexRetract {N : ℕ} (p : OpenSimplex N) (dp : SimplexTangent N) : OpenSimplex N :=
  ⟨fun i ↦ (p.1 i + dp.1 i + (dp.1 i) ^ 2 / (2 * p.1 i)) /
      ∑ j, (p.1 j + dp.1 j + (dp.1 j) ^ 2 / (2 * p.1 j)),
   fun i ↦ div_pos (simplexRetractNum_pos p dp i) (sum_simplexRetractNum_pos p dp),
   by
     rw [← Finset.sum_div]
     exact div_self (ne_of_gt (sum_simplexRetractNum_pos p dp))⟩

/-- Retracting the zero tangent vector returns the base point `p`. -/
@[simp] theorem simplexRetract_zero {N : ℕ} (p : OpenSimplex N) :
    simplexRetract p 0 = p := by
  ext i
  simp [simplexRetract, p.sum_eq_one]

/-- First-order tangency of `simplexRetract`: the curve `t ↦ (simplexRetract p (t • dp)).1 i`
has derivative `dp.1 i` at `t = 0`. -/
theorem hasDerivAt_simplexRetract_apply {N : ℕ} (p : OpenSimplex N) (dp : SimplexTangent N)
    (i : Fin N) :
    HasDerivAt (fun t : ℝ ↦ (simplexRetract p (t • dp)).1 i) (dp.1 i) 0 := by
  have hcoord : ∀ j, HasDerivAt
      (fun t : ℝ ↦ p.1 j + t * dp.1 j + (t * dp.1 j) ^ 2 / (2 * p.1 j)) (dp.1 j) 0 := by
    intro j
    have h1 : HasDerivAt (fun t : ℝ ↦ p.1 j + t * dp.1 j) (dp.1 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dp.1 j)).const_add (p.1 j)
    have hsq0 := ((hasDerivAt_id (0 : ℝ)).mul_const (dp.1 j)).pow 2
    have hsq : HasDerivAt (fun t : ℝ ↦ (t * dp.1 j) ^ 2) 0 0 := by
      convert hsq0 using 1
      · funext t; simp
      · simp
    have h2 : HasDerivAt (fun t : ℝ ↦ (t * dp.1 j) ^ 2 / (2 * p.1 j)) 0 0 := by
      simpa using hsq.div_const (2 * p.1 j)
    have hadd0 := h1.add h2
    convert hadd0 using 1
    ring
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j, (p.1 j + t * dp.1 j + (t * dp.1 j) ^ 2 / (2 * p.1 j))) 0 0 := by
    have hs := HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hcoord j
    have hfn :
        (∑ j ∈ Finset.univ, fun t : ℝ ↦ p.1 j + t * dp.1 j + (t * dp.1 j) ^ 2 / (2 * p.1 j)) =
          fun t : ℝ ↦ ∑ j, (p.1 j + t * dp.1 j + (t * dp.1 j) ^ 2 / (2 * p.1 j)) := by
      funext t
      simp
    rw [hfn, dp.sum_eq_zero] at hs
    exact hs
  have hdiv0 := (hcoord i).div hsum (by simp [p.sum_eq_one])
  have hdiv : HasDerivAt
      (fun t : ℝ ↦ (p.1 i + t * dp.1 i + (t * dp.1 i) ^ 2 / (2 * p.1 i)) /
        ∑ j, (p.1 j + t * dp.1 j + (t * dp.1 j) ^ 2 / (2 * p.1 j)))
      (dp.1 i) 0 := by
    convert hdiv0 using 1
    simp [p.sum_eq_one]
  simpa only [simplexRetract, SimplexTangent.smul_apply] using hdiv

/-! ### 2. Complex unit sphere, real tangent space, projection, and retraction -/

/-- The complex unit sphere $\mathrm{S}^{d-1} = \{\psi \in \mathbb{C}^n : \|\psi\| = 1\}$ of
normalized pure quantum states. -/
@[expose] def PureStateSphere (n : Type*) [Fintype n] : Type _ :=
  { ψ : EuclideanSpace ℂ n // ‖ψ‖ = 1 }

namespace PureStateSphere

/-- Extensionality for unit vectors in `PureStateSphere n`. -/
@[ext] theorem ext {n : Type*} [Fintype n] {ψ φ : PureStateSphere n} (h : ψ.1 = φ.1) : ψ = φ := by
  exact Subtype.ext h

/-- Any `ψ : PureStateSphere n` has unit norm `‖ψ.1‖ = 1`. -/
@[simp] theorem norm_eq_one {n : Type*} [Fintype n] (ψ : PureStateSphere n) : ‖ψ.1‖ = 1 := by
  exact ψ.2

/-- Any `ψ : PureStateSphere n` has squared norm `‖ψ.1‖ ^ 2 = 1`. -/
theorem norm_sq_eq_one {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    ‖ψ.1‖ ^ 2 = 1 := by
  simp

/-- Any `ψ : PureStateSphere n` satisfies `⟪ψ.1, ψ.1⟫_ℂ = 1`. -/
theorem inner_self_eq_one {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    ⟪ψ.1, ψ.1⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, ψ.norm_eq_one]
  simp

/-- Any `ψ : PureStateSphere n` witnesses `Nonempty n`. -/
theorem nonempty {n : Type*} [Fintype n] (ψ : PureStateSphere n) : Nonempty n := by
  by_contra h
  have hEmpty : IsEmpty n := not_nonempty_iff.mp h
  have hnorm : ‖ψ.1‖ = 0 := by
    rw [EuclideanSpace.norm_eq]
    simp
  linarith [ψ.norm_eq_one]

/-- The `i`-th computational basis pure state `|i⟩` in `PureStateSphere n`. -/
def basis (n : Type*) [Fintype n] [DecidableEq n] (i : n) : PureStateSphere n :=
  ⟨EuclideanSpace.single i 1, by simp⟩

/-- Definitional unfolding of `PureStateSphere.basis`. -/
theorem basis_def (n : Type*) [Fintype n] [DecidableEq n] (i : n) :
    basis n i = ⟨EuclideanSpace.single i 1, by simp⟩ := by rfl

/-- Underlying vector of `PureStateSphere.basis n i`. -/
@[simp] theorem basis_val (n : Type*) [Fintype n] [DecidableEq n] (i : n) :
    (basis n i).1 = EuclideanSpace.single i 1 := by rfl

instance instNonempty (n : Type*) [Fintype n] [Nonempty n] : Nonempty (PureStateSphere n) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty n›
  exact ⟨basis n i⟩

/-- Rank-one density matrix $|\psi\rangle\langle\psi| \in \mathrm{CStarMatrix}\,n\,n\,\mathbb{C}$
associated to `ψ : PureStateSphere n`. -/
def toDensityMatrix {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    CStarMatrix n n ℂ :=
  CStarMatrix.pureState (WithLp.ofLp ψ.1)

/-- Definitional unfolding of `PureStateSphere.toDensityMatrix`. -/
theorem toDensityMatrix_def {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    ψ.toDensityMatrix = CStarMatrix.pureState (WithLp.ofLp ψ.1) := by rfl

/-- Every pure state `ψ : PureStateSphere n` maps to a valid density matrix. -/
theorem isDensityMatrix_toDensityMatrix {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    CStarMatrix.IsDensityMatrix ψ.toDensityMatrix := by
  apply CStarMatrix.isDensityMatrix_pureState
  have hnormsq : (∑ i, ‖ψ.1 i‖ ^ 2) = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, ψ.norm_sq_eq_one]
  have hterm : ∀ i : n, (WithLp.ofLp ψ.1 i) * star (WithLp.ofLp ψ.1 i) =
      ((‖ψ.1 i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm]
  exact_mod_cast hnormsq

end PureStateSphere

private lemma re_inner_real_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (c : ℝ) : RCLike.re ⟪x, c • y⟫_ℂ = c * RCLike.re ⟪x, y⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  exact RCLike.smul_re c ⟪x, y⟫_ℂ

private lemma re_inner_real_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℝ) (x y : E) : RCLike.re ⟪c • x, y⟫_ℂ = c * RCLike.re ⟪x, y⟫_ℂ := by
  rw [← inner_conj_symm, RCLike.conj_re, re_inner_real_smul, ← inner_conj_symm, RCLike.conj_re]

/-- Real tangent space $\mathrm{T}_\psi \mathrm{S}^{d-1}$ to the complex unit sphere, consisting
of vectors $\dot{\psi} \in \mathbb{C}^n$ satisfying
$\mathrm{Re}\,\langle\psi, \dot{\psi}\rangle = 0$. -/
@[expose] def SphereTangent {n : Type*} [Fintype n] (ψ : PureStateSphere n) : Type _ :=
  { dψ : EuclideanSpace ℂ n // RCLike.re ⟪ψ.1, dψ⟫_ℂ = 0 }

namespace SphereTangent

/-- Extensionality for tangent vectors in `SphereTangent ψ`. -/
@[ext] theorem ext {n : Type*} [Fintype n] {ψ : PureStateSphere n} {dψ dφ : SphereTangent ψ}
    (h : dψ.1 = dφ.1) : dψ = dφ := by
  exact Subtype.ext h

/-- Any `dψ : SphereTangent ψ` satisfies `RCLike.re ⟪ψ.1, dψ.1⟫_ℂ = 0`. -/
theorem re_inner_eq_zero {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (dψ : SphereTangent ψ) : RCLike.re ⟪ψ.1, dψ.1⟫_ℂ = 0 := by exact dψ.2

instance instZero {n : Type*} [Fintype n] (ψ : PureStateSphere n) : Zero (SphereTangent ψ) :=
  ⟨⟨0, by simp⟩⟩

instance instAdd {n : Type*} [Fintype n] (ψ : PureStateSphere n) : Add (SphereTangent ψ) :=
  ⟨fun dψ dφ ↦ ⟨dψ.1 + dφ.1, by
    simp only [inner_add_right, map_add, dψ.re_inner_eq_zero, dφ.re_inner_eq_zero, add_zero]⟩⟩

instance instNeg {n : Type*} [Fintype n] (ψ : PureStateSphere n) : Neg (SphereTangent ψ) :=
  ⟨fun dψ ↦ ⟨-dψ.1, by rw [inner_neg_right, map_neg, dψ.re_inner_eq_zero, neg_zero]⟩⟩

instance instSub {n : Type*} [Fintype n] (ψ : PureStateSphere n) : Sub (SphereTangent ψ) :=
  ⟨fun dψ dφ ↦ ⟨dψ.1 - dφ.1, by
    simp only [inner_sub_right, map_sub, dψ.re_inner_eq_zero, dφ.re_inner_eq_zero, sub_zero]⟩⟩

instance instSMul {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    SMul ℝ (SphereTangent ψ) :=
  ⟨fun c dψ ↦ ⟨c • dψ.1, by rw [re_inner_real_smul, dψ.re_inner_eq_zero, mul_zero]⟩⟩

/-- Underlying vector of `0 : SphereTangent ψ`. -/
@[simp] theorem zero_apply {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    (0 : SphereTangent ψ).1 = 0 := by rfl

/-- Underlying vector of `dψ + dφ` in `SphereTangent ψ`. -/
@[simp] theorem add_apply {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (dψ dφ : SphereTangent ψ) : (dψ + dφ).1 = dψ.1 + dφ.1 := by rfl

/-- Underlying vector of `-dψ` in `SphereTangent ψ`. -/
@[simp] theorem neg_apply {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (dψ : SphereTangent ψ) : (-dψ).1 = -dψ.1 := by rfl

/-- Underlying vector of `dψ - dφ` in `SphereTangent ψ`. -/
@[simp] theorem sub_apply {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (dψ dφ : SphereTangent ψ) : (dψ - dφ).1 = dψ.1 - dφ.1 := by rfl

/-- Underlying vector of `c • dψ` in `SphereTangent ψ`. -/
@[simp] theorem smul_apply {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (c : ℝ) (dψ : SphereTangent ψ) : (c • dψ).1 = c • dψ.1 := by rfl

instance instAddCommGroup {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    AddCommGroup (SphereTangent ψ) where
  add_assoc a b c := by exact Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := by exact Subtype.ext (zero_add a.1)
  add_zero a := by exact Subtype.ext (add_zero a.1)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by exact Subtype.ext (neg_add_cancel a.1)
  add_comm a b := by exact Subtype.ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := by exact Subtype.ext (sub_eq_add_neg a.1 b.1)

instance instModule {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    Module ℝ (SphereTangent ψ) where
  one_smul a := by exact Subtype.ext (one_smul ℝ a.1)
  mul_smul c d a := by exact Subtype.ext (mul_smul c d a.1)
  smul_zero c := by exact Subtype.ext (smul_zero c)
  smul_add c a b := by exact Subtype.ext (smul_add c a.1 b.1)
  add_smul c d a := by exact Subtype.ext (add_smul c d a.1)
  zero_smul a := by exact Subtype.ext (zero_smul ℝ a.1)

end SphereTangent

/-- Real Riemannian inner product `RCLike.re ⟪dψ.1, dφ.1⟫_ℂ` on `SphereTangent ψ`. -/
def sphereInner {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (dψ dφ : SphereTangent ψ) : ℝ :=
  RCLike.re ⟪dψ.1, dφ.1⟫_ℂ

/-- Definitional unfolding of `sphereInner`. -/
theorem sphereInner_def {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (dψ dφ : SphereTangent ψ) :
    sphereInner dψ dφ = RCLike.re ⟪dψ.1, dφ.1⟫_ℂ := by rfl

/-- Symmetry of `sphereInner`. -/
theorem sphereInner_comm {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (dψ dφ : SphereTangent ψ) : sphereInner dψ dφ = sphereInner dφ dψ := by
  simp only [sphereInner]
  rw [← inner_conj_symm, RCLike.conj_re]

/-- Left additivity of `sphereInner`. -/
theorem sphereInner_add_left {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (dψ₁ dψ₂ dφ : SphereTangent ψ) :
    sphereInner (dψ₁ + dψ₂) dφ = sphereInner dψ₁ dφ + sphereInner dψ₂ dφ := by
  simp only [sphereInner, SphereTangent.add_apply, inner_add_left, map_add]

/-- Left real-homogeneity of `sphereInner`. -/
theorem sphereInner_smul_left {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (c : ℝ) (dψ dφ : SphereTangent ψ) :
    sphereInner (c • dψ) dφ = c * sphereInner dψ dφ :=
  re_inner_real_smul_left c dψ.1 dφ.1

/-- Right negation of `sphereInner`. -/
theorem sphereInner_neg_right {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (dψ dφ : SphereTangent ψ) : sphereInner dψ (-dφ) = -sphereInner dψ dφ := by
  simp only [sphereInner, SphereTangent.neg_apply, inner_neg_right, map_neg]

/-- `sphereInner dψ dψ` equals `‖dψ.1‖ ^ 2`. -/
theorem sphereInner_self_eq_norm_sq {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (dψ : SphereTangent ψ) : sphereInner dψ dψ = ‖dψ.1‖ ^ 2 := by
  simp only [sphereInner, inner_self_eq_norm_sq]

/-- Nonnegativity of `sphereInner dψ dψ`. -/
theorem sphereInner_self_nonneg {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (dψ : SphereTangent ψ) : 0 ≤ sphereInner dψ dψ := by
  rw [sphereInner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Definiteness of `sphereInner`: `sphereInner dψ dψ = 0` iff `dψ = 0`. -/
theorem sphereInner_self_eq_zero_iff {n : Type*} [Fintype n] {ψ : PureStateSphere n}
    (dψ : SphereTangent ψ) : sphereInner dψ dψ = 0 ↔ dψ = 0 := by
  rw [sphereInner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, SphereTangent.ext_iff,
    SphereTangent.zero_apply]

/-- Orthogonal projection of `v : EuclideanSpace ℂ n` onto the real sphere tangent space
`SphereTangent ψ`, given by `v - (RCLike.re ⟪ψ.1, v⟫_ℂ : ℂ) • ψ.1`. -/
def sphereProjReal {n : Type*} [Fintype n] (ψ : PureStateSphere n)
    (v : EuclideanSpace ℂ n) : SphereTangent ψ :=
  ⟨v - (RCLike.re ⟪ψ.1, v⟫_ℂ : ℂ) • ψ.1, by
    rw [inner_sub_right, inner_smul_right, map_sub, ψ.inner_self_eq_one, mul_one]
    exact sub_self _⟩

/-- Underlying vector of `sphereProjReal ψ v`. -/
@[simp] theorem sphereProjReal_apply {n : Type*} [Fintype n] (ψ : PureStateSphere n)
    (v : EuclideanSpace ℂ n) :
    (sphereProjReal ψ v).1 = v - (RCLike.re ⟪ψ.1, v⟫_ℂ : ℂ) • ψ.1 := by rfl

/-- `sphereProjReal ψ v` satisfies the tangency condition `RCLike.re ⟪ψ.1, _⟫_ℂ = 0`. -/
theorem sphereProjReal_re_inner_eq_zero {n : Type*} [Fintype n] (ψ : PureStateSphere n)
    (v : EuclideanSpace ℂ n) : RCLike.re ⟪ψ.1, (sphereProjReal ψ v).1⟫_ℂ = 0 := by
  exact (sphereProjReal ψ v).2

/-- `sphereProjReal ψ` restricts to the identity on `SphereTangent ψ`. -/
@[simp] theorem sphereProjReal_coe_tangent {n : Type*} [Fintype n] (ψ : PureStateSphere n)
    (dψ : SphereTangent ψ) : sphereProjReal ψ dψ.1 = dψ := by
  exact Subtype.ext (by
    rw [sphereProjReal_apply, dψ.re_inner_eq_zero, Complex.ofReal_zero, zero_smul, sub_zero])

/-- Orthogonal projection identity: for any `dψ : SphereTangent ψ` and `v : EuclideanSpace ℂ n`,
`sphereInner dψ (sphereProjReal ψ v) = RCLike.re ⟪dψ.1, v⟫_ℂ`. -/
theorem sphereInner_sphereProjReal {n : Type*} [Fintype n] (ψ : PureStateSphere n)
    (dψ : SphereTangent ψ) (v : EuclideanSpace ℂ n) :
    sphereInner dψ (sphereProjReal ψ v) = RCLike.re ⟪dψ.1, v⟫_ℂ := by
  have horth : RCLike.re ⟪dψ.1, ψ.1⟫_ℂ = 0 := by
    rw [← inner_conj_symm, RCLike.conj_re, dψ.re_inner_eq_zero]
  rw [sphereInner, sphereProjReal_apply, inner_sub_right, inner_smul_right, map_sub]
  change RCLike.re ⟪dψ.1, v⟫_ℂ - RCLike.re ((RCLike.re ⟪ψ.1, v⟫_ℂ : ℝ) • ⟪dψ.1, ψ.1⟫_ℂ) =
    RCLike.re ⟪dψ.1, v⟫_ℂ
  rw [RCLike.smul_re, horth, mul_zero, sub_zero]

/-- Whenever `RCLike.im ⟪ψ.1, v⟫_ℂ = 0` (for example, `v = A ψ.1` for Hermitian `A`),
`(sphereProjReal ψ v).1` coincides with the complex projection `v - ⟪ψ.1, v⟫_ℂ • ψ.1`. -/
theorem sphereProjReal_eq_complexProj_of_im_zero {n : Type*} [Fintype n]
    (ψ : PureStateSphere n) {v : EuclideanSpace ℂ n} (him : RCLike.im ⟪ψ.1, v⟫_ℂ = 0) :
    (sphereProjReal ψ v).1 = v - ⟪ψ.1, v⟫_ℂ • ψ.1 := by
  have hre : ((RCLike.re ⟪ψ.1, v⟫_ℂ : ℝ) : ℂ) = ⟪ψ.1, v⟫_ℂ :=
    Complex.ext rfl (by simpa using him.symm)
  rw [sphereProjReal_apply, hre]

/-- Pythagorean identity `‖ψ.1 + dψ.1‖ ^ 2 = 1 + ‖dψ.1‖ ^ 2` for `dψ : SphereTangent ψ`. -/
theorem norm_sq_add_tangent {n : Type*} [Fintype n] (ψ : PureStateSphere n)
    (dψ : SphereTangent ψ) : ‖ψ.1 + dψ.1‖ ^ 2 = 1 + ‖dψ.1‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ)]
  simp only [ψ.norm_sq_eq_one, dψ.re_inner_eq_zero, mul_zero, add_zero]

/-- `1 ≤ ‖ψ.1 + dψ.1‖` for any `ψ : PureStateSphere n` and `dψ : SphereTangent ψ`. -/
theorem one_le_norm_add_tangent {n : Type*} [Fintype n] (ψ : PureStateSphere n)
    (dψ : SphereTangent ψ) : 1 ≤ ‖ψ.1 + dψ.1‖ := by
  have hsq : 1 ≤ ‖ψ.1 + dψ.1‖ ^ 2 := by
    rw [norm_sq_add_tangent]
    linarith [sq_nonneg ‖dψ.1‖]
  nlinarith [norm_nonneg (ψ.1 + dψ.1)]

/-- `0 < ‖ψ.1 + dψ.1‖` for any `ψ : PureStateSphere n` and `dψ : SphereTangent ψ`. -/
theorem norm_add_tangent_pos {n : Type*} [Fintype n] (ψ : PureStateSphere n)
    (dψ : SphereTangent ψ) : 0 < ‖ψ.1 + dψ.1‖ :=
  lt_of_lt_of_le zero_lt_one (one_le_norm_add_tangent ψ dψ)

/-- Normalization retraction
$\mathrm{R}_\psi(\dot{\psi}) = \|\psi + \dot{\psi}\|^{-1}(\psi + \dot{\psi})$
mapping `SphereTangent ψ` onto `PureStateSphere n`. -/
def sphereRetract {n : Type*} [Fintype n] (ψ : PureStateSphere n)
    (dψ : SphereTangent ψ) : PureStateSphere n :=
  ⟨‖ψ.1 + dψ.1‖⁻¹ • (ψ.1 + dψ.1), by
    have hpos : 0 < ‖ψ.1 + dψ.1‖ := norm_add_tangent_pos ψ dψ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_mul_cancel₀ (ne_of_gt hpos)⟩

/-- Retracting the zero tangent vector returns `ψ`. -/
@[simp] theorem sphereRetract_zero {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    sphereRetract ψ 0 = ψ := by
  exact Subtype.ext (by simp [sphereRetract])

/-- First-order tangency of `sphereRetract`: the curve `t ↦ (sphereRetract ψ (t • dψ)).1`
has derivative `dψ.1` at `t = 0`. -/
theorem hasDerivAt_sphereRetract {n : Type*} [Fintype n] (ψ : PureStateSphere n)
    (dψ : SphereTangent ψ) :
    HasDerivAt (fun t : ℝ ↦ (sphereRetract ψ (t • dψ)).1) dψ.1 0 := by
  have hg : HasDerivAt (fun t : ℝ ↦ ψ.1 + t • dψ.1) dψ.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dψ.1).const_add ψ.1
  have hr : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ‖dψ.1‖ ^ 2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖dψ.1‖ ^ 2)).const_add (1 : ℝ)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2 * ‖dψ.1‖ ^ 2)) 0 0 := by
    simpa using hr.sqrt (by norm_num)
  have hinv0 := hsqrt.inv (by norm_num)
  have hinv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖dψ.1‖ ^ 2))⁻¹) 0 0 := by
    convert hinv0 using 1
    ring
  have hsmul0 := hinv.smul hg
  have hsmul : HasDerivAt
      (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖dψ.1‖ ^ 2))⁻¹ • (ψ.1 + t • dψ.1)) dψ.1 0 := by
    convert hsmul0 using 1
    simp
  have hfun : (fun t : ℝ ↦ (sphereRetract ψ (t • dψ)).1) =
      fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖dψ.1‖ ^ 2))⁻¹ • (ψ.1 + t • dψ.1) := by
    funext t
    have hsq : ‖ψ.1 + (t • dψ).1‖ ^ 2 = 1 + t ^ 2 * ‖dψ.1‖ ^ 2 := by
      rw [norm_sq_add_tangent]
      simp [norm_smul, Real.norm_eq_abs, mul_pow]
    have hnorm : ‖ψ.1 + (t • dψ).1‖ = Real.sqrt (1 + t ^ 2 * ‖dψ.1‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    simp only [sphereRetract, SphereTangent.smul_apply] at *
    rw [hnorm]
  rw [hfun]
  exact hsmul

/-! ### 3. Product manifold $\mathcal{M}_{d_A^2 + 1}$, metric, gradient, and retraction -/

/-- Product manifold $\Delta_+^{N-1} \times (\mathrm{S}^{d-1})^N$ of positive probability vectors
and `N`-tuples of pure quantum states. -/
@[expose] def HolevoManifold (n : Type*) [Fintype n] (N : ℕ) : Type _ :=
  OpenSimplex N × (Fin N → PureStateSphere n)

/-- Extensionality for points in `HolevoManifold n N`. -/
@[ext] theorem HolevoManifold.ext {n : Type*} [Fintype n] {N : ℕ} {m₁ m₂ : HolevoManifold n N}
    (hp : m₁.1 = m₂.1) (hψ : ∀ i, m₁.2 i = m₂.2 i) : m₁ = m₂ := by
  exact Prod.ext hp (funext hψ)

/-- The Holevo search space
$\mathcal{M}_{d_A^2 + 1} = \Delta_+^{d_A^2 - 1} \times (\mathrm{S}^{d_A - 1})^{d_A^2}$
of pure-state ensembles of cardinality $d_A^2$. -/
abbrev HolevoSearchSpace (n : Type*) [Fintype n] : Type _ :=
  HolevoManifold n (Fintype.card n ^ 2)

instance instNonemptyHolevoSearchSpace (n : Type*) [Fintype n] [Nonempty n] :
    Nonempty (HolevoSearchSpace n) := by
  have hne : NeZero (Fintype.card n ^ 2) :=
    ⟨Nat.ne_of_gt (sq_pos_of_pos Fintype.card_pos)⟩
  exact ⟨⟨@OpenSimplex.uniform (Fintype.card n ^ 2) hne, fun _ ↦ Classical.arbitrary _⟩⟩

/-- Tangent space
$\mathrm{T}_m \mathcal{M} = \mathrm{T}_p \Delta_+^{N-1} \times
\prod_{i=0}^{N-1} \mathrm{T}_{\psi_i} \mathrm{S}^{d-1}$
at a point `m : HolevoManifold n N`. -/
@[expose] def HolevoTangent {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N) : Type _ :=
  SimplexTangent N × (∀ i : Fin N, SphereTangent (m.2 i))

namespace HolevoTangent

/-- Extensionality for tangent vectors in `HolevoTangent m`. -/
@[ext] theorem ext {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    {ξ η : HolevoTangent m} (hp : ξ.1 = η.1) (hψ : ∀ i, ξ.2 i = η.2 i) : ξ = η := by
  exact Prod.ext hp (funext hψ)

instance instZero {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N) :
    Zero (HolevoTangent m) := ⟨⟨0, 0⟩⟩

instance instAdd {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N) :
    Add (HolevoTangent m) := ⟨fun ξ η ↦ ⟨ξ.1 + η.1, ξ.2 + η.2⟩⟩

instance instNeg {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N) :
    Neg (HolevoTangent m) := ⟨fun ξ ↦ ⟨-ξ.1, -ξ.2⟩⟩

instance instSub {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N) :
    Sub (HolevoTangent m) := ⟨fun ξ η ↦ ⟨ξ.1 - η.1, ξ.2 - η.2⟩⟩

instance instSMul {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N) :
    SMul ℝ (HolevoTangent m) := ⟨fun c ξ ↦ ⟨c • ξ.1, fun i ↦ c • ξ.2 i⟩⟩

/-- First component of `0 : HolevoTangent m`. -/
@[simp] theorem zero_fst {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N) :
    (0 : HolevoTangent m).1 = 0 := by rfl

/-- Second component of `0 : HolevoTangent m` at index `i`. -/
@[simp] theorem zero_snd {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N) (i : Fin N) :
    (0 : HolevoTangent m).2 i = 0 := by rfl

/-- First component of `ξ + η` in `HolevoTangent m`. -/
@[simp] theorem add_fst {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ η : HolevoTangent m) : (ξ + η).1 = ξ.1 + η.1 := by rfl

/-- Second component of `ξ + η` at index `i`. -/
@[simp] theorem add_snd {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ η : HolevoTangent m) (i : Fin N) : (ξ + η).2 i = ξ.2 i + η.2 i := by rfl

/-- First component of `-ξ` in `HolevoTangent m`. -/
@[simp] theorem neg_fst {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ : HolevoTangent m) : (-ξ).1 = -ξ.1 := by rfl

/-- Second component of `-ξ` at index `i`. -/
@[simp] theorem neg_snd {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ : HolevoTangent m) (i : Fin N) : (-ξ).2 i = -ξ.2 i := by rfl

/-- First component of `ξ - η` in `HolevoTangent m`. -/
@[simp] theorem sub_fst {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ η : HolevoTangent m) : (ξ - η).1 = ξ.1 - η.1 := by rfl

/-- Second component of `ξ - η` at index `i`. -/
@[simp] theorem sub_snd {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ η : HolevoTangent m) (i : Fin N) : (ξ - η).2 i = ξ.2 i - η.2 i := by rfl

/-- First component of `c • ξ` in `HolevoTangent m`. -/
@[simp] theorem smul_fst {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (c : ℝ) (ξ : HolevoTangent m) : (c • ξ).1 = c • ξ.1 := by rfl

/-- Second component of `c • ξ` at index `i`. -/
@[simp] theorem smul_snd {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (c : ℝ) (ξ : HolevoTangent m) (i : Fin N) : (c • ξ).2 i = c • ξ.2 i := by rfl

instance instAddCommGroup {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N) :
    AddCommGroup (HolevoTangent m) where
  add_assoc a b c := by exact Prod.ext (add_assoc a.1 b.1 c.1) (add_assoc a.2 b.2 c.2)
  zero_add a := by exact Prod.ext (zero_add a.1) (zero_add a.2)
  add_zero a := by exact Prod.ext (add_zero a.1) (add_zero a.2)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by exact Prod.ext (neg_add_cancel a.1) (neg_add_cancel a.2)
  add_comm a b := by exact Prod.ext (add_comm a.1 b.1) (add_comm a.2 b.2)
  sub_eq_add_neg a b := by exact Prod.ext (sub_eq_add_neg a.1 b.1) (sub_eq_add_neg a.2 b.2)

instance instModule {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N) :
    Module ℝ (HolevoTangent m) where
  one_smul a := by exact Prod.ext (one_smul ℝ a.1) (funext fun i ↦ one_smul ℝ (a.2 i))
  mul_smul c d a := by exact Prod.ext (mul_smul c d a.1) (funext fun i ↦ mul_smul c d (a.2 i))
  smul_zero c := by exact Prod.ext (smul_zero c) (funext fun _ ↦ smul_zero c)
  smul_add c a b := by
    exact Prod.ext (smul_add c a.1 b.1) (funext fun i ↦ smul_add c (a.2 i) (b.2 i))
  add_smul c d a := by exact Prod.ext (add_smul c d a.1) (funext fun i ↦ add_smul c d (a.2 i))
  zero_smul a := by exact Prod.ext (zero_smul ℝ a.1) (funext fun i ↦ zero_smul ℝ (a.2 i))

end HolevoTangent

/-- Product Riemannian metric $\langle \xi, \eta \rangle_m$ on `HolevoTangent m`. -/
def holevoInner {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ η : HolevoTangent m) : ℝ :=
  simplexInner ξ.1 η.1 + ∑ i, sphereInner (ξ.2 i) (η.2 i)

/-- Definitional unfolding of `holevoInner`. -/
theorem holevoInner_def {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ η : HolevoTangent m) :
    holevoInner ξ η = simplexInner ξ.1 η.1 + ∑ i, sphereInner (ξ.2 i) (η.2 i) := by rfl

/-- Squared Riemannian norm $\langle \xi, \xi \rangle_m$ of a tangent vector
`ξ : HolevoTangent m`. -/
def holevoNormSq {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ : HolevoTangent m) : ℝ :=
  holevoInner ξ ξ

/-- Definitional unfolding of `holevoNormSq`. -/
theorem holevoNormSq_def {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ : HolevoTangent m) : holevoNormSq ξ = holevoInner ξ ξ := by rfl

/-- Symmetry of `holevoInner`. -/
theorem holevoInner_comm {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ η : HolevoTangent m) : holevoInner ξ η = holevoInner η ξ := by
  simp only [holevoInner, simplexInner_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ sphereInner_comm _ _

/-- Left additivity of `holevoInner`. -/
theorem holevoInner_add_left {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ₁ ξ₂ η : HolevoTangent m) :
    holevoInner (ξ₁ + ξ₂) η = holevoInner ξ₁ η + holevoInner ξ₂ η := by
  simp only [holevoInner, HolevoTangent.add_fst, HolevoTangent.add_snd, simplexInner_add_left,
    sphereInner_add_left, Finset.sum_add_distrib]
  ring

/-- Left real-homogeneity of `holevoInner`. -/
theorem holevoInner_smul_left {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (c : ℝ) (ξ η : HolevoTangent m) :
    holevoInner (c • ξ) η = c * holevoInner ξ η := by
  simp only [holevoInner, HolevoTangent.smul_fst, HolevoTangent.smul_snd, simplexInner_smul_left,
    sphereInner_smul_left, ← Finset.mul_sum, mul_add]

/-- Right negation of `holevoInner`. -/
theorem holevoInner_neg_right {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ η : HolevoTangent m) : holevoInner ξ (-η) = -holevoInner ξ η := by
  simp only [holevoInner, HolevoTangent.neg_fst, HolevoTangent.neg_snd, simplexInner_neg_right,
    sphereInner_neg_right, Finset.sum_neg_distrib, neg_add]

/-- Nonnegativity of the squared Riemannian norm `holevoNormSq ξ`. -/
theorem holevoNormSq_nonneg {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ : HolevoTangent m) : 0 ≤ holevoNormSq ξ :=
  add_nonneg (simplexInner_self_nonneg ξ.1)
    (Finset.sum_nonneg fun i _ ↦ sphereInner_self_nonneg (ξ.2 i))

/-- Definiteness of `holevoNormSq`: `holevoNormSq ξ = 0` iff `ξ = 0`. -/
theorem holevoNormSq_eq_zero_iff {n : Type*} [Fintype n] {N : ℕ} {m : HolevoManifold n N}
    (ξ : HolevoTangent m) : holevoNormSq ξ = 0 ↔ ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    subst h
    simp [holevoNormSq, holevoInner, simplexInner, sphereInner]⟩
  have hsum : simplexInner ξ.1 ξ.1 + ∑ i, sphereInner (ξ.2 i) (ξ.2 i) = 0 := h
  have h1 := simplexInner_self_nonneg ξ.1
  have h2 : 0 ≤ ∑ i, sphereInner (ξ.2 i) (ξ.2 i) :=
    Finset.sum_nonneg fun i _ ↦ sphereInner_self_nonneg (ξ.2 i)
  have h10 : simplexInner ξ.1 ξ.1 = 0 := by linarith
  have h20 : ∑ i, sphereInner (ξ.2 i) (ξ.2 i) = 0 := by linarith
  refine HolevoTangent.ext ?_ fun i ↦ ?_
  · exact (simplexInner_self_eq_zero_iff ξ.1).mp h10
  · exact (sphereInner_self_eq_zero_iff (ξ.2 i)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sphereInner_self_nonneg (ξ.2 j)).mp h20 i
        (Finset.mem_univ i))

/-- Riemannian gradient $\mathrm{grad}\,f(m)$ on the product manifold from Euclidean partial
gradients `gp` and `gψ`, obtained via componentwise orthogonal tangent projections. -/
def holevoRGrad {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N)
    (gp : Fin N → ℝ) (gψ : Fin N → EuclideanSpace ℂ n) : HolevoTangent m :=
  ⟨simplexProj gp, fun i ↦ sphereProjReal (m.2 i) (gψ i)⟩

/-- Definitional unfolding of `holevoRGrad`. -/
theorem holevoRGrad_def {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N)
    (gp : Fin N → ℝ) (gψ : Fin N → EuclideanSpace ℂ n) :
    holevoRGrad m gp gψ = ⟨simplexProj gp, fun i ↦ sphereProjReal (m.2 i) (gψ i)⟩ := by rfl

/-- Metric duality characterizing the Riemannian gradient `holevoRGrad`: for every tangent vector
`ξ : HolevoTangent m`, `holevoInner ξ (holevoRGrad m gp gψ)` equals the Euclidean directional
derivative `∑ i, ξ.1.1 i * gp i + ∑ i, RCLike.re ⟪(ξ.2 i).1, gψ i⟫_ℂ`. -/
theorem holevoInner_holevoRGrad {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N)
    (gp : Fin N → ℝ) (gψ : Fin N → EuclideanSpace ℂ n) (ξ : HolevoTangent m) :
    holevoInner ξ (holevoRGrad m gp gψ) =
      ∑ i, ξ.1.1 i * gp i + ∑ i, RCLike.re ⟪(ξ.2 i).1, gψ i⟫_ℂ := by
  simp only [holevoInner, holevoRGrad, simplexInner_simplexProj]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ sphereInner_sphereProjReal (m.2 i) (ξ.2 i) (gψ i)

/-- Product retraction $\mathrm{R}_m(\xi)$ mapping `HolevoTangent m` into `HolevoManifold n N`. -/
def holevoRetract {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N)
    (ξ : HolevoTangent m) : HolevoManifold n N :=
  ⟨simplexRetract m.1 ξ.1, fun i ↦ sphereRetract (m.2 i) (ξ.2 i)⟩

/-- First component of `holevoRetract m ξ`. -/
@[simp] theorem holevoRetract_fst {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N)
    (ξ : HolevoTangent m) : (holevoRetract m ξ).1 = simplexRetract m.1 ξ.1 := by rfl

/-- Second component of `holevoRetract m ξ` at index `i`. -/
@[simp] theorem holevoRetract_snd {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N)
    (ξ : HolevoTangent m) (i : Fin N) :
    (holevoRetract m ξ).2 i = sphereRetract (m.2 i) (ξ.2 i) := by rfl

/-- Retracting the zero tangent vector returns `m`. -/
@[simp] theorem holevoRetract_zero {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N) :
    holevoRetract m 0 = m :=
  HolevoManifold.ext (simplexRetract_zero m.1) (fun i ↦ sphereRetract_zero (m.2 i))

/-- Pairing the Riemannian gradient with the negative Riemannian gradient descent direction
equals `-holevoNormSq (holevoRGrad m gp gψ)`. -/
theorem holevoInner_rgrad_neg_rgrad {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N)
    (gp : Fin N → ℝ) (gψ : Fin N → EuclideanSpace ℂ n) :
    holevoInner (holevoRGrad m gp gψ) (-(holevoRGrad m gp gψ)) =
      -holevoNormSq (holevoRGrad m gp gψ) :=
  holevoInner_neg_right _ _

/-- The negative Riemannian gradient direction is a descent direction:
`holevoInner (holevoRGrad m gp gψ) (-(holevoRGrad m gp gψ)) ≤ 0`. -/
theorem holevoInner_rgrad_neg_rgrad_nonpos {n : Type*} [Fintype n] {N : ℕ}
    (m : HolevoManifold n N) (gp : Fin N → ℝ) (gψ : Fin N → EuclideanSpace ℂ n) :
    holevoInner (holevoRGrad m gp gψ) (-(holevoRGrad m gp gψ)) ≤ 0 := by
  rw [holevoInner_rgrad_neg_rgrad]
  exact neg_nonpos.mpr (holevoNormSq_nonneg _)

/-- First-order tangency of `holevoRetract` along the simplex factor. -/
theorem hasDerivAt_holevoRetract_fst {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N)
    (ξ : HolevoTangent m) (i : Fin N) :
    HasDerivAt (fun t : ℝ ↦ (holevoRetract m (t • ξ)).1.1 i) (ξ.1.1 i) 0 :=
  hasDerivAt_simplexRetract_apply m.1 ξ.1 i

/-- First-order tangency of `holevoRetract` along each pure-state sphere factor. -/
theorem hasDerivAt_holevoRetract_snd {n : Type*} [Fintype n] {N : ℕ} (m : HolevoManifold n N)
    (ξ : HolevoTangent m) (i : Fin N) :
    HasDerivAt (fun t : ℝ ↦ (holevoRetract m (t • ξ)).2 i |>.1) (ξ.2 i).1 0 :=
  hasDerivAt_sphereRetract (m.2 i) (ξ.2 i)

end

end Papers.arxiv_2501_11576
