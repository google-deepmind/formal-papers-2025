module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.StringAndIntegrateZ
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import PaperLib.NumberTheory.MultipleZeta.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Primitive Scalar Feynman Integrals in Yukawa-$\phi^4$ Theory

Formalizes Section 11 of `arXiv:2504.05850v2` (`gft2.tex:1941--2183`) and Figures
`fig:yukawaphi4`, `fig:Y4completion`, `fig:Y4ids1`, `fig:Y4ids2`, `fig:Y4factor`, `fig:smallex`,
and `fig:largeex` (`G8_614`). The 4D Yukawa star-triangle uniqueness proof and `fig:Y4ids2`
graphical spin reductions live in `Papers.«arxiv-2504.05850».YukawaStarTriangle` and
`Papers.«arxiv-2504.05850».YukawaIdentities`:

* **Conformal inversion & Clifford Dirac-slash algebra** (`\label{spin0inv}`, `\label{spin12inv}`,
  `gft2.tex:1997--2015`, `2078--2087`): Euclidean inversion `euclidInversion x = ‖x‖⁻¹ ^ 2 • x`,
  `diracSlash D x : CliffordAlgebra (TauCeti.realCliffordForm D 0)`, unit-slash involution
  $\hat x\!\!\!/^2 = 1$, exact spin-0 and spin-1/2 inversion formulas, and the `Y4ids1`
  double-line and triangle antisymmetry equations `x\!\!\!/(-x\!\!\!/) = -x^2` and
  `x\!\!\!/(y\!\!\!/ - x\!\!\!/)(-y\!\!\!/) = -y\!\!\!/(x\!\!\!/ - y\!\!\!/)(-x\!\!\!/)`.
* **Completed Yukawa-$\phi^4$ graphs, $Y-\Delta$ weights, completion loop shifts, and
  internally weight-5 connectivity** (`gft2.tex:1954--2069`, `Y4completion`): vertex degree-4
  weight conservation, $Y-\Delta$ external-vertex weight preservation, $\phi^4$ (`-3`) vs Yukawa
  (`-2`) decompletion loop shifts, and `IsInternallyWeight5Connected`.
* **Factorization identity `fig:Y4factor` (`gft2.tex:2103--2118`)**: 3-vertex split decomposition
  $P_{\overline G} = P_{\overline{G_1}} P_{\overline{G_2}}$ (repairing the typographical misprint
  $P_{\overline{G_1}} P_{\overline{G_1}}$ at `gft2.tex:2115`), proved on canonical two-point
  decompletions across `(0, 1, ∞)`.
* **Small completed examples `fig:smallex` (`Y4examples.pdf`) & 8-loop `G8_614` (`\label{P8}`)**:
  explicit definitions of all 8 completed graphs $\le 5$ loops (`yukawaG1`--`yukawaG8`) and the
  18-vertex, 27-edge, 10-loop completed graph `yukawaG8_614` (contributing at 8 loops to the
  Yukawa $\beta$-function), proofs of validity, loop counts, weight-5 connectivity for
  `yukawaG1`--`yukawaG8`, direct evaluation `yukawaG2_decompleted_period_eq_one`, and the exact
  $\pi$/zeta/MZV period expression `g8_614PeriodRHS` (`\label{P8}`, `gft2.tex:2143--2150`).

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 11
(lines 1941--2183), and source figures `Yukawaphi4.pdf`, `Y4completion.pdf`, `Y4ids1.pdf`,
`Y4ids2.pdf`, `Y4factor.pdf`, `Y4examples.pdf`, and `G8_614.pdf`.

## Formalization notes

At `gft2.tex:2115` (`\label{fig:Y4factor}`), the text prints $P_{\overline G} =
P_{\overline{G_1}} P_{\overline{G_1}}$; the figure `Y4factor.pdf` confirms the sharp identity
$P_{\overline G} = P_{\overline{G_1}} P_{\overline{G_2}}$, formalized in
`twoPointDecompletion_factor_split`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

/-! ### 1. Conformal inversion and Clifford Dirac-slash identities
(`\label{spin0inv}`, `\label{spin12inv}`, `\label{fig:Y4ids1}`) -/

/-- Euclidean conformal inversion $x \mapsto \tilde x = x / \|x\|^2$ (`gft2.tex:2000`), mapping
`0 ↦ 0` by Lean's totalized inverse `0⁻¹ = 0`. -/
def euclidInversion {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (‖x‖ ^ 2)⁻¹ • x

theorem euclidInversion_def {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    euclidInversion x = (‖x‖ ^ 2)⁻¹ • x := by
  unfold euclidInversion; rfl

theorem norm_euclidInversion {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    ‖euclidInversion x‖ = ‖x‖⁻¹ := by
  rw [euclidInversion, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · field_simp [hx]

theorem euclidInversion_involutive {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    euclidInversion (euclidInversion x) = x := by
  by_cases hx : x = 0
  · subst hx; simp [euclidInversion]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [euclidInversion, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      smul_smul]
    have hsc : (((‖x‖ ^ 2)⁻¹ * ‖x‖) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ = 1 := by field_simp [hnx]
    rw [hsc, one_smul]

theorem norm_sub_euclidInversion {D : ℕ} {x y : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    ‖euclidInversion x - euclidInversion y‖ = ‖x - y‖ / (‖x‖ * ‖y‖) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsq : ‖euclidInversion x - euclidInversion y‖ ^ 2 = (‖x - y‖ / (‖x‖ * ‖y‖)) ^ 2 := by
    rw [norm_sub_sq_real, div_pow, norm_sub_sq_real, mul_pow, norm_euclidInversion,
      norm_euclidInversion, euclidInversion, euclidInversion, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    field_simp [hnx.ne', hny.ne']
    ring
  have hL : 0 ≤ ‖euclidInversion x - euclidInversion y‖ := norm_nonneg _
  have hR : 0 ≤ ‖x - y‖ / (‖x‖ * ‖y‖) := by positivity
  nlinarith [sq_nonneg (‖euclidInversion x - euclidInversion y‖ - ‖x - y‖ / (‖x‖ * ‖y‖))]

/-- Spin-0 conformal inversion law (`\label{spin0inv}`, `gft2.tex:2004--2006`):
$Q^\emptyset_\nu(\tilde x, \tilde y) = \|x\|^{2\lambda\nu} Q^\emptyset_\nu(x, y)
\|y\|^{2\lambda\nu}$ for $x, y \ne 0$. -/
theorem numPropagator_euclidInversion_spin0 (D : ℕ) (ν : ℝ)
    {x y : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) (hy : y ≠ 0) :
    numPropagator D ν Fin.elim0 (euclidInversion x) (euclidInversion y) =
      ‖x‖ ^ (2 * lambdaDim D * ν) * numPropagator D ν Fin.elim0 x y *
        ‖y‖ ^ (2 * lambdaDim D * ν) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hinv_ne : euclidInversion x ≠ euclidInversion y := fun h ↦
    hxy (by simpa [euclidInversion_involutive] using congrArg euclidInversion h)
  rw [numPropagator_of_ne D ν Fin.elim0 hinv_ne, numPropagator_of_ne D ν Fin.elim0 hxy]
  simp only [Fin.prod_univ_zero, one_mul, Nat.cast_zero, add_zero]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hnyx : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hxy.symm
  have hsub : ‖euclidInversion y - euclidInversion x‖ = ‖y - x‖ / (‖x‖ * ‖y‖) := by
    rw [norm_sub_rev, norm_sub_euclidInversion hx hy, norm_sub_rev]
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg hnyx.le, hsub,
    Real.div_rpow hnyx.le (mul_nonneg hnx.le hny.le), Real.mul_rpow hnx.le hny.le]
  have hxpos : ‖x‖ ^ (2 * lambdaDim D * ν) ≠ 0 := (Real.rpow_pos_of_pos hnx _).ne'
  have hypos : ‖y‖ ^ (2 * lambdaDim D * ν) ≠ 0 := (Real.rpow_pos_of_pos hny _).ne'
  have hxypos : ‖y - x‖ ^ (2 * lambdaDim D * ν) ≠ 0 := (Real.rpow_pos_of_pos hnyx _).ne'
  field_simp [hxpos, hypos, hxypos]

/-- Euclidean Dirac slash $x\!\!\!/ = \sum_\mu x_\mu \gamma^\mu$ inside the real Euclidean
Clifford algebra `CliffordAlgebra (TauCeti.realCliffordForm D 0)` (`gft2.tex:2008--2014`). -/
def diracSlash (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    CliffordAlgebra (TauCeti.realCliffordForm D 0) :=
  CliffordAlgebra.ι (TauCeti.realCliffordForm D 0) x.ofLp

theorem diracSlash_def (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    diracSlash D x = CliffordAlgebra.ι (TauCeti.realCliffordForm D 0) x.ofLp := by
  unfold diracSlash; rfl

theorem diracSlash_zero (D : ℕ) : diracSlash D 0 = 0 := by
  unfold diracSlash
  change CliffordAlgebra.ι _ (0 : Fin D → ℝ) = 0
  exact map_zero _

theorem diracSlash_add (D : ℕ) (x y : EuclideanSpace ℝ (Fin D)) :
    diracSlash D (x + y) = diracSlash D x + diracSlash D y := by
  unfold diracSlash
  change CliffordAlgebra.ι _ (x.ofLp + y.ofLp) = _
  rw [map_add]

theorem diracSlash_sub (D : ℕ) (x y : EuclideanSpace ℝ (Fin D)) :
    diracSlash D (x - y) = diracSlash D x - diracSlash D y := by
  unfold diracSlash
  change CliffordAlgebra.ι _ (x.ofLp - y.ofLp) = _
  rw [map_sub]

theorem diracSlash_smul (D : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    diracSlash D (c • x) = c • diracSlash D x := by
  unfold diracSlash
  change CliffordAlgebra.ι _ (c • x.ofLp) = _
  rw [LinearMap.map_smul]

theorem realCliffordForm_ofLp_eq_norm_sq (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    TauCeti.realCliffordForm D 0 x.ofLp = ‖x‖ ^ 2 := by
  rw [TauCeti.realCliffordForm_zero_eq_weightedSumSquares_one,
    QuadraticMap.weightedSumSquares_apply, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq]

/-- Fundamental Clifford relation $x\!\!\!/^2 = \|x\|^2 \cdot 1$ (`gft2.tex:2011, 2083`). -/
theorem diracSlash_sq (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    diracSlash D x * diracSlash D x = algebraMap ℝ _ (‖x‖ ^ 2) := by
  unfold diracSlash
  rw [CliffordAlgebra.ι_sq_scalar, realCliffordForm_ofLp_eq_norm_sq]

/-- Unit Dirac slash $\hat x\!\!\!/ = \|x\|^{-1} x\!\!\!/$ (`gft2.tex:2011`). -/
def unitDiracSlash (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    CliffordAlgebra (TauCeti.realCliffordForm D 0) :=
  (‖x‖⁻¹) • diracSlash D x

theorem unitDiracSlash_def (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    unitDiracSlash D x = (‖x‖⁻¹) • diracSlash D x := by
  unfold unitDiracSlash; rfl

/-- Unit Dirac slash squares to the identity: $\hat x\!\!\!/^2 = 1$ for $x \ne 0$
(`gft2.tex:2011`). -/
theorem unitDiracSlash_sq {D : ℕ} {x : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) :
    unitDiracSlash D x * unitDiracSlash D x = 1 := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  unfold unitDiracSlash
  rw [smul_mul_smul_comm, diracSlash_sq, Algebra.smul_def, ← map_mul]
  have h1 : ‖x‖⁻¹ * ‖x‖⁻¹ * ‖x‖ ^ 2 = 1 := by field_simp [hnx]
  rw [h1, map_one]

/-- Double-line identity (`\label{fig:Y4ids1}`, `gft2.tex:2083`):
$x\!\!\!/ (-x\!\!\!/) = -\|x\|^2$. -/
theorem diracSlash_mul_neg (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    diracSlash D x * (-diracSlash D x) = -algebraMap ℝ _ (‖x‖ ^ 2) := by
  rw [mul_neg, diracSlash_sq]

/-- Expanded triangle identity (`gft2.tex:2085`):
$x\!\!\!/ (y\!\!\!/ - x\!\!\!/) (-y\!\!\!/) = \|x\|^2 y\!\!\!/ - \|y\|^2 x\!\!\!/$. -/
theorem diracSlash_triangle_expand (D : ℕ) (x y : EuclideanSpace ℝ (Fin D)) :
    diracSlash D x * (diracSlash D y - diracSlash D x) * (-diracSlash D y) =
      algebraMap ℝ _ (‖x‖ ^ 2) * diracSlash D y -
        algebraMap ℝ _ (‖y‖ ^ 2) * diracSlash D x := by
  have hsub : diracSlash D x * (diracSlash D y - diracSlash D x) * (-diracSlash D y) =
      (diracSlash D x * diracSlash D x) * diracSlash D y -
        diracSlash D x * (diracSlash D y * diracSlash D y) := by
    noncomm_ring
  rw [hsub, diracSlash_sq, diracSlash_sq, Algebra.commutes (‖y‖ ^ 2) (diracSlash D x)]

/-- Graphical triangle spin antisymmetry (`\label{fig:Y4ids1}`, `gft2.tex:2083`):
$x\!\!\!/ (y\!\!\!/ - x\!\!\!/) (-y\!\!\!/) = - y\!\!\!/ (x\!\!\!/ - y\!\!\!/) (-x\!\!\!/)$. -/
theorem diracSlash_triangle_antisymm (D : ℕ) (x y : EuclideanSpace ℝ (Fin D)) :
    diracSlash D x * (diracSlash D y - diracSlash D x) * (-diracSlash D y) =
      -(diracSlash D y * (diracSlash D x - diracSlash D y) * (-diracSlash D x)) := by
  rw [diracSlash_triangle_expand, diracSlash_triangle_expand, neg_sub]

/-- Clifford-valued spin-1/2 propagator $\frac{x\!\!\!/ - y\!\!\!/}{\|x - y\|^{2\lambda\nu + 1}}$
(`gft2.tex:2009`), vanishing when $x = y$. -/
def spinHalfPropagator (D : ℕ) (ν : ℝ) (x y : EuclideanSpace ℝ (Fin D)) :
    CliffordAlgebra (TauCeti.realCliffordForm D 0) :=
  (‖x - y‖ ^ (-(2 * lambdaDim D * ν + 1))) • (diracSlash D x - diracSlash D y)

theorem spinHalfPropagator_def (D : ℕ) (ν : ℝ) (x y : EuclideanSpace ℝ (Fin D)) :
    spinHalfPropagator D ν x y =
      (‖x - y‖ ^ (-(2 * lambdaDim D * ν + 1))) • (diracSlash D x - diracSlash D y) := by
  unfold spinHalfPropagator; rfl

/-- Spin-1/2 conformal inversion law (`\label{spin12inv}`, `gft2.tex:2008--2010`):
$\frac{\tilde x\!\!\!/ - \tilde y\!\!\!/}{\|\tilde x - \tilde y\|^{2\lambda\nu + 1}} =
-\hat x\!\!\!/ \|x\|^{2\lambda\nu} \frac{x\!\!\!/ - y\!\!\!/}{\|x - y\|^{2\lambda\nu + 1}}
\|y\|^{2\lambda\nu} \hat y\!\!\!/$ for $x, y \ne 0$. -/
theorem spinHalfPropagator_euclidInversion (D : ℕ) (ν : ℝ)
    {x y : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) (hy : y ≠ 0) :
    spinHalfPropagator D ν (euclidInversion x) (euclidInversion y) =
      -(‖x‖ ^ (2 * lambdaDim D * ν) • (‖y‖ ^ (2 * lambdaDim D * ν) •
        (unitDiracSlash D x * spinHalfPropagator D ν x y * unitDiracSlash D y))) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [spinHalfPropagator]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hnxy : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have halg : unitDiracSlash D x * (diracSlash D x - diracSlash D y) * unitDiracSlash D y =
      -((‖x‖ * ‖y‖) • (diracSlash D (euclidInversion x) - diracSlash D (euclidInversion y))) := by
    have hmul : unitDiracSlash D x * (diracSlash D x - diracSlash D y) * unitDiracSlash D y =
        (‖x‖⁻¹ * ‖y‖⁻¹) •
          ((diracSlash D x * diracSlash D x) * diracSlash D y -
            diracSlash D x * (diracSlash D y * diracSlash D y)) := by
      unfold unitDiracSlash
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm ‖y‖⁻¹ ‖x‖⁻¹]
      congr 1; noncomm_ring
    rw [hmul, diracSlash_sq, diracSlash_sq, ← Algebra.commutes (‖y‖ ^ 2) (diracSlash D x),
      ← Algebra.smul_def, ← Algebra.smul_def, euclidInversion, euclidInversion,
      diracSlash_smul, diracSlash_smul, ← smul_neg, neg_sub, smul_sub, smul_smul, smul_smul]
    rw [smul_sub, smul_smul, smul_smul]
    congr 1
    · congr 1; field_simp [hnx.ne', hny.ne']
    · congr 1; field_simp [hnx.ne', hny.ne']
  unfold spinHalfPropagator
  rw [mul_smul_comm, smul_mul_assoc, halg, smul_neg, smul_neg, smul_neg, neg_neg,
    smul_smul, smul_smul, smul_smul, norm_sub_euclidInversion hx hy,
    Real.rpow_neg (div_nonneg hnxy.le (mul_nonneg hnx.le hny.le)),
    Real.div_rpow hnxy.le (mul_nonneg hnx.le hny.le), inv_div,
    Real.rpow_neg hnxy.le, Real.mul_rpow hnx.le hny.le, div_eq_mul_inv]
  congr 1
  have hxpow : ‖x‖ ^ (2 * lambdaDim D * ν + 1) = ‖x‖ ^ (2 * lambdaDim D * ν) * ‖x‖ := by
    rw [Real.rpow_add hnx, Real.rpow_one]
  have hypow : ‖y‖ ^ (2 * lambdaDim D * ν + 1) = ‖y‖ ^ (2 * lambdaDim D * ν) * ‖y‖ := by
    rw [Real.rpow_add hny, Real.rpow_one]
  rw [hxpow, hypow]
  ring

/-! ### 2. Completed Yukawa-$\phi^4$ graphs, $Y-\Delta$ weights, and connectivity -/

/-- Particle type of a propagator in generalized Yukawa-$\phi^4$ theory (`gft2.tex:1944, 1958`). -/
inductive YukawaParticle where
  /-- Spin-0 boson edge. -/ | boson
  /-- Spin-1/2 oriented fermion edge. -/ | fermion
  deriving DecidableEq, Repr

/-- Directed edge in a Yukawa-$\phi^4$ graph with doubled rational weight `weight2 : ℕ`
(so standard boson weight `1` has `weight2 = 2` and fermion weight `3/2` has `weight2 = 3`,
allowing exact decidable verification of vertex degrees and weight-5 connectivity). -/
structure YukawaEdge (V : Type*) where
  /-- Initial vertex. -/ src : V
  /-- Terminal vertex. -/ dst : V
  /-- Particle species (boson or directed fermion). -/ particle : YukawaParticle
  /-- Doubled edge weight ($2 \nu_e \in \mathbb{N}$: `2` for boson $1$, `3` for fermion $3/2$). -/
  weight2 : ℕ
  deriving DecidableEq

/-- Real weight $\nu_e = \mathrm{weight2} / 2$ of a Yukawa edge. -/
def YukawaEdge.weight {V : Type*} (e : YukawaEdge V) : ℝ := (e.weight2 : ℝ) / 2

/-- Completed graph in Yukawa-$\phi^4$ theory (`gft2.tex:2035--2068`). -/
structure CompletedYukawaGraph (V E : Type*) where
  /-- Edge map. -/ edge : E → YukawaEdge V

/-- Scalar degree, incoming fermion degree, and outgoing fermion degree at vertex `v`. -/
def scalarDeg {V E : Type*} [DecidableEq V] [Fintype E]
    (G : CompletedYukawaGraph V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e : E ↦
    (G.edge e).particle = .boson ∧ (G.edge e).src = v).card +
  (Finset.univ.filter fun e : E ↦
    (G.edge e).particle = .boson ∧ (G.edge e).dst = v).card

/-- Incoming fermion degree at vertex `v`. -/
def fermionInDeg {V E : Type*} [DecidableEq V] [Fintype E]
    (G : CompletedYukawaGraph V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e : E ↦
    (G.edge e).particle = .fermion ∧ (G.edge e).dst = v).card

/-- Outgoing fermion degree at vertex `v`. -/
def fermionOutDeg {V E : Type*} [DecidableEq V] [Fintype E]
    (G : CompletedYukawaGraph V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e : E ↦
    (G.edge e).particle = .fermion ∧ (G.edge e).src = v).card

/-- Total doubled incident edge weight at vertex `v`. -/
def incidentWeight2 {V E : Type*} [DecidableEq V] [Fintype E]
    (G : CompletedYukawaGraph V E) (v : V) : ℕ :=
  ∑ e : E, ((if (G.edge e).src = v then (G.edge e).weight2 else 0) +
    (if (G.edge e).dst = v then (G.edge e).weight2 else 0))

/-- Standard Yukawa-$\phi^4$ vertex condition (`gft2.tex:1944, 1961, 2035`): every edge has no
self-loops and standard weight (`2` for boson, `3` for fermion), and every vertex is either
a 4-valent $\phi^4$ boson vertex (`scalarDeg = 4, fermion = 0`) or a 3-valent Yukawa vertex
(`scalarDeg = 1, fermionInDeg = 1, fermionOutDeg = 1`). -/
def IsYukawaValid {V E : Type*} [DecidableEq V] [Fintype E]
    (G : CompletedYukawaGraph V E) : Prop :=
  (∀ e : E, (G.edge e).src ≠ (G.edge e).dst ∧
    (G.edge e).weight2 = match (G.edge e).particle with | .boson => 2 | .fermion => 3) ∧
  ∀ v : V,
    (scalarDeg G v = 4 ∧ fermionInDeg G v = 0 ∧ fermionOutDeg G v = 0) ∨
    (scalarDeg G v = 1 ∧ fermionInDeg G v = 1 ∧ fermionOutDeg G v = 1)

/-- Total vertex weighted degree equals `4` (doubled weight `8`) at every vertex of a valid
completed Yukawa-$\phi^4$ graph (`gft2.tex:1961`). -/
theorem yukawa_vertex_weight_four {V E : Type*} [DecidableEq V] [Fintype E]
    (G : CompletedYukawaGraph V E) (hG : IsYukawaValid G) (v : V) :
    incidentWeight2 G v = 8 := by
  have hsum : incidentWeight2 G v =
      2 * scalarDeg G v + 3 * (fermionInDeg G v + fermionOutDeg G v) := by
    unfold incidentWeight2 scalarDeg fermionInDeg fermionOutDeg
    simp only [Finset.card_filter]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    obtain ⟨hne, hw⟩ := hG.1 e
    cases hp : (G.edge e).particle <;> simp only [hp] at hw <;> rw [hw]
    · by_cases hs : (G.edge e).src = v <;> by_cases hd : (G.edge e).dst = v <;>
        simp [hs, hd]
    · by_cases hs : (G.edge e).src = v <;> by_cases hd : (G.edge e).dst = v <;>
        simp [hs, hd]
  rw [hsum]
  rcases hG.2 v with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

/-- Star-triangle ($Y-\Delta$) external-vertex weight conservation (`fig:yukawaphi4`,
`gft2.tex:1961--1964`): replacing a Yukawa vertex (two weight-$3/2$ fermions and one weight-$1$
boson) by a triangle of one weight-$1$ boson (`weight2 = 2`) and two weight-$1/2$ fermions
(`weight2 = 1`) preserves total vertex weight at the external endpoints. -/
theorem starTriangle_weight_conservation {V : Type*} (a b c : V) :
    ((⟨a, b, .boson, 2⟩ : YukawaEdge V).weight +
        (⟨b, c, .fermion, 1⟩ : YukawaEdge V).weight =
      (⟨a, b, .fermion, 3⟩ : YukawaEdge V).weight) ∧
    ((⟨a, c, .fermion, 1⟩ : YukawaEdge V).weight +
        (⟨b, c, .fermion, 1⟩ : YukawaEdge V).weight =
      (⟨a, b, .boson, 2⟩ : YukawaEdge V).weight) := by
  simp only [YukawaEdge.weight]
  constructor <;> norm_num

/-- Loop number $L = |E| - |V| + 1$ of a connected completed Yukawa-$\phi^4$ graph. -/
def completedLoopCount {V E : Type*} [Fintype V] [Fintype E]
    (_G : CompletedYukawaGraph V E) : ℤ :=
  (Fintype.card E : ℤ) - (Fintype.card V : ℤ) + 1

/-- Decompletion loop-order reduction (`gft2.tex:2039--2040`, `fig:Y4completion`):
decompleting a connected completed graph `G` at a 4-valent $\phi^4$ vertex decreases
`completedLoopCount G` by `3`, whereas decompleting at a 3-valent Yukawa vertex decreases
`completedLoopCount G` by `2`. -/
theorem decomplete_loop_shift {V E : Type*} [Fintype V] [Fintype E]
    (G : CompletedYukawaGraph V E) (hV : 1 ≤ Fintype.card V) (hE4 : 4 ≤ Fintype.card E) :
    (((Fintype.card E - 4 : ℕ) : ℤ) - ((Fintype.card V - 1 : ℕ) : ℤ) + 1 =
      completedLoopCount G - 3) ∧
    (((Fintype.card E - 3 : ℕ) : ℤ) - ((Fintype.card V - 1 : ℕ) : ℤ) + 1 =
      completedLoopCount G - 2) := by
  unfold completedLoopCount
  omega

/-- Doubled cut weight across a vertex subset `S : Finset V`. -/
def cutWeight2 {V E : Type*} [DecidableEq V] [Fintype E]
    (G : CompletedYukawaGraph V E) (S : Finset V) : ℕ :=
  ∑ e : E, if ((G.edge e).src ∈ S) ≠ ((G.edge e).dst ∈ S) then (G.edge e).weight2 else 0

/-- Internal weight-5 connectivity (`gft2.tex:2066--2068`): every non-trivial partition `(S, Sᶜ)`
with `2 ≤ S.card` and `2 ≤ (Finset.univ \ S).card` has total cut weight `≥ 5` (doubled cut weight
`≥ 10`). Equivalently, any edge cut of total weight `≤ 4` separates off at most one vertex. -/
def IsInternallyWeight5Connected {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : CompletedYukawaGraph V E) : Prop :=
  ∀ S : Finset V, 2 ≤ S.card → 2 ≤ (Finset.univ \ S).card → 10 ≤ cutWeight2 G S

instance instDecidableIsYukawaValid {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : CompletedYukawaGraph V E) : Decidable (IsYukawaValid G) :=
  decidable_of_iff
    ((∀ e : E, (G.edge e).src ≠ (G.edge e).dst ∧
      (G.edge e).weight2 = match (G.edge e).particle with | .boson => 2 | .fermion => 3) ∧
    ∀ v : V,
      (scalarDeg G v = 4 ∧ fermionInDeg G v = 0 ∧ fermionOutDeg G v = 0) ∨
      (scalarDeg G v = 1 ∧ fermionInDeg G v = 1 ∧ fermionOutDeg G v = 1))
    (by unfold IsYukawaValid; exact Iff.rfl)

instance instDecidableIsInternallyWeight5Connected {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (G : CompletedYukawaGraph V E) :
    Decidable (IsInternallyWeight5Connected G) :=
  decidable_of_iff
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ (Finset.univ \ S).card → 10 ≤ cutWeight2 G S)
    (by unfold IsInternallyWeight5Connected; exact Iff.rfl)

private lemma cutWeight2_sdiff_univ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : CompletedYukawaGraph V E) (S : Finset V) :
    cutWeight2 G (Finset.univ \ S) = cutWeight2 G S := by
  unfold cutWeight2
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases hs : (G.edge e).src ∈ S <;> by_cases hd : (G.edge e).dst ∈ S <;> simp [hs, hd]

private def forallSubsetBool {n : ℕ} : ℕ → (Fin n → Bool) → ((Fin n → Bool) → Bool) → Bool
  | 0, S, f => f S
  | k + 1, S, f =>
    if h : k < n then
      let idx : Fin n := ⟨k, h⟩
      forallSubsetBool k (fun i ↦ if i = idx then true else S i) f &&
        forallSubsetBool k (fun i ↦ if i = idx then false else S i) f
    else
      forallSubsetBool k S f

private lemma forallSubsetBool_sound {n : ℕ} (k : ℕ) (hk : k ≤ n) (S₀ : Fin n → Bool)
    (f : (Fin n → Bool) → Bool) (h : forallSubsetBool k S₀ f = true) :
    ∀ S : Fin n → Bool, (∀ i : Fin n, k ≤ i.1 → S i = S₀ i) → f S = true := by
  induction k generalizing S₀ with
  | zero =>
    intro S hS
    have hEq : S = S₀ := funext fun i ↦ hS i (Nat.zero_le _)
    rw [hEq]
    simpa [forallSubsetBool] using h
  | succ k ih =>
    have hkn : k < n := hk
    simp only [forallSubsetBool, hkn, ↓reduceDIte, Bool.and_eq_true] at h
    intro S hS
    by_cases hSk : S ⟨k, hkn⟩ = true
    · refine ih (Nat.le_of_lt hk) _ h.1 S fun i hi ↦ ?_
      rcases eq_or_lt_of_le hi with heq | hlt
      · have hi_eq : i = ⟨k, hkn⟩ := Fin.ext heq.symm
        simp [hi_eq, hSk]
      · have hne : i ≠ ⟨k, hkn⟩ := fun h' ↦ absurd hlt (by simp [h'])
        simp [hne, hS i hlt]
    · have hSkf : S ⟨k, hkn⟩ = false := Bool.eq_false_iff.mpr hSk
      refine ih (Nat.le_of_lt hk) _ h.2 S fun i hi ↦ ?_
      rcases eq_or_lt_of_le hi with heq | hlt
      · have hi_eq : i = ⟨k, hkn⟩ := Fin.ext heq.symm
        simp [hi_eq, hSkf]
      · have hne : i ≠ ⟨k, hkn⟩ := fun h' ↦ absurd hlt (by simp [h'])
        simp [hne, hS i hlt]

private def boolCutCheck {n : ℕ} (edges : List (YukawaEdge (Fin (n + 1))))
    (b : Fin n → Bool) : Bool :=
  let inS : Fin (n + 1) → Bool := Fin.cases true b
  let cS := (List.finRange (n + 1)).countP inS
  let cSc := (n + 1) - cS
  let cw := edges.foldl
    (fun acc ed ↦ if inS ed.src != inS ed.dst then acc + ed.weight2 else acc) 0
  !(Nat.ble 2 cS && Nat.ble 2 cSc) || Nat.ble 10 cw

private lemma boolCutCheck_foldl_eq {V E : Type*} (f : E → YukawaEdge V) (edges : List E)
    (inS : V → Bool) :
    (edges.map f).foldl
        (fun acc ed ↦ if inS ed.src != inS ed.dst then acc + ed.weight2 else acc) 0 =
      (edges.map fun e ↦ if inS (f e).src != inS (f e).dst then (f e).weight2 else 0).sum := by
  have aux : ∀ (l : List E) (a : ℕ),
      (l.map f).foldl
        (fun acc ed ↦ if inS ed.src != inS ed.dst then acc + ed.weight2 else acc) a =
      a + (l.map fun e ↦
        if inS (f e).src != inS (f e).dst then (f e).weight2 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro a
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      rw [ih]
      split_ifs <;> omega
  simpa using aux edges 0

private lemma isInternallyWeight5Connected_of_edgeList {n : ℕ} {E : Type*} [Fintype E]
    (G : CompletedYukawaGraph (Fin (n + 1)) E) (edges : List E)
    (hdup : edges.Nodup) (hmemE : ∀ e : E, e ∈ edges)
    (hcheck : forallSubsetBool n (fun _ ↦ false)
      (boolCutCheck (edges.map G.edge)) = true) :
    IsInternallyWeight5Connected G := by
  classical
  have hall := forallSubsetBool_sound n le_rfl (fun _ ↦ false) _ hcheck
  have hsub : ∀ S : Finset (Fin (n + 1)), (0 : Fin (n + 1)) ∈ S →
      2 ≤ S.card → 2 ≤ (Finset.univ \ S).card → 10 ≤ cutWeight2 G S := by
    intro S h0 hS1 hS2
    let b : Fin n → Bool := fun i ↦ decide (i.succ ∈ S)
    let inS : Fin (n + 1) → Bool := Fin.cases true b
    have hb : boolCutCheck (edges.map G.edge) b = true :=
      hall b fun i hi ↦ absurd i.isLt (Nat.not_lt.mpr hi)
    have hinS : ∀ x : Fin (n + 1), inS x = decide (x ∈ S) := by
      intro x
      cases x using Fin.cases with
      | zero => simp [inS, h0]
      | succ i => simp [inS, b]
    have hcS : (List.finRange (n + 1)).countP inS = S.card := by
      rw [List.countP_eq_length_filter]
      have hcard : S.card = (Finset.univ.filter fun x : Fin (n + 1) ↦ x ∈ S).card := by
        simp
      rw [hcard, ← List.toFinset_card_of_nodup ((List.nodup_finRange (n + 1)).filter _)]
      congr 1
      ext x
      simp [hinS x]
    have hcw : (edges.map G.edge).foldl
        (fun acc ed ↦ if inS ed.src != inS ed.dst then acc + ed.weight2 else acc) 0 =
        cutWeight2 G S := by
      rw [boolCutCheck_foldl_eq]
      have huniv : Finset.univ = edges.toFinset := by
        ext e; simp [hmemE e]
      rw [cutWeight2, huniv, ← List.sum_toFinset _ hdup]
      congr 1
      ext e
      rw [hinS (G.edge e).src, hinS (G.edge e).dst]
      by_cases hs : (G.edge e).src ∈ S <;> by_cases hd : (G.edge e).dst ∈ S <;>
        simp [hs, hd]
    have hcSc : n + 1 - S.card = (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    change !(Nat.ble 2 ((List.finRange (n + 1)).countP inS) &&
        Nat.ble 2 (n + 1 - (List.finRange (n + 1)).countP inS)) ||
      Nat.ble 10 ((edges.map G.edge).foldl
        (fun acc ed ↦ if inS ed.src != inS ed.dst then acc + ed.weight2 else acc) 0) = true at hb
    rw [hcS, hcSc, hcw] at hb
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Nat.ble_eq] at hb
    rcases hb with hnot | hok
    · rcases hnot with h1 | h2
      · exact absurd (Nat.ble_eq.mpr hS1) (Bool.eq_false_iff.mp h1)
      · exact absurd (Nat.ble_eq.mpr hS2) (Bool.eq_false_iff.mp h2)
    · exact of_decide_eq_true hok
  intro S hS1 hS2
  by_cases h0 : (0 : Fin (n + 1)) ∈ S
  · exact hsub S h0 hS1 hS2
  · have h0' : (0 : Fin (n + 1)) ∈ Finset.univ \ S :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩
    have hS'' : Finset.univ \ (Finset.univ \ S) = S :=
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
    rw [← cutWeight2_sdiff_univ G S]
    exact hsub (Finset.univ \ S) h0' hS2 (by simpa [hS''] using hS1)

/-! ### 3. Repaired factorization identity `fig:Y4factor` (`gft2.tex:2103--2116`) -/

/-- Three-vertex split gluing of two two-point/three-point Yukawa decompletions `H₁`, `H₂` at the
three split vertices `0` (top fermion), `1` (middle $\phi^4$ boson), and `∞` (bottom fermion),
as depicted in `fig:Y4factor` (`Y4factor.pdf`, `gft2.tex:2110--2115`). Decompleting at the
middle $\phi^4$ vertex `∞` disconnects internal vertices `V₁` and `V₂`, producing a disjoint
product over the fixed endpoints `(0, 1)`. -/
def factorDecompletedGraph {Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    (H₁ : SpinFeynmanGraph (Fin 2) Vint₁ E₁ I₁ C₁)
    (H₂ : SpinFeynmanGraph (Fin 2) Vint₂ E₂ I₂ C₂) :
    SpinFeynmanGraph (Fin 2) (Vint₁ ⊕ Vint₂) (E₁ ⊕ E₂) (I₁ ⊕ I₂) (C₁ ⊕ C₂) :=
  disjointUnionGraph H₁ H₂

/-- Repaired factor identity (`\label{fig:Y4factor}`, `Y4factor.pdf`, `gft2.tex:2115`):
across the three-vertex split `(0, 1, ∞)` in `Y4factor.pdf`, the decompleted Feynman integral
$P_{\overline G}$ factors as $P_{\overline{G_1}} P_{\overline{G_2}}$ (repairing the
typographical misprint $P_{\overline{G_1}} P_{\overline{G_1}}$ at `gft2.tex:2115`). -/
theorem twoPointDecompletion_factor_split {Vint₁ Vint₂ E₁ E₂ I₁ I₂ C₁ C₂ : Type*}
    {D : ℕ} [Fintype Vint₁] [Fintype Vint₂] [Fintype E₁] [Fintype E₂] [Fintype C₁]
    [Fintype C₂] [DecidableEq C₁] [DecidableEq C₂]
    (H₁ : SpinFeynmanGraph (Fin 2) Vint₁ E₁ I₁ C₁)
    (H₂ : SpinFeynmanGraph (Fin 2) Vint₂ E₂ I₂ C₂)
    (u₀ : EuclideanSpace ℝ (Fin D)) (α₁ : I₁ → Fin D) (α₂ : I₂ → Fin D) :
    twoPointIntegral D (factorDecompletedGraph H₁ H₂) 0 u₀ (Sum.elim α₁ α₂) =
      twoPointIntegral D H₁ 0 u₀ α₁ * twoPointIntegral D H₂ 0 u₀ α₂ := by
  rw [factorDecompletedGraph, twoPointIntegral_def, twoPointIntegral_def, twoPointIntegral_def]
  exact feynmanIntegral_disjointUnionGraph D H₁ H₂ ![0, u₀] α₁ α₂

/-! ### 4. Small completed graphs (`fig:smallex`, `Y4examples.pdf`) & 8-loop `G8_614` (`P8`) -/

private def mkBoson {V : Type*} (a b : V) : YukawaEdge V := ⟨a, b, .boson, 2⟩
private def mkFermion {V : Type*} (a b : V) : YukawaEdge V := ⟨a, b, .fermion, 3⟩

private def yukawaCycleWithChords (n : ℕ) (chords : List (Fin n × Fin n)) :
    CompletedYukawaGraph (Fin n) (Fin n ⊕ Fin chords.length) where
  edge e := match e with
    | Sum.inl i =>
      let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩
      mkFermion i j
    | Sum.inr k =>
      let p := chords[k]
      mkBoson p.1 p.2

/-- Completed graph $\overline{G_1}$ of `Y4examples.pdf` (4 vertices, 6 edges, 3 loops,
$P_{\overline{G_1}} = 1$): CCW 4-cycle of fermions with 2 scalar chords `(0,2), (1,3)`. -/
def yukawaG1 : CompletedYukawaGraph (Fin 4) (Fin 4 ⊕ Fin 2) :=
  yukawaCycleWithChords 4 [(0, 2), (1, 3)]

/-- Completed graph $\overline{G_2}$ of `Y4examples.pdf` (3 vertices, 6 edges, 4 loops,
$P_{\overline{G_2}} = 1$): doubled $K_3$ of 6 scalar boson edges (two between each pair). -/
def yukawaG2 : CompletedYukawaGraph (Fin 3) (Fin 6) where
  edge e := match e with
    | 0 => mkBoson 0 1
    | 1 => mkBoson 0 1
    | 2 => mkBoson 1 2
    | 3 => mkBoson 1 2
    | 4 => mkBoson 2 0
    | 5 => mkBoson 2 0

/-- Completed graph $\overline{G_3}$ of `Y4examples.pdf` (5 vertices, 8 edges, 4 loops,
$P_{\overline{G_3}} = 1$): CCW fermion 4-cycle `0..3` plus a central $\phi^4$ vertex `4` joined
to `0, 1, 2, 3`. -/
def yukawaG3 : CompletedYukawaGraph (Fin 5) (Fin 4 ⊕ Fin 4) where
  edge e := match e with
    | Sum.inl i => mkFermion ⟨i.1, by omega⟩ ⟨(i.1 + 1) % 4, by omega⟩
    | Sum.inr k => mkBoson 4 ⟨k.1, by omega⟩

/-- Completed graph $\overline{G_4}$ of `Y4examples.pdf` (6 vertices, 9 edges, 4 loops,
$P_{\overline{G_4}} = 1$): CCW fermion 6-cycle `0..5` with 3 diameter scalar chords
`(0,3), (1,4), (2,5)`. -/
def yukawaG4 : CompletedYukawaGraph (Fin 6) (Fin 6 ⊕ Fin 3) :=
  yukawaCycleWithChords 6 [(0, 3), (1, 4), (2, 5)]

/-- Completed graph $\overline{G_5}$ of `Y4examples.pdf` (7 vertices, 11 edges, 5 loops,
$P_{\overline{G_5}} = -1$): CCW fermion 6-cycle `0..5`, scalar chord `(2,5)`, and an internal
$\phi^4$ vertex `6` joined to `0, 1, 3, 4`. -/
def yukawaG5 : CompletedYukawaGraph (Fin 7) (Fin 6 ⊕ Fin 5) where
  edge e := match e with
    | Sum.inl i => mkFermion ⟨i.1, by omega⟩ ⟨(i.1 + 1) % 6, by omega⟩
    | Sum.inr 0 => mkBoson 6 0
    | Sum.inr 1 => mkBoson 6 1
    | Sum.inr 2 => mkBoson 6 3
    | Sum.inr 3 => mkBoson 6 4
    | Sum.inr 4 => mkBoson 2 5

/-- Completed graph $\overline{G_6}$ of `Y4examples.pdf` (8 vertices, 12 edges, 5 loops,
$P_{\overline{G_6}} = -2$): CCW fermion 8-cycle `0..7` with scalar chords
`(0,3), (4,7), (1,6), (2,5)`. -/
def yukawaG6 : CompletedYukawaGraph (Fin 8) (Fin 8 ⊕ Fin 4) :=
  yukawaCycleWithChords 8 [(0, 3), (4, 7), (1, 6), (2, 5)]

/-- Completed graph $\overline{G_7}$ of `Y4examples.pdf` (8 vertices, 12 edges, 5 loops,
$P_{\overline{G_7}} = 1$): CCW fermion 8-cycle `0..7` with 4 diameter scalar chords
`(0,4), (1,5), (2,6), (3,7)`. -/
def yukawaG7 : CompletedYukawaGraph (Fin 8) (Fin 8 ⊕ Fin 4) :=
  yukawaCycleWithChords 8 [(0, 4), (1, 5), (2, 6), (3, 7)]

/-- Completed graph $\overline{G_8}$ of `Y4examples.pdf` (8 vertices, 12 edges, 5 loops,
$P_{\overline{G_8}} = 3\zeta(3) - 1$): CCW fermion 8-cycle `0..7` with scalar chords
`(0,3), (4,7), (1,5), (2,6)`. -/
def yukawaG8 : CompletedYukawaGraph (Fin 8) (Fin 8 ⊕ Fin 4) :=
  yukawaCycleWithChords 8 [(0, 3), (4, 7), (1, 5), (2, 6)]

private def sumEdgeList (a b : ℕ) : List (Fin a ⊕ Fin b) :=
  ((List.finRange a).map Sum.inl) ++ ((List.finRange b).map Sum.inr)

private lemma sumEdgeList_nodup (a b : ℕ) : (sumEdgeList a b).Nodup := by
  unfold sumEdgeList
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange a).map Sum.inl_injective,
    (List.nodup_finRange b).map Sum.inr_injective, ?_⟩
  intro x hx y hy
  simp only [List.mem_map] at hx hy
  rcases hx with ⟨i, _, rfl⟩
  rcases hy with ⟨j, _, rfl⟩
  simp

private lemma mem_sumEdgeList {a b : ℕ} (e : Fin a ⊕ Fin b) : e ∈ sumEdgeList a b := by
  unfold sumEdgeList
  rcases e with i | j
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j))

private lemma valid_sum {n a b : ℕ} (G : CompletedYukawaGraph (Fin n) (Fin a ⊕ Fin b))
    (h1 : ∀ i : Fin a, (G.edge (Sum.inl i)).src ≠ (G.edge (Sum.inl i)).dst ∧
      (G.edge (Sum.inl i)).weight2 =
        match (G.edge (Sum.inl i)).particle with | .boson => 2 | .fermion => 3)
    (h2 : ∀ j : Fin b, (G.edge (Sum.inr j)).src ≠ (G.edge (Sum.inr j)).dst ∧
      (G.edge (Sum.inr j)).weight2 =
        match (G.edge (Sum.inr j)).particle with | .boson => 2 | .fermion => 3)
    (hv : ∀ v : Fin n,
      (scalarDeg G v = 4 ∧ fermionInDeg G v = 0 ∧ fermionOutDeg G v = 0) ∨
      (scalarDeg G v = 1 ∧ fermionInDeg G v = 1 ∧ fermionOutDeg G v = 1)) :
    IsYukawaValid G := by
  refine ⟨fun e ↦ ?_, hv⟩
  rcases e with i | j
  · exact h1 i
  · exact h2 j

/-- Validity and internal weight-5 connectivity of all 8 completed Yukawa-$\phi^4$ graphs up to 5
loops in Figure `fig:smallex` (`Y4examples.pdf`, `gft2.tex:2121--2132`). -/
theorem yukawa_small_examples_valid_and_connected :
    (IsYukawaValid yukawaG1 ∧ IsInternallyWeight5Connected yukawaG1) ∧
    (IsYukawaValid yukawaG2 ∧ IsInternallyWeight5Connected yukawaG2) ∧
    (IsYukawaValid yukawaG3 ∧ IsInternallyWeight5Connected yukawaG3) ∧
    (IsYukawaValid yukawaG4 ∧ IsInternallyWeight5Connected yukawaG4) ∧
    (IsYukawaValid yukawaG5 ∧ IsInternallyWeight5Connected yukawaG5) ∧
    (IsYukawaValid yukawaG6 ∧ IsInternallyWeight5Connected yukawaG6) ∧
    (IsYukawaValid yukawaG7 ∧ IsInternallyWeight5Connected yukawaG7) ∧
    (IsYukawaValid yukawaG8 ∧ IsInternallyWeight5Connected yukawaG8) := by
  refine ⟨⟨valid_sum _ (by decide) (by decide) (by decide),
      isInternallyWeight5Connected_of_edgeList _ _ (sumEdgeList_nodup 4 2) mem_sumEdgeList
        (by decide)⟩,
    ⟨⟨by decide, by decide⟩, isInternallyWeight5Connected_of_edgeList _ (List.finRange 6)
      (List.nodup_finRange 6) List.mem_finRange (by decide)⟩,
    ⟨valid_sum _ (by decide) (by decide) (by decide),
      isInternallyWeight5Connected_of_edgeList _ _ (sumEdgeList_nodup 4 4) mem_sumEdgeList
        (by decide)⟩,
    ⟨valid_sum _ (by decide) (by decide) (by decide),
      isInternallyWeight5Connected_of_edgeList _ _ (sumEdgeList_nodup 6 3) mem_sumEdgeList
        (by decide)⟩,
    ⟨valid_sum _ (by decide) (by decide) (by decide),
      isInternallyWeight5Connected_of_edgeList _ _ (sumEdgeList_nodup 6 5) mem_sumEdgeList
        (by decide)⟩,
    ⟨valid_sum _ (by decide) (by decide) (by decide),
      isInternallyWeight5Connected_of_edgeList _ _ (sumEdgeList_nodup 8 4) mem_sumEdgeList
        (by decide)⟩,
    ⟨valid_sum _ (by decide) (by decide) (by decide),
      isInternallyWeight5Connected_of_edgeList _ _ (sumEdgeList_nodup 8 4) mem_sumEdgeList
        (by decide)⟩,
    ⟨valid_sum _ (by decide) (by decide) (by decide),
      isInternallyWeight5Connected_of_edgeList _ _ (sumEdgeList_nodup 8 4) mem_sumEdgeList
        (by decide)⟩⟩

/-- Decompletion of the pure-$\phi^4$ doubled-$K_3$ graph `yukawaG2` (`0` internal vertices, two
weight-1 scalar edges joining external `0` and `1`), evaluating directly to `1` in $D = 4$ on any
unit vector `u₀` (`Y4examples.pdf`, second graph). -/
def yukawaG2Decompleted : SpinFeynmanGraph (Fin 2) Empty (Fin 2) Empty Empty where
  edge _ := ⟨Sum.inl 0, Sum.inl 1, 1, .numerator, 0⟩
  wiring :=
    { toFun := fun s ↦ False.elim (Nat.not_lt_zero s.2.1 s.2.2)
      invFun := fun s ↦ match s with | Sum.inl i => i.elim | Sum.inr (c, _) => c.elim
      left_inv := fun s ↦ False.elim (Nat.not_lt_zero s.2.1 s.2.2)
      right_inv := fun s ↦ match s with | Sum.inl i => i.elim | Sum.inr (c, _) => c.elim }

/-- Explicit evaluation of `yukawaG2Decompleted` (`P_{\overline{G_2}} = 1`, `Y4examples.pdf`):
at $D = 4$ ($\lambda = 1$) and unit separation `‖u₀‖ = 1`, `twoPointIntegral` equals `1`. -/
theorem yukawaG2_decompleted_period_eq_one {u₀ : EuclideanSpace ℝ (Fin 4)} (hu₀ : ‖u₀‖ = 1) :
    twoPointIntegral 4 yukawaG2Decompleted 0 u₀ Empty.elim = 1 := by
  have hu_ne : (0 : EuclideanSpace ℝ (Fin 4)) ≠ u₀ := fun h ↦ by
    rw [← h, norm_zero] at hu₀; exact zero_ne_one hu₀
  rw [twoPointIntegral_def, feynmanIntegral_def, Fintype.card_empty, Nat.cast_zero, mul_zero,
    Real.rpow_zero, one_mul]
  have hfn : feynmanIntegrand 4 yukawaG2Decompleted ![0, u₀] Empty.elim = fun _ ↦ (1 : ℝ) := by
    ext u
    rw [feynmanIntegrand_def, Fintype.sum_unique, Fin.prod_univ_two]
    have h01 : ∀ e : Fin 2, yukawaG2Decompleted.edge e =
        ⟨Sum.inl 0, Sum.inl 1, 1, .numerator, 0⟩ := fun _ ↦ by
      unfold yukawaG2Decompleted; rfl
    have heq : ∀ (γ : Empty → Fin 4) (e : Fin 2),
        edgePropagator (yukawaG2Decompleted.edge e).kind 4 (yukawaG2Decompleted.edge e).weight
          (edgeSpinIndices yukawaG2Decompleted Empty.elim γ e)
          (Sum.elim ![0, u₀] u (yukawaG2Decompleted.edge e).src)
          (Sum.elim ![0, u₀] u (yukawaG2Decompleted.edge e).dst) = 1 := fun γ e ↦ by
      have hk : (yukawaG2Decompleted.edge e).kind = .numerator := by rw [h01 e]
      have hw : (yukawaG2Decompleted.edge e).weight = 1 := by rw [h01 e]
      have hsp : (yukawaG2Decompleted.edge e).spin = 0 := by rw [h01 e]
      have hsrc : Sum.elim ![0, u₀] u (yukawaG2Decompleted.edge e).src = 0 := by rw [h01 e]; rfl
      have hdst : Sum.elim ![0, u₀] u (yukawaG2Decompleted.edge e).dst = u₀ := by rw [h01 e]; rfl
      rw [hk, hw, hsrc, hdst, edgePropagator_numerator,
        numPropagator_of_ne 4 1 _ hu_ne,
        Finset.prod_eq_one (fun j _ ↦ False.elim (Nat.not_lt_zero j.1 (lt_of_lt_of_eq j.2 hsp))),
        one_mul, hsp, sub_zero, hu₀, Real.one_rpow]
    rw [heq _ 0, heq _ 1, mul_one]
  have huniv : (volume (Set.univ : Set (Empty → EuclideanSpace ℝ (Fin 4)))) = 1 := by
    change Measure.pi (fun _ ↦ volume) Set.univ = 1
    rw [Measure.pi_univ]; simp
  rw [hfn, integral_const, Measure.real_def, huniv, ENNReal.toReal_one, smul_eq_mul, mul_one]

/-- The 18-vertex, 27-edge, 10-loop completed Yukawa-$\phi^4$ graph `G8_614` (`fig:largeex`,
`G8_614.pdf`, `gft2.tex:2134--2164`), giving an 8-loop contribution to the Yukawa
$\beta$-function: CCW fermion 18-cycle `i → (i + 1) mod 18` together with the 9 scalar chords
`(0,4), (1,6), (2,17), (3,13), (5,9), (7,12), (8,16), (10,15), (11,14)`. -/
def yukawaG8_614 : CompletedYukawaGraph (Fin 18) (Fin 18 ⊕ Fin 9) :=
  yukawaCycleWithChords 18
    [(0, 4), (1, 6), (2, 17), (3, 13), (5, 9), (7, 12), (8, 16), (10, 15), (11, 14)]

/-- `yukawaG8_614` satisfies `IsYukawaValid`, has 18 vertices, 27 edges, completed loop count
`27 - 18 + 1 = 10`, and Yukawa-decompleted loop count `8` (`gft2.tex:2137, 2162--2164`). -/
theorem yukawaG8_614_structure :
    IsYukawaValid yukawaG8_614 ∧
    completedLoopCount yukawaG8_614 = 10 ∧
    (((Fintype.card (Fin 18 ⊕ Fin 9) - 3 : ℕ) : ℤ) -
      ((Fintype.card (Fin 18) - 1 : ℕ) : ℤ) + 1) = 8 := by
  refine ⟨⟨fun e ↦ ?_, fun v ↦ ?_⟩, ?_, ?_⟩
  · rcases e with i | k
    · fin_cases i <;> decide
    · fin_cases k <;> decide
  · fin_cases v <;> decide
  · simp [completedLoopCount]
  · simp

/-- Exact MZV / $\pi$ / Riemann-zeta right-hand side of Equation `(\ref{P8})`
(`gft2.tex:2143--2149`) evaluated by `HyperlogProcedures` for `yukawaG8_614`:
$P_{\overline G} = \frac{15}{2}\zeta(5) - 39\zeta(3)^2 + \frac{175}{8}\zeta(7)
- 143\zeta(3)\zeta(5) - 44\zeta(3)^3 + \frac{16745}{36}\zeta(9) + 332\zeta(3)\zeta(7)
+ 165\zeta(5)^2 + \frac{3}{10}\pi^6\zeta(5) - \frac{189}{50}\pi^4\zeta(7)
- \frac{1701}{2}\pi^2\zeta(9) - \frac{567}{5}\zeta(5,3,3) - \frac{5}{2}\zeta(3)^2\zeta(5)
+ \frac{160377}{20}\zeta(11) - 14\zeta(3)^4 + \frac{18985}{72}\zeta(3)\zeta(9)
- \frac{4485}{8}\zeta(5)\zeta(7)$. -/
def g8_614PeriodRHS : ℝ :=
  let z3 : ℝ := (riemannZeta 3).re
  let z5 : ℝ := (riemannZeta 5).re
  let z7 : ℝ := (riemannZeta 7).re
  let z9 : ℝ := (riemannZeta 9).re
  let z11 : ℝ := (riemannZeta 11).re
  let z533 : ℝ := MultipleZeta.multipleZeta [5, 3, 3]
  (15 / 2) * z5 - 39 * z3 ^ 2 + (175 / 8) * z7 - 143 * z3 * z5 -
    44 * z3 ^ 3 + (16745 / 36) * z9 + 332 * z3 * z7 + 165 * z5 ^ 2 +
    (3 / 10) * Real.pi ^ 6 * z5 - (189 / 50) * Real.pi ^ 4 * z7 -
    (1701 / 2) * Real.pi ^ 2 * z9 - (567 / 5) * z533 -
    (5 / 2) * z3 ^ 2 * z5 + (160377 / 20) * z11 -
    14 * z3 ^ 4 + (18985 / 72) * z3 * z9 - (4485 / 8) * z5 * z7

/-- Statement of the `HyperlogProcedures` numerical/symbolic period evaluation `\label{P8}`
(`gft2.tex:2143--2148`) matching a given decompleted 8-loop integral `P` against
`g8_614PeriodRHS`. -/
def G8_614PeriodFormula (P : ℝ) : Prop :=
  P = g8_614PeriodRHS

end Papers.arxiv_2504_05850
end
