module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshwardhan Praveen, Jacob Brown,
   Christopher Earls, "chebgreen: Learning and Interpolating Continuous Empirical Green's
   Functions from Data", arXiv:2501.18715 (v1), https://arxiv.org/abs/2501.18715v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Geometry.Riemannian.HilbertStiefel.Defs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Quasimatrix Spaces, Approximate Distance Functions, and Singular Value Expansion

This module formalizes the Hilbert-space quasimatrix framework, covariance kernels, Rvachev and
Biswas–Shapiro approximate distance functions, Chebyshev second-kind interpolation nodes,
Hilbert-space Householder reflections, the bivariate singular value expansion algorithm from
CUR/CDR approximations, and the Stiefel tangent-space orthogonal projection proof from
`arXiv:2501.18715v1` under standard Lean axioms.

## Main declarations

* `L2Space`, `QuasimatrixSpace`: canonical real $L^2(\Omega)$ space and $K$-column quasimatrix
  Hilbert space $H = (L^2(\Omega))^K$.
* `aleph0_le_rank_l2Space_Icc`, `two_mul_le_rank_l2Space_Icc`, `add_one_le_rank_l2Space_Icc`:
  infinite linear dimension of $L^2([a, b])$ for $a < b$.
* `theorem1_tangentProj_idempotent`, `theorem1_tangentProj_selfAdjoint`,
  `theorem1_tangentProj_trace_selfAdjoint`, `theorem1_tangentProj_range`,
  `theorem1_tangentProj_eq_starProjection`: orthogonal projection onto the Stiefel tangent space
  $T_\Phi S_K(H)$ on $(L^2(\Omega))^K$.
* `seKernel`, `periodicKernel`: squared-exponential and periodic Gaussian-process covariance
  kernels.
* `segmentADF`, `segmentADF_eq_zero_iff`: Rvachev line-segment approximate distance function and
  exact zero-locus characterization on `segment ℝ p₁ p₂`.
* `rEquiv4`, `rectADF`, `rectADF_pos_of_mem_Ioo`, `dirichletGreenAnsatz`: Biswas–Shapiro
  order-$1$ R-equivalence rectangular approximate distance function, interior positivity,
  boundary vanishing, continuity, and automatic homogeneous Dirichlet boundary enforcement.
* `chebyshevNode`, `strictAnti_chebyshevNode_fin`, `injOn_chebyshevNode`: Chebyshev points of
  the second kind and Lagrange node distinctness.
* `householderOp`, `householderOp_column_reflection`: self-adjoint involutive isometric
  Householder reflector on a real inner product space.
* `alg1Left`, `alg1Right`, `alg1SingularValues`, `alg1_pointwise_kernel_eq`,
  `alg1_integralOp_eq`, `alg1_l2_kernel_ae_eq`, `sve_l2_prod_norm_sq`: exactness and
  Hilbert–Schmidt norm identities for the bivariate singular value expansion.

## Source correspondence

* Section 2.1 (`sec:dataset-generation`, `main.tex:171–179`): `seKernel`, `periodicKernel`.
* Section 2.3 (`eq:loss-function-greenlearning`, `main.tex:214–254`): `segmentH`, `segmentT`,
  `segmentPhi`, `segmentADF`, `rEquiv4`, `rectADF`, `dirichletGreenAnsatz`.
* Section 2.4 (`subsec:chebfun2-aprox`, `eq: chebfun2-approx`, `main.tex:258–340`): `L2Space`,
  `QuasimatrixSpace`, `chebyshevNode`, `quasimatrixMul`.
* Section 2.5 (`sec-singular-value-expansion`, Algorithm 1 `sve-chebfun2`, `main.tex:343–388`):
  `householderOp`, `householderSign`, `alg1Left`, `alg1Right`, `alg1SingularValues`,
  `alg1_pointwise_kernel_eq`, `alg1_integralOp_eq`, `alg1_l2_kernel_ae_eq`,
  `sve_l2_prod_norm_sq`.
* Section 2.6 & Appendix A (`subsec:interp`, Theorem 1 `theorem-one`, `main.tex:419–454`,
  `866–903`): `theorem1_tangentProj_idempotent`, `theorem1_tangentProj_selfAdjoint`,
  `theorem1_tangentProj_trace_selfAdjoint`, `theorem1_tangentProj_range`,
  `theorem1_tangentProj_eq_starProjection`.

## Formalization Notes

* In `main.tex:247`, the order-$1$ R-equivalence formula
  $(\beta_1^{-1} + \beta_2^{-1} + \beta_3^{-1} + \beta_4^{-1})^{-1}$ is extended continuously by
  $0$ at boundary points where one or more segment distances $\beta_i$ vanish (`rEquiv4`,
  `rectADF`), matching the rationalized form $\beta_1\beta_2\beta_3\beta_4 / \sum_i \prod_{j\ne i}
  \beta_j$ (`rEquiv4_eq_mul_div`).
-/

public section

namespace Papers.arxiv_2501_18715

open scoped InnerProductSpace Cardinal Matrix
open MeasureTheory HilbertStiefel

/-! ### Real $L^2(\Omega)$ Hilbert space, infinite rank, and quasimatrix space -/

/-- Canonical real $L^2(\Omega)$ Bochner-Lebesgue space on a measurable subset
$\Omega \subseteq \mathbb{R}$. -/
@[nolint defsWithUnderscore]
abbrev L2Space (Ω : Set ℝ) : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Ω)

/-- Space $H = (L^2(\Omega))^K$ of $K$-column quasimatrices endowed with the $\ell^2$-product
Hilbert-space structure. -/
@[nolint defsWithUnderscore]
abbrev QuasimatrixSpace (Ω : Set ℝ) (K : ℕ) : Type :=
  PiLp 2 (fun _ : Fin K ↦ L2Space Ω)

private noncomputable def subintervalIoo (a b : ℝ) (N : ℕ) (j : Fin N) : Set ℝ :=
  Set.Ioo (a + (j : ℝ) * (b - a) / N) (a + ((j : ℝ) + 1) * (b - a) / N)

private lemma subintervalIoo_subset_Icc {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin N) : subintervalIoo a b N j ⊆ Set.Icc a b := by
  intro x hx
  have hba : 0 < b - a := sub_pos.mpr hab
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hj_le : (j : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  refine ⟨by linarith [hx.1, show 0 ≤ (j : ℝ) * (b - a) / N by positivity], ?_⟩
  have hright : ((j : ℝ) + 1) * (b - a) / N ≤ b - a := (div_le_iff₀ hNr).mpr (by nlinarith)
  linarith [hx.2]

private lemma measure_subintervalIoo_ne_top {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin N) :
    (MeasureTheory.volume.restrict (Set.Icc a b)) (subintervalIoo a b N j) ≠ ⊤ := by
  have hsub := subintervalIoo_subset_Icc hab hN j
  dsimp only [subintervalIoo] at hsub ⊢
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

private lemma measureReal_subintervalIoo_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin N) :
    0 < (MeasureTheory.volume.restrict (Set.Icc a b)).real (subintervalIoo a b N j) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlen : 0 < (a + ((j : ℝ) + 1) * (b - a) / N) - (a + (j : ℝ) * (b - a) / N) := by
    have hring :
        (a + ((j : ℝ) + 1) * (b - a) / N) - (a + (j : ℝ) * (b - a) / N) = (b - a) / N := by ring
    rw [hring]; positivity
  have hsub := subintervalIoo_subset_Icc hab hN j
  dsimp only [subintervalIoo] at hsub ⊢
  rw [Measure.real_def, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub,
    Real.volume_Ioo, ENNReal.toReal_ofReal hlen.le]
  exact hlen

private lemma subintervalIoo_inter_eq_empty {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {i j : Fin N} (hij : i ≠ j) :
    subintervalIoo a b N i ∩ subintervalIoo a b N j = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxi hxj
  have hba : 0 < b - a := sub_pos.mpr hab
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : ((i : ℝ) + 1) * (b - a) / N ≤ (j : ℝ) * (b - a) / N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hba.le) hNr.le
    linarith [hxi.2, hxj.1]
  · have hle : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hdiv : ((j : ℝ) + 1) * (b - a) / N ≤ (i : ℝ) * (b - a) / N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hba.le) hNr.le
    linarith [hxj.2, hxi.1]

private noncomputable def subintervalIndicator {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin N) : L2Space (Set.Icc a b) :=
  MeasureTheory.indicatorConstLp 2 (s := subintervalIoo a b N j) measurableSet_Ioo
    (measure_subintervalIoo_ne_top hab hN j) (1 : ℝ)

private lemma linearIndependent_subintervalIndicator {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 0 < N) : LinearIndependent ℝ (subintervalIndicator hab hN) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hinner (i : Fin N) :
      ⟪subintervalIndicator hab hN i, subintervalIndicator hab hN j⟫_ℝ =
        (MeasureTheory.volume.restrict (Set.Icc a b)).real
          (subintervalIoo a b N i ∩ subintervalIoo a b N j) :=
    MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      measurableSet_Ioo measurableSet_Ioo
      (measure_subintervalIoo_ne_top hab hN i) (measure_subintervalIoo_ne_top hab hN j)
  have h0 :
      ⟪∑ i : Fin N, g i • subintervalIndicator hab hN i, subintervalIndicator hab hN j⟫_ℝ =
        0 := by rw [hg, inner_zero_left]
  rw [sum_inner, Finset.sum_eq_single j] at h0
  · rw [real_inner_smul_left, hinner j, Set.inter_self] at h0
    exact (mul_eq_zero.mp h0).resolve_right (measureReal_subintervalIoo_pos hab hN j).ne'
  · intro i _ hij
    rw [real_inner_smul_left, hinner i, subintervalIoo_inter_eq_empty hab hN hij,
      measureReal_empty, mul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- For any nondegenerate closed interval $[a, b]$ with $a < b$, the real Hilbert space
$L^2([a, b])$ is infinite-dimensional ($\aleph_0 \le \mathrm{rank}_{\mathbb{R}} L^2([a, b])$). -/
theorem aleph0_le_rank_l2Space_Icc {a b : ℝ} (hab : a < b) :
    (ℵ₀ : Cardinal) ≤ Module.rank ℝ (L2Space (Set.Icc a b)) := by
  rw [Cardinal.aleph0_le]
  intro n
  have hcard := (linearIndependent_subintervalIndicator hab (Nat.succ_pos n)).cardinal_le_rank
  rw [Cardinal.mk_fintype, Fintype.card_fin] at hcard
  exact (Nat.cast_le.mpr (Nat.le_succ n)).trans hcard

/-- For $a < b$ and any $K \in \mathbb{N}$, $2K \le \mathrm{rank}_{\mathbb{R}} L^2([a, b])$. -/
theorem two_mul_le_rank_l2Space_Icc {a b : ℝ} (hab : a < b) (K : ℕ) :
    (2 * K : Cardinal) ≤ Module.rank ℝ (L2Space (Set.Icc a b)) := by
  have hnat : (2 * K : Cardinal) = ((2 * K : ℕ) : Cardinal) := by push_cast; rfl
  rw [hnat]
  exact Cardinal.natCast_lt_aleph0.le.trans (aleph0_le_rank_l2Space_Icc hab)

/-- For $a < b$ and any $K \in \mathbb{N}$, $K + 1 \le \mathrm{rank}_{\mathbb{R}} L^2([a, b])$. -/
theorem add_one_le_rank_l2Space_Icc {a b : ℝ} (hab : a < b) (K : ℕ) :
    (K + 1 : Cardinal) ≤ Module.rank ℝ (L2Space (Set.Icc a b)) := by
  have hnat : (K + 1 : Cardinal) = ((K + 1 : ℕ) : Cardinal) := by push_cast; rfl
  rw [hnat]
  exact Cardinal.natCast_lt_aleph0.le.trans (aleph0_le_rank_l2Space_Icc hab)

/-! ### Quasimatrix inner product and Stiefel tangent-space projection -/

/-- The Hilbert inner product on $H = (L^2(\Omega))^K$ equals both the columnwise sum of
$L^2(\Omega)$ inner products and the matrix trace $\mathrm{tr}(\Phi^* \Psi)$. -/
theorem quasimatrixSpace_inner_eq_sum_and_trace {Ω : Set ℝ} {K : ℕ}
    (Φ Ψ : QuasimatrixSpace Ω K) :
    ⟪Φ, Ψ⟫_ℝ = (∑ j : Fin K, ⟪Φ j, Ψ j⟫_ℝ) ∧
      (∑ j : Fin K, ⟪Φ j, Ψ j⟫_ℝ) = (outerProd Φ Ψ).trace :=
  ⟨PiLp.inner_apply Φ Ψ, (PiLp.inner_apply Φ Ψ).symm.trans (inner_eq_trace_outerProd Φ Ψ)⟩

/-- Algebraic trace identity $(\mathrm{tr}([\Phi(\Phi^*\Psi + \Psi^*\Phi)]^*\Gamma) =
\mathrm{tr}((\Phi^*\Psi + \Psi^*\Phi)(\Phi^*\Gamma)))$ on $(L^2(\Omega))^K$. -/
theorem theorem1_trace_outerProd_rightMatMul_sym {Ω : Set ℝ} {K : ℕ}
    (Φ Ψ Γ : QuasimatrixSpace Ω K) :
    (outerProd (rightMatMul Φ (outerProd Φ Ψ + outerProd Ψ Φ)) Γ).trace =
      ((outerProd Φ Ψ + outerProd Ψ Φ) * outerProd Φ Γ).trace := by
  rw [outerProd_rightMatMul_left, Matrix.transpose_add, transpose_outerProd, transpose_outerProd,
    add_comm (outerProd Ψ Φ) (outerProd Φ Ψ)]

/-- Symmetry of the trace pairing
$\mathrm{tr}([\Phi(\Phi^*\Psi + \Psi^*\Phi)]^*\Gamma) =
\mathrm{tr}(\Psi^*[\Phi(\Phi^*\Gamma + \Gamma^*\Phi)])$ on $(L^2(\Omega))^K$. -/
theorem theorem1_trace_sym_adj {Ω : Set ℝ} {K : ℕ}
    (Φ Ψ Γ : QuasimatrixSpace Ω K) :
    (outerProd (rightMatMul Φ (outerProd Φ Ψ + outerProd Ψ Φ)) Γ).trace =
      (outerProd Ψ (rightMatMul Φ (outerProd Φ Γ + outerProd Γ Φ))).trace := by
  rw [theorem1_trace_outerProd_rightMatMul_sym, outerProd_rightMatMul_right,
    Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add]
  have hterm :
      (outerProd Φ Ψ * outerProd Φ Γ).trace = (outerProd Ψ Φ * outerProd Γ Φ).trace := by
    rw [← Matrix.trace_transpose (outerProd Ψ Φ * outerProd Γ Φ), Matrix.transpose_mul,
      transpose_outerProd, transpose_outerProd, Matrix.trace_mul_comm]
  rw [hterm, add_comm]

/-- Idempotence $P_\Phi(P_\Phi(\Psi)) = P_\Phi(\Psi)$ of the Stiefel tangent projection
$P_\Phi(\Psi) = \Psi - \Phi\,\mathrm{sym}(\Phi^*\Psi)$ on $(L^2(\Omega))^K$. -/
theorem theorem1_tangentProj_idempotent {Ω : Set ℝ} {K : ℕ} {Φ : QuasimatrixSpace Ω K}
    (hΦ : Φ ∈ stiefelSet (L2Space Ω) K) (Ψ : QuasimatrixSpace Ω K) :
    tangentProjCLM Φ (tangentProjCLM Φ Ψ) = tangentProjCLM Φ Ψ := by
  simpa only [ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun (tangentProjCLM_comp_self hΦ) Ψ

/-- Self-adjointness $\langle P_\Phi \Psi, \Gamma \rangle_H = \langle \Psi, P_\Phi \Gamma \rangle_H$
of the Stiefel tangent projection on $(L^2(\Omega))^K$. -/
theorem theorem1_tangentProj_selfAdjoint {Ω : Set ℝ} {K : ℕ} {Φ : QuasimatrixSpace Ω K}
    (hΦ : Φ ∈ stiefelSet (L2Space Ω) K) (Ψ Γ : QuasimatrixSpace Ω K) :
    ⟪tangentProjCLM Φ Ψ, Γ⟫_ℝ = ⟪Ψ, tangentProjCLM Φ Γ⟫_ℝ :=
  tangentProjCLM_isSymmetric hΦ Ψ Γ

/-- Trace-form self-adjointness $\mathrm{tr}((P_\Phi \Psi)^* \Gamma) =
\mathrm{tr}(\Psi^* P_\Phi \Gamma)$ on $(L^2(\Omega))^K$. -/
theorem theorem1_tangentProj_trace_selfAdjoint {Ω : Set ℝ} {K : ℕ} {Φ : QuasimatrixSpace Ω K}
    (hΦ : Φ ∈ stiefelSet (L2Space Ω) K) (Ψ Γ : QuasimatrixSpace Ω K) :
    (outerProd (tangentProjCLM Φ Ψ) Γ).trace = (outerProd Ψ (tangentProjCLM Φ Γ)).trace := by
  rw [← inner_eq_trace_outerProd, ← inner_eq_trace_outerProd]
  exact theorem1_tangentProj_selfAdjoint hΦ Ψ Γ

/-- Surjectivity onto the Stiefel tangent space: the range of $P_\Phi$ on $(L^2(\Omega))^K$ is
equal to $T_\Phi S_K(H)$. -/
theorem theorem1_tangentProj_range {Ω : Set ℝ} {K : ℕ} {Φ : QuasimatrixSpace Ω K}
    (hΦ : Φ ∈ stiefelSet (L2Space Ω) K) :
    Set.range (tangentProjCLM Φ) =
      (tangentSubmodule (L2Space Ω) K Φ : Set (QuasimatrixSpace Ω K)) := by
  ext Ψ
  exact ⟨fun ⟨Ξ, hΞ⟩ ↦ hΞ ▸ tangentProjCLM_mem hΦ Ξ,
    fun hΨ ↦ ⟨Ψ, tangentProjCLM_eq_self_of_mem hΨ⟩⟩

/-- Identification of $P_\Phi$ with the Hilbert-space orthogonal projection (`starProjection`)
onto $T_\Phi S_K(H) \subseteq (L^2(\Omega))^K$. -/
theorem theorem1_tangentProj_eq_starProjection {Ω : Set ℝ} {K : ℕ} {Φ : QuasimatrixSpace Ω K}
    (hΦ : Φ ∈ stiefelSet (L2Space Ω) K) :
    tangentProjCLM Φ = (tangentSubmodule (L2Space Ω) K Φ).starProjection :=
  tangentProjCLM_eq_starProjection hΦ

/-! ### Squared-exponential and periodic Gaussian-process covariance kernels -/

/-- Squared-exponential covariance kernel
$K_{\mathrm{SE}}(x, s) = \exp(-(x - s)^2 / (2 l^2))$. -/
@[nolint defsWithUnderscore]
noncomputable def seKernel (l x s : ℝ) : ℝ :=
  Real.exp (-(x - s) ^ 2 / (2 * l ^ 2))

theorem seKernel_def (l : ℝ) :
    seKernel l = fun x s ↦ Real.exp (-(x - s) ^ 2 / (2 * l ^ 2)) := by rfl

@[simp, grind =]
theorem seKernel_apply (l x s : ℝ) :
    seKernel l x s = Real.exp (-(x - s) ^ 2 / (2 * l ^ 2)) := by rfl

/-- Symmetry of the squared-exponential covariance kernel. -/
theorem seKernel_symm (l x s : ℝ) : seKernel l x s = seKernel l s x := by
  simp only [seKernel_apply]; congr 1; ring

theorem seKernel_self (l x : ℝ) : seKernel l x x = 1 := by simp [seKernel_apply]

/-- Strict positivity of the squared-exponential covariance kernel. -/
theorem seKernel_pos (l x s : ℝ) : 0 < seKernel l x s := by
  rw [seKernel_apply]; exact Real.exp_pos _

/-- Upper bound $K_{\mathrm{SE}}(x, s) \le 1$ on the squared-exponential covariance kernel. -/
theorem seKernel_le_one (l x s : ℝ) : seKernel l x s ≤ 1 := by
  rw [seKernel_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Periodic covariance kernel
$K_{\mathrm{Periodic}}(x, s) = \exp(-2 \sin^2(\pi |x - s| / p) / l ^ 2)$. -/
@[nolint defsWithUnderscore]
noncomputable def periodicKernel (l p x s : ℝ) : ℝ :=
  Real.exp (-2 * Real.sin (Real.pi * |x - s| / p) ^ 2 / l ^ 2)

theorem periodicKernel_def (l p : ℝ) :
    periodicKernel l p =
      fun x s ↦ Real.exp (-2 * Real.sin (Real.pi * |x - s| / p) ^ 2 / l ^ 2) := by rfl

@[simp, grind =]
theorem periodicKernel_apply (l p x s : ℝ) :
    periodicKernel l p x s =
      Real.exp (-2 * Real.sin (Real.pi * |x - s| / p) ^ 2 / l ^ 2) := by rfl

/-- Symmetry of the periodic covariance kernel. -/
theorem periodicKernel_symm (l p x s : ℝ) : periodicKernel l p x s = periodicKernel l p s x := by
  simp only [periodicKernel_apply, abs_sub_comm]

theorem periodicKernel_self (l p x : ℝ) : periodicKernel l p x x = 1 := by
  simp [periodicKernel_apply]

/-- Strict positivity of the periodic covariance kernel. -/
theorem periodicKernel_pos (l p x s : ℝ) : 0 < periodicKernel l p x s := by
  rw [periodicKernel_apply]; exact Real.exp_pos _

/-- Upper bound $K_{\mathrm{Periodic}}(x, s) \le 1$ on the periodic covariance kernel. -/
theorem periodicKernel_le_one (l p x s : ℝ) : periodicKernel l p x s ≤ 1 := by
  rw [periodicKernel_apply, Real.exp_le_one_iff]
  have hnum : -2 * Real.sin (Real.pi * |x - s| / p) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * |x - s| / p))]
  exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg l)

private lemma sin_sq_pi_abs_div (p u : ℝ) :
    Real.sin (Real.pi * |u| / p) ^ 2 = Real.sin (Real.pi * u / p) ^ 2 := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, show Real.pi * (-u) / p = -(Real.pi * u / p) by ring,
      Real.sin_neg, neg_sq]

/-- Periodicity of $x \mapsto K_{\mathrm{Periodic}}(x, s)$ with period $p \ne 0$. -/
theorem periodicKernel_periodic {p : ℝ} (hp : p ≠ 0) (l x s : ℝ) :
    periodicKernel l p (x + p) s = periodicKernel l p x s := by
  simp only [periodicKernel_apply, sin_sq_pi_abs_div]
  have hshift : Real.pi * (x + p - s) / p = Real.pi * (x - s) / p + Real.pi := by
    field_simp [hp]; ring
  rw [hshift, Real.sin_add_pi, neg_sq]

/-! ### Rvachev line-segment and Biswas–Shapiro rectangular approximate distance functions -/

/-- Euclidean length $L = \sqrt{(x_1 - x_2)^2 + (s_1 - s_2)^2}$ of the planar segment between
$p_1$ and $p_2$. -/
@[nolint defsWithUnderscore]
noncomputable def segmentLen (p₁ p₂ : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2)

theorem segmentLen_def :
    segmentLen = fun p₁ p₂ : ℝ × ℝ ↦ Real.sqrt ((p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2) := by rfl

@[simp, grind =]
theorem segmentLen_apply (p₁ p₂ : ℝ × ℝ) :
    segmentLen p₁ p₂ = Real.sqrt ((p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2) := by rfl

/-- Signed normal distance $h(p)$ from $p \in \mathbb{R}^2$ to the directed line through $p_1$
and $p_2$. -/
@[nolint defsWithUnderscore]
noncomputable def segmentH (p₁ p₂ p : ℝ × ℝ) : ℝ :=
  ((p.1 - p₁.1) * (p₂.2 - p₁.2) - (p.2 - p₁.2) * (p₂.1 - p₁.1)) / segmentLen p₁ p₂

theorem segmentH_def (p₁ p₂ : ℝ × ℝ) :
    segmentH p₁ p₂ = fun p ↦
      ((p.1 - p₁.1) * (p₂.2 - p₁.2) - (p.2 - p₁.2) * (p₂.1 - p₁.1)) / segmentLen p₁ p₂ := by rfl

@[simp, grind =]
theorem segmentH_apply (p₁ p₂ p : ℝ × ℝ) :
    segmentH p₁ p₂ p =
      ((p.1 - p₁.1) * (p₂.2 - p₁.2) - (p.2 - p₁.2) * (p₂.1 - p₁.1)) / segmentLen p₁ p₂ := by rfl

/-- Trimming disk function $t(p) = L^{-1}((L/2)^2 - \|p - p_c\|_2^2)$ for the planar segment
between $p_1$ and $p_2$. -/
@[nolint defsWithUnderscore]
noncomputable def segmentT (p₁ p₂ p : ℝ × ℝ) : ℝ :=
  ((segmentLen p₁ p₂ / 2) ^ 2 -
      ((p.1 - (p₁.1 + p₂.1) / 2) ^ 2 + (p.2 - (p₁.2 + p₂.2) / 2) ^ 2)) / segmentLen p₁ p₂

theorem segmentT_def (p₁ p₂ : ℝ × ℝ) :
    segmentT p₁ p₂ = fun p ↦
      ((segmentLen p₁ p₂ / 2) ^ 2 -
          ((p.1 - (p₁.1 + p₂.1) / 2) ^ 2 + (p.2 - (p₁.2 + p₂.2) / 2) ^ 2)) /
        segmentLen p₁ p₂ := by rfl

@[simp, grind =]
theorem segmentT_apply (p₁ p₂ p : ℝ × ℝ) :
    segmentT p₁ p₂ p =
      ((segmentLen p₁ p₂ / 2) ^ 2 -
          ((p.1 - (p₁.1 + p₂.1) / 2) ^ 2 + (p.2 - (p₁.2 + p₂.2) / 2) ^ 2)) /
        segmentLen p₁ p₂ := by rfl

/-- Auxiliary radical $\varphi(p) = \sqrt{t(p)^2 + h(p)^4}$ in Rvachev's segment approximate
distance function. -/
@[nolint defsWithUnderscore]
noncomputable def segmentPhi (p₁ p₂ p : ℝ × ℝ) : ℝ :=
  Real.sqrt (segmentT p₁ p₂ p ^ 2 + segmentH p₁ p₂ p ^ 4)

theorem segmentPhi_def (p₁ p₂ : ℝ × ℝ) :
    segmentPhi p₁ p₂ = fun p ↦ Real.sqrt (segmentT p₁ p₂ p ^ 2 + segmentH p₁ p₂ p ^ 4) := by rfl

@[simp, grind =]
theorem segmentPhi_apply (p₁ p₂ p : ℝ × ℝ) :
    segmentPhi p₁ p₂ p = Real.sqrt (segmentT p₁ p₂ p ^ 2 + segmentH p₁ p₂ p ^ 4) := by rfl

/-- Rvachev approximate distance function $\beta(p) = \sqrt{h(p)^2 + ((\varphi(p) - t(p))/2)^2}$
to the line segment joining $p_1$ and $p_2$. -/
@[nolint defsWithUnderscore]
noncomputable def segmentADF (p₁ p₂ p : ℝ × ℝ) : ℝ :=
  Real.sqrt (segmentH p₁ p₂ p ^ 2 + ((segmentPhi p₁ p₂ p - segmentT p₁ p₂ p) / 2) ^ 2)

theorem segmentADF_def (p₁ p₂ : ℝ × ℝ) :
    segmentADF p₁ p₂ = fun p ↦
      Real.sqrt (segmentH p₁ p₂ p ^ 2 + ((segmentPhi p₁ p₂ p - segmentT p₁ p₂ p) / 2) ^ 2) := by
  rfl

@[simp, grind =]
theorem segmentADF_apply (p₁ p₂ p : ℝ × ℝ) :
    segmentADF p₁ p₂ p =
      Real.sqrt (segmentH p₁ p₂ p ^ 2 + ((segmentPhi p₁ p₂ p - segmentT p₁ p₂ p) / 2) ^ 2) := by
  rfl

/-- Nonnegativity of Rvachev's line-segment approximate distance function. -/
theorem segmentADF_nonneg (p₁ p₂ p : ℝ × ℝ) : 0 ≤ segmentADF p₁ p₂ p := by
  rw [segmentADF_apply]; exact Real.sqrt_nonneg _

private lemma sq_sum_pos_of_ne {p₁ p₂ : ℝ × ℝ} (hne : p₁ ≠ p₂) :
    0 < (p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2 := by
  by_contra hle
  push Not at hle
  have h1 : p₁.1 - p₂.1 = 0 := by nlinarith [sq_nonneg (p₁.1 - p₂.1), sq_nonneg (p₁.2 - p₂.2)]
  have h2 : p₁.2 - p₂.2 = 0 := by nlinarith [sq_nonneg (p₁.1 - p₂.1), sq_nonneg (p₁.2 - p₂.2)]
  exact hne (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))

private lemma segmentLen_pos {p₁ p₂ : ℝ × ℝ} (hne : p₁ ≠ p₂) : 0 < segmentLen p₁ p₂ := by
  rw [segmentLen_apply]; exact Real.sqrt_pos.mpr (sq_sum_pos_of_ne hne)

/-- Symmetry of Rvachev's segment approximate distance function with respect to endpoint order. -/
theorem segmentADF_comm (p₁ p₂ p : ℝ × ℝ) : segmentADF p₁ p₂ p = segmentADF p₂ p₁ p := by
  have hlen : segmentLen p₁ p₂ = segmentLen p₂ p₁ := by
    simp only [segmentLen_apply]; congr 1; ring
  have hh : segmentH p₂ p₁ p = -segmentH p₁ p₂ p := by
    simp only [segmentH_apply, ← hlen]; ring
  have ht : segmentT p₂ p₁ p = segmentT p₁ p₂ p := by
    simp only [segmentT_apply, ← hlen]; congr 2; ring
  simp only [segmentADF_apply, segmentPhi_apply, hh, ht, neg_sq,
    Even.neg_pow (by decide : Even 4)]

/-- Continuity of Rvachev's segment approximate distance function on $\mathbb{R}^2$. -/
theorem continuous_segmentADF {p₁ p₂ : ℝ × ℝ} (_hne : p₁ ≠ p₂) :
    Continuous (segmentADF p₁ p₂) := by
  have hcH : Continuous (segmentH p₁ p₂) := by rw [segmentH_def]; fun_prop
  have hcT : Continuous (segmentT p₁ p₂) := by rw [segmentT_def]; fun_prop
  have hcPhi : Continuous (segmentPhi p₁ p₂) := by
    rw [segmentPhi_def]; exact Real.continuous_sqrt.comp ((hcT.pow 2).add (hcH.pow 4))
  rw [segmentADF_def]
  exact Real.continuous_sqrt.comp ((hcH.pow 2).add (((hcPhi.sub hcT).div_const 2).pow 2))

/-- Exact zero-locus characterization of Rvachev's line-segment approximate distance function:
for distinct endpoints $p_1 \ne p_2$, $\beta(p) = 0$ if and only if $p$ belongs to the closed
Euclidean segment `segment ℝ p₁ p₂`. -/
theorem segmentADF_eq_zero_iff {p₁ p₂ : ℝ × ℝ} (hne : p₁ ≠ p₂) (p : ℝ × ℝ) :
    segmentADF p₁ p₂ p = 0 ↔ p ∈ segment ℝ p₁ p₂ := by
  have hDpos : 0 < (p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2 := sq_sum_pos_of_ne hne
  have hLpos : 0 < segmentLen p₁ p₂ := segmentLen_pos hne
  have hLsq : segmentLen p₁ p₂ ^ 2 = (p₂.1 - p₁.1) ^ 2 + (p₂.2 - p₁.2) ^ 2 := by
    rw [segmentLen_apply, Real.sq_sqrt hDpos.le]; ring
  have hzero_iff : segmentADF p₁ p₂ p = 0 ↔ segmentH p₁ p₂ p = 0 ∧ 0 ≤ segmentT p₁ p₂ p := by
    rw [segmentADF_apply, Real.sqrt_eq_zero (by positivity)]
    constructor
    · intro hsum
      have hh : segmentH p₁ p₂ p = 0 := by
        nlinarith [sq_nonneg (segmentH p₁ p₂ p),
          sq_nonneg ((segmentPhi p₁ p₂ p - segmentT p₁ p₂ p) / 2)]
      have hsq : ((segmentPhi p₁ p₂ p - segmentT p₁ p₂ p) / 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (segmentH p₁ p₂ p)]
      have hdiff : segmentPhi p₁ p₂ p - segmentT p₁ p₂ p = 0 := by
        linarith [sq_eq_zero_iff.mp hsq]
      have hphi : segmentPhi p₁ p₂ p = |segmentT p₁ p₂ p| := by
        rw [segmentPhi_apply, hh, zero_pow (by decide), add_zero, Real.sqrt_sq_eq_abs]
      exact ⟨hh, abs_eq_self.mp (by linarith)⟩
    · rintro ⟨hh, ht⟩
      have hphi : segmentPhi p₁ p₂ p = segmentT p₁ p₂ p := by
        rw [segmentPhi_apply, hh, zero_pow (by decide), add_zero, Real.sqrt_sq ht]
      rw [hh, hphi]; ring
  rw [hzero_iff, segment_eq_image']
  constructor
  · rintro ⟨hh, ht⟩
    have hcross : (p.1 - p₁.1) * (p₂.2 - p₁.2) - (p.2 - p₁.2) * (p₂.1 - p₁.1) = 0 := by
      rw [segmentH_apply] at hh; exact (div_eq_zero_iff.mp hh).resolve_right hLpos.ne'
    have hdisk :
        0 ≤ (segmentLen p₁ p₂ / 2) ^ 2 -
          ((p.1 - (p₁.1 + p₂.1) / 2) ^ 2 + (p.2 - (p₁.2 + p₂.2) / 2) ^ 2) := by
      have hmul := mul_nonneg ht hLpos.le
      rwa [segmentT_apply, div_mul_cancel₀ _ hLpos.ne'] at hmul
    set D : ℝ := (p₂.1 - p₁.1) ^ 2 + (p₂.2 - p₁.2) ^ 2
    have hD : 0 < D := by
      have heq : D = (p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2 := by dsimp only [D]; ring
      linarith
    set θ : ℝ := ((p.1 - p₁.1) * (p₂.1 - p₁.1) + (p.2 - p₁.2) * (p₂.2 - p₁.2)) / D
    have hDθ : D * θ = (p.1 - p₁.1) * (p₂.1 - p₁.1) + (p.2 - p₁.2) * (p₂.2 - p₁.2) :=
      mul_div_cancel₀ _ hD.ne'
    have hx : p.1 = p₁.1 + θ * (p₂.1 - p₁.1) := by
      have hmul : D * (p.1 - p₁.1 - θ * (p₂.1 - p₁.1)) = 0 := by
        calc D * (p.1 - p₁.1 - θ * (p₂.1 - p₁.1))
          _ = D * (p.1 - p₁.1) - (D * θ) * (p₂.1 - p₁.1) := by ring
          _ = (p₂.2 - p₁.2) * ((p.1 - p₁.1) * (p₂.2 - p₁.2) -
                (p.2 - p₁.2) * (p₂.1 - p₁.1)) := by rw [hDθ]; dsimp only [D]; ring
          _ = 0 := by rw [hcross, mul_zero]
      linarith [(mul_eq_zero.mp hmul).resolve_left hD.ne']
    have hs : p.2 = p₁.2 + θ * (p₂.2 - p₁.2) := by
      have hmul : D * (p.2 - p₁.2 - θ * (p₂.2 - p₁.2)) = 0 := by
        calc D * (p.2 - p₁.2 - θ * (p₂.2 - p₁.2))
          _ = D * (p.2 - p₁.2) - (D * θ) * (p₂.2 - p₁.2) := by ring
          _ = -(p₂.1 - p₁.1) * ((p.1 - p₁.1) * (p₂.2 - p₁.2) -
                (p.2 - p₁.2) * (p₂.1 - p₁.1)) := by rw [hDθ]; dsimp only [D]; ring
          _ = 0 := by rw [hcross, mul_zero]
      linarith [(mul_eq_zero.mp hmul).resolve_left hD.ne']
    have hquad : 0 ≤ D * (θ * (1 - θ)) := by
      have hL4 : (segmentLen p₁ p₂ / 2) ^ 2 = D / 4 := by
        dsimp only [D]; linear_combination (1 / 4 : ℝ) * hLsq
      have hid :
          (segmentLen p₁ p₂ / 2) ^ 2 -
              ((p.1 - (p₁.1 + p₂.1) / 2) ^ 2 + (p.2 - (p₁.2 + p₂.2) / 2) ^ 2) =
            D * (θ * (1 - θ)) := by
        rw [hL4, hx, hs]; dsimp only [D]; ring
      linarith
    have hθ_prod : 0 ≤ θ * (1 - θ) := nonneg_of_mul_nonneg_right hquad hD
    have hθ0 : 0 ≤ θ := by by_contra hneg; push Not at hneg; nlinarith
    have hθ1 : θ ≤ 1 := by by_contra hgt; push Not at hgt; nlinarith
    refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
    ext <;> dsimp <;> simp [hx, hs]
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hpt1 : (p₁ + θ • (p₂ - p₁)).1 = p₁.1 + θ * (p₂.1 - p₁.1) := rfl
    have hpt2 : (p₁ + θ • (p₂ - p₁)).2 = p₁.2 + θ * (p₂.2 - p₁.2) := rfl
    constructor
    · rw [segmentH_apply, hpt1, hpt2]
      have hnum :
          ((p₁.1 + θ * (p₂.1 - p₁.1) - p₁.1) * (p₂.2 - p₁.2) -
            (p₁.2 + θ * (p₂.2 - p₁.2) - p₁.2) * (p₂.1 - p₁.1)) = 0 := by ring
      rw [hnum, zero_div]
    · rw [segmentT_apply, hpt1, hpt2]
      refine div_nonneg ?_ hLpos.le
      have hid :
          (segmentLen p₁ p₂ / 2) ^ 2 -
              ((p₁.1 + θ * (p₂.1 - p₁.1) - (p₁.1 + p₂.1) / 2) ^ 2 +
                (p₁.2 + θ * (p₂.2 - p₁.2) - (p₁.2 + p₂.2) / 2) ^ 2) =
            ((p₂.1 - p₁.1) ^ 2 + (p₂.2 - p₁.2) ^ 2) * (θ * (1 - θ)) := by
        linear_combination (1 / 4 : ℝ) * hLsq
      rw [hid]
      exact mul_nonneg (by positivity) (mul_nonneg hθ0 (sub_nonneg.mpr hθ1))

/-- Four-factor order-$1$ R-equivalence combiner
$\beta(\beta_1, \beta_2, \beta_3, \beta_4) = (\beta_1^{-1} + \beta_2^{-1} + \beta_3^{-1} +
\beta_4^{-1})^{-1}$, extended by $0$ whenever any factor vanishes. -/
@[nolint defsWithUnderscore]
noncomputable def rEquiv4 (β₁ β₂ β₃ β₄ : ℝ) : ℝ :=
  if β₁ = 0 ∨ β₂ = 0 ∨ β₃ = 0 ∨ β₄ = 0 then 0 else (β₁⁻¹ + β₂⁻¹ + β₃⁻¹ + β₄⁻¹)⁻¹

theorem rEquiv4_def :
    rEquiv4 = fun β₁ β₂ β₃ β₄ : ℝ ↦
      if β₁ = 0 ∨ β₂ = 0 ∨ β₃ = 0 ∨ β₄ = 0 then 0 else (β₁⁻¹ + β₂⁻¹ + β₃⁻¹ + β₄⁻¹)⁻¹ := by rfl

@[simp, grind =]
theorem rEquiv4_apply (β₁ β₂ β₃ β₄ : ℝ) :
    rEquiv4 β₁ β₂ β₃ β₄ =
      if β₁ = 0 ∨ β₂ = 0 ∨ β₃ = 0 ∨ β₄ = 0 then 0 else (β₁⁻¹ + β₂⁻¹ + β₃⁻¹ + β₄⁻¹)⁻¹ := by rfl

/-- Equivalence of `rEquiv4` with the rationalized symmetric formula
$\beta_1\beta_2\beta_3\beta_4 / (\beta_2\beta_3\beta_4 + \beta_1\beta_3\beta_4 +
\beta_1\beta_2\beta_4 + \beta_1\beta_2\beta_3)$ for nonnegative inputs. -/
theorem rEquiv4_eq_mul_div {β₁ β₂ β₃ β₄ : ℝ} (h₁ : 0 ≤ β₁) (h₂ : 0 ≤ β₂) (h₃ : 0 ≤ β₃)
    (h₄ : 0 ≤ β₄) :
    rEquiv4 β₁ β₂ β₃ β₄ =
      (β₁ * β₂ * β₃ * β₄) /
        (β₂ * β₃ * β₄ + β₁ * β₃ * β₄ + β₁ * β₂ * β₄ + β₁ * β₂ * β₃) := by
  rw [rEquiv4_apply]
  split_ifs with hz
  · rcases hz with rfl | rfl | rfl | rfl <;> simp
  · push Not at hz
    rcases hz with ⟨hne1, hne2, hne3, hne4⟩
    have hp1 : 0 < β₁ := lt_of_le_of_ne h₁ hne1.symm
    have hp2 : 0 < β₂ := lt_of_le_of_ne h₂ hne2.symm
    have hp3 : 0 < β₃ := lt_of_le_of_ne h₃ hne3.symm
    have hp4 : 0 < β₄ := lt_of_le_of_ne h₄ hne4.symm
    have hden : 0 < β₂ * β₃ * β₄ + β₁ * β₃ * β₄ + β₁ * β₂ * β₄ + β₁ * β₂ * β₃ := by positivity
    field_simp [hne1, hne2, hne3, hne4, hden.ne']

/-- Nonnegativity and componentwise upper bounds $0 \le \mathrm{rEquiv4}(\beta_1,\dots,\beta_4)
\le \beta_i$ for nonnegative inputs. -/
theorem rEquiv4_bounds {β₁ β₂ β₃ β₄ : ℝ} (h₁ : 0 ≤ β₁) (h₂ : 0 ≤ β₂) (h₃ : 0 ≤ β₃)
    (h₄ : 0 ≤ β₄) :
    0 ≤ rEquiv4 β₁ β₂ β₃ β₄ ∧
      rEquiv4 β₁ β₂ β₃ β₄ ≤ β₁ ∧
      rEquiv4 β₁ β₂ β₃ β₄ ≤ β₂ ∧
      rEquiv4 β₁ β₂ β₃ β₄ ≤ β₃ ∧
      rEquiv4 β₁ β₂ β₃ β₄ ≤ β₄ := by
  rw [rEquiv4_apply]
  split_ifs with hz
  · exact ⟨le_rfl, h₁, h₂, h₃, h₄⟩
  · push Not at hz
    rcases hz with ⟨hne1, hne2, hne3, hne4⟩
    have hi1 : 0 < β₁⁻¹ := inv_pos.mpr (lt_of_le_of_ne h₁ hne1.symm)
    have hi2 : 0 < β₂⁻¹ := inv_pos.mpr (lt_of_le_of_ne h₂ hne2.symm)
    have hi3 : 0 < β₃⁻¹ := inv_pos.mpr (lt_of_le_of_ne h₃ hne3.symm)
    have hi4 : 0 < β₄⁻¹ := inv_pos.mpr (lt_of_le_of_ne h₄ hne4.symm)
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
    · simpa using inv_anti₀ hi1 (by linarith : β₁⁻¹ ≤ β₁⁻¹ + β₂⁻¹ + β₃⁻¹ + β₄⁻¹)
    · simpa using inv_anti₀ hi2 (by linarith : β₂⁻¹ ≤ β₁⁻¹ + β₂⁻¹ + β₃⁻¹ + β₄⁻¹)
    · simpa using inv_anti₀ hi3 (by linarith : β₃⁻¹ ≤ β₁⁻¹ + β₂⁻¹ + β₃⁻¹ + β₄⁻¹)
    · simpa using inv_anti₀ hi4 (by linarith : β₄⁻¹ ≤ β₁⁻¹ + β₂⁻¹ + β₃⁻¹ + β₄⁻¹)

/-- Biswas–Shapiro rectangular approximate distance function $\alpha(x, s)$ on $[a, b]^2$ formed
from the four boundary segments via order-$1$ R-equivalence. -/
@[nolint defsWithUnderscore]
noncomputable def rectADF (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  rEquiv4
    (segmentADF (a, a) (b, a) p)
    (segmentADF (b, a) (b, b) p)
    (segmentADF (b, b) (a, b) p)
    (segmentADF (a, b) (a, a) p)

theorem rectADF_def (a b : ℝ) :
    rectADF a b = fun p ↦
      rEquiv4 (segmentADF (a, a) (b, a) p) (segmentADF (b, a) (b, b) p)
        (segmentADF (b, b) (a, b) p) (segmentADF (a, b) (a, a) p) := by rfl

@[simp, grind =]
theorem rectADF_apply (a b : ℝ) (p : ℝ × ℝ) :
    rectADF a b p =
      rEquiv4 (segmentADF (a, a) (b, a) p) (segmentADF (b, a) (b, b) p)
        (segmentADF (b, b) (a, b) p) (segmentADF (a, b) (a, a) p) := by rfl

/-- Nonnegativity of `rectADF a b` on all of $\mathbb{R}^2$. -/
theorem rectADF_nonneg (a b : ℝ) (p : ℝ × ℝ) : 0 ≤ rectADF a b p := by
  rw [rectADF_apply]
  exact (rEquiv4_bounds (segmentADF_nonneg _ _ _) (segmentADF_nonneg _ _ _)
    (segmentADF_nonneg _ _ _) (segmentADF_nonneg _ _ _)).1

/-- Rationalized product-over-sum formula for `rectADF a b`. -/
theorem rectADF_eq_mul_div (a b : ℝ) (p : ℝ × ℝ) :
    rectADF a b p =
      (segmentADF (a, a) (b, a) p * segmentADF (b, a) (b, b) p *
          segmentADF (b, b) (a, b) p * segmentADF (a, b) (a, a) p) /
        (segmentADF (b, a) (b, b) p * segmentADF (b, b) (a, b) p * segmentADF (a, b) (a, a) p +
          segmentADF (a, a) (b, a) p * segmentADF (b, b) (a, b) p * segmentADF (a, b) (a, a) p +
          segmentADF (a, a) (b, a) p * segmentADF (b, a) (b, b) p * segmentADF (a, b) (a, a) p +
          segmentADF (a, a) (b, a) p * segmentADF (b, a) (b, b) p * segmentADF (b, b) (a, b) p) :=
  (rectADF_apply a b p).trans <|
    rEquiv4_eq_mul_div (segmentADF_nonneg _ _ _) (segmentADF_nonneg _ _ _)
      (segmentADF_nonneg _ _ _) (segmentADF_nonneg _ _ _)

/-- Continuity of the rectangular approximate distance function `rectADF a b` across all of
$\mathbb{R}^2$, including edges and corners of $[a, b]^2$. -/
theorem continuous_rectADF {a b : ℝ} (hab : a < b) : Continuous (rectADF a b) := by
  have hc1 := continuous_segmentADF (p₁ := (a, a)) (p₂ := (b, a)) fun h ↦ hab.ne (Prod.mk.inj h).1
  have hc2 := continuous_segmentADF (p₁ := (b, a)) (p₂ := (b, b)) fun h ↦ hab.ne (Prod.mk.inj h).2
  have hc3 :=
    continuous_segmentADF (p₁ := (b, b)) (p₂ := (a, b)) fun h ↦ hab.ne' (Prod.mk.inj h).1
  have hc4 :=
    continuous_segmentADF (p₁ := (a, b)) (p₂ := (a, a)) fun h ↦ hab.ne' (Prod.mk.inj h).2
  rw [continuous_iff_continuousAt]
  intro p₀
  have hbnd (p : ℝ × ℝ) :=
    rEquiv4_bounds (segmentADF_nonneg (a, a) (b, a) p) (segmentADF_nonneg (b, a) (b, b) p)
      (segmentADF_nonneg (b, b) (a, b) p) (segmentADF_nonneg (a, b) (a, a) p)
  by_cases hz :
      segmentADF (a, a) (b, a) p₀ = 0 ∨ segmentADF (b, a) (b, b) p₀ = 0 ∨
        segmentADF (b, b) (a, b) p₀ = 0 ∨ segmentADF (a, b) (a, a) p₀ = 0
  · have hp₀ : rectADF a b p₀ = 0 := by rw [rectADF_apply, rEquiv4_apply]; split_ifs; rfl
    rw [ContinuousAt, hp₀]
    rcases hz with hz1 | hz2 | hz3 | hz4
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hz1 ▸ hc1.continuousAt.tendsto) (rectADF_nonneg a b) fun p ↦
          (rectADF_apply a b p).le.trans (hbnd p).2.1
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hz2 ▸ hc2.continuousAt.tendsto) (rectADF_nonneg a b) fun p ↦
          (rectADF_apply a b p).le.trans (hbnd p).2.2.1
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hz3 ▸ hc3.continuousAt.tendsto) (rectADF_nonneg a b) fun p ↦
          (rectADF_apply a b p).le.trans (hbnd p).2.2.2.1
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hz4 ▸ hc4.continuousAt.tendsto) (rectADF_nonneg a b) fun p ↦
          (rectADF_apply a b p).le.trans (hbnd p).2.2.2.2
  · push Not at hz
    rcases hz with ⟨hne1, hne2, hne3, hne4⟩
    have hp1 : 0 < segmentADF (a, a) (b, a) p₀ :=
      lt_of_le_of_ne (segmentADF_nonneg _ _ _) hne1.symm
    have hp2 : 0 < segmentADF (b, a) (b, b) p₀ :=
      lt_of_le_of_ne (segmentADF_nonneg _ _ _) hne2.symm
    have hp3 : 0 < segmentADF (b, b) (a, b) p₀ :=
      lt_of_le_of_ne (segmentADF_nonneg _ _ _) hne3.symm
    have hp4 : 0 < segmentADF (a, b) (a, a) p₀ :=
      lt_of_le_of_ne (segmentADF_nonneg _ _ _) hne4.symm
    have hsum_ne :
        (segmentADF (a, a) (b, a) p₀)⁻¹ + (segmentADF (b, a) (b, b) p₀)⁻¹ +
          (segmentADF (b, b) (a, b) p₀)⁻¹ + (segmentADF (a, b) (a, a) p₀)⁻¹ ≠ 0 := by positivity
    have hcont_inv :
        ContinuousAt
          (fun p ↦
            ((segmentADF (a, a) (b, a) p)⁻¹ + (segmentADF (b, a) (b, b) p)⁻¹ +
              (segmentADF (b, b) (a, b) p)⁻¹ + (segmentADF (a, b) (a, a) p)⁻¹)⁻¹) p₀ :=
      ContinuousAt.inv₀
        ((((hc1.continuousAt.inv₀ hne1).add (hc2.continuousAt.inv₀ hne2)).add
          (hc3.continuousAt.inv₀ hne3)).add (hc4.continuousAt.inv₀ hne4))
        hsum_ne
    refine hcont_inv.congr ?_
    filter_upwards [hc1.continuousAt.eventually_ne hne1, hc2.continuousAt.eventually_ne hne2,
      hc3.continuousAt.eventually_ne hne3, hc4.continuousAt.eventually_ne hne4] with p h1 h2 h3 h4
    rw [rectADF_apply, rEquiv4_apply]
    split_ifs with hp
    · rcases hp with hp | hp | hp | hp
      · exact absurd hp h1
      · exact absurd hp h2
      · exact absurd hp h3
      · exact absurd hp h4
    · rfl

private lemma rectADF_eq_zero_iff_mem_edges {a b : ℝ} (hab : a < b) (p : ℝ × ℝ) :
    rectADF a b p = 0 ↔
      p ∈ segment ℝ (a, a) (b, a) ∨
      p ∈ segment ℝ (b, a) (b, b) ∨
      p ∈ segment ℝ (b, b) (a, b) ∨
      p ∈ segment ℝ (a, b) (a, a) := by
  have h1ne : ((a, a) : ℝ × ℝ) ≠ (b, a) := fun h ↦ hab.ne (Prod.mk.inj h).1
  have h2ne : ((b, a) : ℝ × ℝ) ≠ (b, b) := fun h ↦ hab.ne (Prod.mk.inj h).2
  have h3ne : ((b, b) : ℝ × ℝ) ≠ (a, b) := fun h ↦ hab.ne' (Prod.mk.inj h).1
  have h4ne : ((a, b) : ℝ × ℝ) ≠ (a, a) := fun h ↦ hab.ne' (Prod.mk.inj h).2
  rw [rectADF_apply, rEquiv4_apply]
  split_ifs with hz
  · simp only [true_iff]
    rcases hz with h1 | h2 | h3 | h4
    · exact Or.inl ((segmentADF_eq_zero_iff h1ne p).mp h1)
    · exact Or.inr (Or.inl ((segmentADF_eq_zero_iff h2ne p).mp h2))
    · exact Or.inr (Or.inr (Or.inl ((segmentADF_eq_zero_iff h3ne p).mp h3)))
    · exact Or.inr (Or.inr (Or.inr ((segmentADF_eq_zero_iff h4ne p).mp h4)))
  · push Not at hz
    rcases hz with ⟨hne1, hne2, hne3, hne4⟩
    have hp1 : 0 < segmentADF (a, a) (b, a) p :=
      lt_of_le_of_ne (segmentADF_nonneg _ _ _) hne1.symm
    have hp2 : 0 < segmentADF (b, a) (b, b) p :=
      lt_of_le_of_ne (segmentADF_nonneg _ _ _) hne2.symm
    have hp3 : 0 < segmentADF (b, b) (a, b) p :=
      lt_of_le_of_ne (segmentADF_nonneg _ _ _) hne3.symm
    have hp4 : 0 < segmentADF (a, b) (a, a) p :=
      lt_of_le_of_ne (segmentADF_nonneg _ _ _) hne4.symm
    have hpos :
        0 < ((segmentADF (a, a) (b, a) p)⁻¹ + (segmentADF (b, a) (b, b) p)⁻¹ +
          (segmentADF (b, b) (a, b) p)⁻¹ + (segmentADF (a, b) (a, a) p)⁻¹)⁻¹ := by positivity
    refine iff_of_false hpos.ne' ?_
    rintro (hm1 | hm2 | hm3 | hm4)
    · exact hne1 ((segmentADF_eq_zero_iff h1ne p).mpr hm1)
    · exact hne2 ((segmentADF_eq_zero_iff h2ne p).mpr hm2)
    · exact hne3 ((segmentADF_eq_zero_iff h3ne p).mpr hm3)
    · exact hne4 ((segmentADF_eq_zero_iff h4ne p).mpr hm4)

/-- Strict interior positivity: for $a < b$ and $(x, s) \in (a, b) \times (a, b)$,
`0 < rectADF a b (x, s)`. -/
theorem rectADF_pos_of_mem_Ioo {a b x s : ℝ} (hab : a < b)
    (hp : (x, s) ∈ Set.Ioo a b ×ˢ Set.Ioo a b) :
    0 < rectADF a b (x, s) := by
  rcases hp with ⟨⟨hax, hxb⟩, ⟨has, hsb⟩⟩
  refine lt_of_le_of_ne (rectADF_nonneg a b (x, s)) ?_
  intro hz
  rw [eq_comm, rectADF_eq_zero_iff_mem_edges hab] at hz
  rcases hz with hm | hm | hm | hm
  · rcases segment_eq_image' ℝ (a, a) (b, a) ▸ hm with ⟨θ, _, heq⟩
    exact has.ne' (by dsimp at heq; simpa [smul_eq_mul] using (Prod.mk.inj heq).2.symm)
  · rcases segment_eq_image' ℝ (b, a) (b, b) ▸ hm with ⟨θ, _, heq⟩
    exact hxb.ne (by dsimp at heq; simpa [smul_eq_mul] using (Prod.mk.inj heq).1.symm)
  · rcases segment_eq_image' ℝ (b, b) (a, b) ▸ hm with ⟨θ, _, heq⟩
    exact hsb.ne (by dsimp at heq; simpa [smul_eq_mul] using (Prod.mk.inj heq).2.symm)
  · rcases segment_eq_image' ℝ (a, b) (a, a) ▸ hm with ⟨θ, _, heq⟩
    exact hax.ne' (by dsimp at heq; simpa [smul_eq_mul] using (Prod.mk.inj heq).1.symm)

/-- Exact vanishing of `rectADF a b` on the left boundary $\{a\} \times [a, b]$. -/
theorem rectADF_left_eq_zero {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Icc a b) :
    rectADF a b (a, s) = 0 := by
  rw [rectADF_eq_zero_iff_mem_edges hab]
  refine Or.inr (Or.inr (Or.inr ?_))
  rw [segment_symm, segment_eq_image']
  refine ⟨(s - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hs.2 a)⟩, ?_⟩
  ext
  · dsimp; simp
  · dsimp; simp only [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; ring

/-- Exact vanishing of `rectADF a b` on the right boundary $\{b\} \times [a, b]$. -/
theorem rectADF_right_eq_zero {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Icc a b) :
    rectADF a b (b, s) = 0 := by
  rw [rectADF_eq_zero_iff_mem_edges hab]
  refine Or.inr (Or.inl ?_)
  rw [segment_eq_image']
  refine ⟨(s - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hs.2 a)⟩, ?_⟩
  ext
  · dsimp; simp
  · dsimp; simp only [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; ring

/-- Exact vanishing of `rectADF a b` on the bottom boundary $[a, b] \times \{a\}$. -/
theorem rectADF_bottom_eq_zero {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    rectADF a b (x, a) = 0 := by
  rw [rectADF_eq_zero_iff_mem_edges hab]
  refine Or.inl ?_
  rw [segment_eq_image']
  refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 a)⟩, ?_⟩
  ext
  · dsimp; simp only [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; ring
  · dsimp; simp

/-- Exact vanishing of `rectADF a b` on the top boundary $[a, b] \times \{b\}$. -/
theorem rectADF_top_eq_zero {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    rectADF a b (x, b) = 0 := by
  rw [rectADF_eq_zero_iff_mem_edges hab]
  refine Or.inr (Or.inr (Or.inl ?_))
  rw [segment_symm, segment_eq_image']
  refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 a)⟩, ?_⟩
  ext
  · dsimp; simp only [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; ring
  · dsimp; simp

/-- Dirichlet-enforced empirical Green's function ansatz
$g(x, s) = \alpha(x, s)\,\mathcal{N}_G(x, s)$ on $[a, b]^2$. -/
@[nolint defsWithUnderscore]
noncomputable def dirichletGreenAnsatz (a b : ℝ) (N_G : ℝ → ℝ → ℝ) (x s : ℝ) : ℝ :=
  rectADF a b (x, s) * N_G x s

theorem dirichletGreenAnsatz_def (a b : ℝ) (N_G : ℝ → ℝ → ℝ) :
    dirichletGreenAnsatz a b N_G = fun x s ↦ rectADF a b (x, s) * N_G x s := by rfl

@[simp, grind =]
theorem dirichletGreenAnsatz_apply (a b : ℝ) (N_G : ℝ → ℝ → ℝ) (x s : ℝ) :
    dirichletGreenAnsatz a b N_G x s = rectADF a b (x, s) * N_G x s := by rfl

/-- For every bivariate function `N_G`, the product ansatz
`g x s = rectADF a b (x, s) * N_G x s` automatically satisfies homogeneous Dirichlet boundary
conditions on all four sides of $[a, b]^2$. -/
theorem dirichletGreenAnsatz_boundary_zero {a b x s : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) (N_G : ℝ → ℝ → ℝ) :
    dirichletGreenAnsatz a b N_G a s = 0 ∧
      dirichletGreenAnsatz a b N_G b s = 0 ∧
      dirichletGreenAnsatz a b N_G x a = 0 ∧
      dirichletGreenAnsatz a b N_G x b = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [dirichletGreenAnsatz_apply, rectADF_left_eq_zero hab hs,
      rectADF_right_eq_zero hab hs, rectADF_bottom_eq_zero hab hx,
      rectADF_top_eq_zero hab hx, zero_mul]

/-! ### Chebyshev second-kind nodes and Lagrange interpolation -/

/-- Chebyshev points of the second kind $x_i = \cos(i\pi / N)$ for $0 \le i \le N$. -/
@[nolint defsWithUnderscore]
noncomputable def chebyshevNode (N i : ℕ) : ℝ :=
  Real.cos ((i : ℝ) * Real.pi / (N : ℝ))

theorem chebyshevNode_def (N : ℕ) :
    chebyshevNode N = fun i : ℕ ↦ Real.cos ((i : ℝ) * Real.pi / (N : ℝ)) := by rfl

@[simp, grind =]
theorem chebyshevNode_apply (N i : ℕ) :
    chebyshevNode N i = Real.cos ((i : ℝ) * Real.pi / (N : ℝ)) := by rfl

/-- Every Chebyshev point of the second kind lies in $[-1, 1]$. -/
theorem chebyshevNode_mem_Icc (N i : ℕ) : chebyshevNode N i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [chebyshevNode_apply]; exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem chebyshevNode_zero (N : ℕ) : chebyshevNode N 0 = 1 := by simp [chebyshevNode_apply]

/-- At $i = N \ge 1$, the Chebyshev second-kind node equals $-1$. -/
theorem chebyshevNode_self {N : ℕ} (hN : 1 ≤ N) : chebyshevNode N N = -1 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chebyshevNode_apply, mul_div_cancel_left₀ _ hNr, Real.cos_pi]

/-- Strict antitonicity of `chebyshevNode N` on $\{0, \dots, N\}$ for $N \ge 1$. -/
theorem strictAntiOn_chebyshevNode {N : ℕ} (hN : 1 ≤ N) :
    StrictAntiOn (chebyshevNode N) (Set.Iic N) := by
  intro i hi j hj hij
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hi_mem : (i : ℝ) * Real.pi / N ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ hNr).mpr <|
      mul_comm Real.pi (N : ℝ) ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hi) Real.pi_pos.le⟩
  have hj_mem : (j : ℝ) * Real.pi / N ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ hNr).mpr <|
      mul_comm Real.pi (N : ℝ) ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hj) Real.pi_pos.le⟩
  have hlt : (i : ℝ) * Real.pi / N < (j : ℝ) * Real.pi / N :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos) hNr
  rw [chebyshevNode_apply, chebyshevNode_apply]
  exact Real.strictAntiOn_cos hi_mem hj_mem hlt

/-- Strict antitonicity of `i ↦ chebyshevNode N i` on `Fin (N + 1)` for $N \ge 1$. -/
theorem strictAnti_chebyshevNode_fin {N : ℕ} (hN : 1 ≤ N) :
    StrictAnti (fun i : Fin (N + 1) ↦ chebyshevNode N i) :=
  fun i j hij ↦ strictAntiOn_chebyshevNode hN (Nat.le_of_lt_succ i.isLt)
    (Nat.le_of_lt_succ j.isLt) hij

/-- Injectivity (`Set.InjOn`) of `chebyshevNode N` on $\{0, \dots, N\}$ for $N \ge 1$. -/
theorem injOn_chebyshevNode {N : ℕ} (hN : 1 ≤ N) :
    Set.InjOn (chebyshevNode N) (Set.Iic N) :=
  (strictAntiOn_chebyshevNode hN).injOn

/-- Exact evaluation of the Chebyshev-Lagrange polynomial interpolant at every node
`chebyshevNode N i` ($0 \le i \le N$, $N \ge 1$). -/
theorem eval_lagrange_interpolate_chebyshevNode {N : ℕ} (hN : 1 ≤ N)
    (r : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    Polynomial.eval (chebyshevNode N i)
      (Lagrange.interpolate Finset.univ (fun j : Fin (N + 1) ↦ chebyshevNode N j) r) = r i :=
  Lagrange.eval_interpolate_at_node r (strictAnti_chebyshevNode_fin hN).injective.injOn
    (Finset.mem_univ i)

/-! ### Hilbert-space Householder reflections -/

/-- Continuous linear Householder reflector $H_v(w) = w - 2 \langle v, w \rangle_{\mathbb{R}} v$
on a real inner product space $E$. -/
@[nolint defsWithUnderscore]
noncomputable def householderOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (2 : ℝ) • (innerSL ℝ v).smulRight v

theorem householderOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) :
    householderOp v =
      ContinuousLinearMap.id ℝ E - (2 : ℝ) • (innerSL ℝ v).smulRight v := by rfl

@[simp, grind =]
theorem householderOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) : householderOp v w = w - (2 * ⟪v, w⟫_ℝ) • v := by
  simp [householderOp_def, smul_smul]

/-- Symmetry (self-adjointness) $\langle H_v x, y \rangle_{\mathbb{R}} =
\langle x, H_v y \rangle_{\mathbb{R}}$ of the Householder operator. -/
theorem householderOp_selfAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v x y : E) : ⟪householderOp v x, y⟫_ℝ = ⟪x, householderOp v y⟫_ℝ := by
  simp only [householderOp_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm x v]; ring

/-- Involutive property $H_v(H_v(w)) = w$ when $\|v\| = 1$. -/
theorem householderOp_involutive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) (w : E) :
    householderOp v (householderOp v w) = w := by
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  simp only [householderOp_apply, inner_sub_right, real_inner_smul_right, hvv]
  rw [sub_sub, ← add_smul, show 2 * ⟪v, w⟫_ℝ + 2 * (⟪v, w⟫_ℝ - 2 * ⟪v, w⟫_ℝ * 1) = 0 by ring,
    zero_smul, sub_zero]

/-- Inner-product preservation $\langle H_v w_1, H_v w_2 \rangle_{\mathbb{R}} =
\langle w_1, w_2 \rangle_{\mathbb{R}}$ for $\|v\| = 1$. -/
theorem inner_householderOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) (w₁ w₂ : E) :
    ⟪householderOp v w₁, householderOp v w₂⟫_ℝ = ⟪w₁, w₂⟫_ℝ := by
  rw [householderOp_selfAdjoint, householderOp_involutive hv]

/-- Isometric property $\|H_v(w)\| = \|w\|$ for $\|v\| = 1$. -/
theorem norm_householderOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) (w : E) :
    ‖householderOp v w‖ = ‖w‖ := by
  have hsq : ‖householderOp v w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_householderOp hv, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (householderOp v w), norm_nonneg w]

/-- Exact equal-norm reflection: for $x, y \in E$ with $\|y\| = \|x\|$ and $x \ne y$, the
normalized difference $v = \|y - x\|^{-1}(y - x)$ has unit norm and satisfies $H_v(x) = y$. -/
theorem householderOp_unit_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hnorm : ‖y‖ = ‖x‖) (hxy : x ≠ y) :
    let v := ‖y - x‖⁻¹ • (y - x)
    ‖v‖ = 1 ∧ householderOp v x = y := by
  dsimp only
  have hn_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hv_norm : ‖‖y - x‖⁻¹ • (y - x)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_cancel₀ hn_pos.ne']
  refine ⟨hv_norm, ?_⟩
  rw [householderOp_apply, real_inner_smul_left, smul_smul]
  have hsq : ‖y - x‖ ^ 2 = -2 * ⟪y - x, x⟫_ℝ := by
    rw [norm_sub_sq_real, hnorm, inner_sub_left, real_inner_self_eq_norm_sq]; ring
  have hcoeff : 2 * (‖y - x‖⁻¹ * ⟪y - x, x⟫_ℝ) * ‖y - x‖⁻¹ = -1 := by
    field_simp [hn_pos.ne']; linarith
  rw [hcoeff, neg_one_smul, sub_neg_eq_add, add_sub_cancel]

/-- Quasimatrix column Householder reflection: for a unit basis function $\|e\| = 1$, sign
$s \in \{1, -1\}$, and $x \ne s \|x\| e$, setting $v = \|y - x\|^{-1}(y - x)$ with
$y = s \|x\| e$ yields $\|v\| = 1$ and $H_v(x) = s \|x\| e$. -/
theorem householderOp_column_reflection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e x : E} {s : ℝ} (he : ‖e‖ = 1) (hs : s = 1 ∨ s = -1)
    (hxy : x ≠ (s * ‖x‖) • e) :
    let y := (s * ‖x‖) • e
    let v := ‖y - x‖⁻¹ • (y - x)
    ‖v‖ = 1 ∧ householderOp v x = y := by
  apply householderOp_unit_sub_eq _ hxy
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  rw [norm_smul, Real.norm_eq_abs, abs_mul, habs, one_mul, abs_norm, he, mul_one]

/-- Non-cancellation sign choice $s_k = -\mathrm{sign}(\langle e, x \rangle_{\mathbb{R}}) \in
\{-1, 1\}$ for quasimatrix Householder triangularization. -/
@[nolint defsWithUnderscore]
noncomputable def householderSign {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e x : E) : ℝ :=
  if 0 ≤ ⟪e, x⟫_ℝ then -1 else 1

theorem householderSign_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    householderSign (E := E) = fun e x ↦ if 0 ≤ ⟪e, x⟫_ℝ then -1 else 1 := by rfl

@[simp, grind =]
theorem householderSign_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e x : E) : householderSign e x = if 0 ≤ ⟪e, x⟫_ℝ then -1 else 1 := by rfl

/-- For any nonzero $x \in E$ and unit vector $e$, the sign choice `householderSign e x`
satisfies $s \in \{1, -1\}$ and $\|s \|x\| e - x\|^2 \ge 2\|x\|^2 > 0$, guaranteeing
$x \ne (s \|x\|) \cdot e$ without catastrophic cancellation. -/
theorem norm_sq_householderSign_target_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e x : E} (he : ‖e‖ = 1) (hx : x ≠ 0) :
    (householderSign e x = 1 ∨ householderSign e x = -1) ∧
      2 * ‖x‖ ^ 2 ≤ ‖(householderSign e x * ‖x‖) • e - x‖ ^ 2 ∧
      x ≠ (householderSign e x * ‖x‖) • e := by
  have hsign : householderSign e x = 1 ∨ householderSign e x = -1 := by
    rw [householderSign_apply]; split_ifs <;> simp
  have habs : |householderSign e x| = 1 := by
    rcases hsign with h | h <;> rw [h] <;> simp
  have hynorm : ‖(householderSign e x * ‖x‖) • e‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, habs, one_mul, abs_norm, he, mul_one]
  have hinner_nonpos : ⟪(householderSign e x * ‖x‖) • e, x⟫_ℝ ≤ 0 := by
    rw [real_inner_smul_left, householderSign_apply]
    split_ifs with hge
    · nlinarith [norm_nonneg x]
    · push Not at hge; nlinarith [norm_nonneg x]
  have hge2 : 2 * ‖x‖ ^ 2 ≤ ‖(householderSign e x * ‖x‖) • e - x‖ ^ 2 := by
    rw [norm_sub_sq_real, hynorm]; linarith
  refine ⟨hsign, hge2, fun heq ↦ ?_⟩
  have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [← heq, sub_self, norm_zero, zero_pow two_ne_zero] at hge2
  linarith

/-! ### Bivariate singular value expansion from CDR and compact matrix SVD -/

/-- Rectangular right multiplication of an $m$-column quasimatrix by an $m \times n$ matrix,
producing an $n$-column quasimatrix. -/
@[nolint defsWithUnderscore]
noncomputable def quasimatrixMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (Φ : PiLp 2 (fun _ : Fin m ↦ E)) (A : Matrix (Fin m) (Fin n) ℝ) :
    PiLp 2 (fun _ : Fin n ↦ E) :=
  WithLp.toLp 2 (fun k ↦ ∑ j : Fin m, A j k • Φ j)

theorem quasimatrixMul_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (Φ : PiLp 2 (fun _ : Fin m ↦ E)) (A : Matrix (Fin m) (Fin n) ℝ) :
    quasimatrixMul Φ A = WithLp.toLp 2 (fun k ↦ ∑ j : Fin m, A j k • Φ j) := by rfl

@[simp, grind =]
theorem quasimatrixMul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (Φ : PiLp 2 (fun _ : Fin m ↦ E)) (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    quasimatrixMul Φ A k = ∑ j : Fin m, A j k • Φ j := by rfl

@[simp, grind =]
theorem quasimatrixMul_eq_rightMatMul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (Φ : PiLp 2 (fun _ : Fin K ↦ E)) (A : Matrix (Fin K) (Fin K) ℝ) :
    quasimatrixMul Φ A = rightMatMul Φ A := by
  ext k : 1
  rw [quasimatrixMul_apply, rightMatMul_apply]

/-- Associativity `(Φ A) B = Φ (A * B)` of rectangular quasimatrix-matrix multiplication. -/
theorem quasimatrixMul_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : ℕ} (Φ : PiLp 2 (fun _ : Fin m ↦ E)) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    quasimatrixMul (quasimatrixMul Φ A) B = quasimatrixMul Φ (A * B) := by
  ext k : 1
  simp only [quasimatrixMul_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul,
    mul_comm (B _ k)]
  exact Finset.sum_comm

/-- Gram outer product identity `(Φ A)^* (Φ A) = Aᵀ (Φ^* Φ) A` for rectangular right
multiplication. -/
theorem outerProd_quasimatrixMul_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ} (Φ : PiLp 2 (fun _ : Fin m ↦ E)) (A : Matrix (Fin m) (Fin n) ℝ) :
    outerProd (quasimatrixMul Φ A) (quasimatrixMul Φ A) = Aᵀ * outerProd Φ Φ * A := by
  ext i j
  simp only [outerProd_apply, quasimatrixMul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right multiplication of an orthonormal quasimatrix $\Phi \in S_m(E)$ by a matrix $U$ with
orthonormal columns ($U^\top U = I_r$) yields an orthonormal quasimatrix in $S_r(E)$. -/
theorem quasimatrixMul_mem_stiefelSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m r : ℕ} {Φ : PiLp 2 (fun _ : Fin m ↦ E)} (hΦ : Φ ∈ stiefelSet E m)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    quasimatrixMul Φ U ∈ stiefelSet E r := by
  rw [mem_stiefelSet_iff, outerProd_quasimatrixMul_self, mem_stiefelSet_iff.mp hΦ, Matrix.mul_one,
    hU]

/-- Left singular quasimatrix $\mathcal{U}_G = Q_C U_A$ constructed from an orthonormal
quasimatrix $Q_C$ and a compact matrix SVD $S$. -/
@[nolint defsWithUnderscore]
noncomputable def alg1Left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L r : ℕ} (Q_C : PiLp 2 (fun _ : Fin K ↦ E)) (S : Matrix.CompactSVD K L r) :
    PiLp 2 (fun _ : Fin r ↦ E) :=
  quasimatrixMul Q_C S.U

theorem alg1Left_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L r : ℕ} (Q_C : PiLp 2 (fun _ : Fin K ↦ E)) (S : Matrix.CompactSVD K L r) :
    alg1Left Q_C S = quasimatrixMul Q_C S.U := by rfl

@[simp, grind =]
theorem alg1Left_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L r : ℕ} (Q_C : PiLp 2 (fun _ : Fin K ↦ E)) (S : Matrix.CompactSVD K L r) (k : Fin r) :
    alg1Left Q_C S k = ∑ i : Fin K, S.U i k • Q_C i := by rfl

/-- Right singular quasimatrix $\mathcal{V}_G = Q_R V_A$ constructed from an orthonormal
quasimatrix $Q_R$ and a compact matrix SVD $S$. -/
@[nolint defsWithUnderscore]
noncomputable def alg1Right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L r : ℕ} (Q_R : PiLp 2 (fun _ : Fin L ↦ E)) (S : Matrix.CompactSVD K L r) :
    PiLp 2 (fun _ : Fin r ↦ E) :=
  quasimatrixMul Q_R S.V

theorem alg1Right_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L r : ℕ} (Q_R : PiLp 2 (fun _ : Fin L ↦ E)) (S : Matrix.CompactSVD K L r) :
    alg1Right Q_R S = quasimatrixMul Q_R S.V := by rfl

@[simp, grind =]
theorem alg1Right_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L r : ℕ} (Q_R : PiLp 2 (fun _ : Fin L ↦ E)) (S : Matrix.CompactSVD K L r) (k : Fin r) :
    alg1Right Q_R S k = ∑ j : Fin L, S.V j k • Q_R j := by rfl

/-- Singular value tuple $\sigma_G = S_A$ extracted from a compact matrix SVD $S$. -/
@[nolint defsWithUnderscore]
def alg1SingularValues {K L r : ℕ} (S : Matrix.CompactSVD K L r) : Fin r → ℝ :=
  S.s

theorem alg1SingularValues_def {K L r : ℕ} (S : Matrix.CompactSVD K L r) :
    alg1SingularValues S = S.s := by rfl

@[simp, grind =]
theorem alg1SingularValues_apply {K L r : ℕ} (S : Matrix.CompactSVD K L r) (k : Fin r) :
    alg1SingularValues S k = S.s k := by rfl

/-- Finite-rank Hilbert-space integral operator $f \mapsto \sum_{k, l} D_{kl} \langle R_l, f
\rangle_{\mathbb{R}} C_k$ associated with a CDR quasimatrix representation. -/
@[nolint defsWithUnderscore]
noncomputable def cdrIntegralOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L : ℕ} (C : PiLp 2 (fun _ : Fin K ↦ E)) (D : Matrix (Fin K) (Fin L) ℝ)
    (R : PiLp 2 (fun _ : Fin L ↦ E)) : E →L[ℝ] E :=
  ∑ k : Fin K, ∑ l : Fin L, D k l • (innerSL ℝ (R l)).smulRight (C k)

theorem cdrIntegralOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L : ℕ} (C : PiLp 2 (fun _ : Fin K ↦ E)) (D : Matrix (Fin K) (Fin L) ℝ)
    (R : PiLp 2 (fun _ : Fin L ↦ E)) :
    cdrIntegralOp C D R =
      ∑ k : Fin K, ∑ l : Fin L, D k l • (innerSL ℝ (R l)).smulRight (C k) := by rfl

@[simp, grind =]
theorem cdrIntegralOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L : ℕ} (C : PiLp 2 (fun _ : Fin K ↦ E)) (D : Matrix (Fin K) (Fin L) ℝ)
    (R : PiLp 2 (fun _ : Fin L ↦ E)) (f : E) :
    cdrIntegralOp C D R f = ∑ k : Fin K, ∑ l : Fin L, (D k l * ⟪R l, f⟫_ℝ) • C k := by
  simp [cdrIntegralOp_def, smul_smul]

/-- Finite-rank Hilbert-space singular value expansion operator
$f \mapsto \sum_{k=1}^r \sigma_k \langle V_k, f \rangle_{\mathbb{R}} U_k$. -/
@[nolint defsWithUnderscore]
noncomputable def sveIntegralOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} (U : PiLp 2 (fun _ : Fin r ↦ E)) (σ : Fin r → ℝ)
    (V : PiLp 2 (fun _ : Fin r ↦ E)) : E →L[ℝ] E :=
  ∑ k : Fin r, σ k • (innerSL ℝ (V k)).smulRight (U k)

theorem sveIntegralOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} (U : PiLp 2 (fun _ : Fin r ↦ E)) (σ : Fin r → ℝ)
    (V : PiLp 2 (fun _ : Fin r ↦ E)) :
    sveIntegralOp U σ V = ∑ k : Fin r, σ k • (innerSL ℝ (V k)).smulRight (U k) := by rfl

@[simp, grind =]
theorem sveIntegralOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} (U : PiLp 2 (fun _ : Fin r ↦ E)) (σ : Fin r → ℝ)
    (V : PiLp 2 (fun _ : Fin r ↦ E)) (f : E) :
    sveIntegralOp U σ V f = ∑ k : Fin r, (σ k * ⟪V k, f⟫_ℝ) • U k := by
  simp [sveIntegralOp_def, smul_smul]

/-- Orthonormality of left and right singular quasimatrices $\mathcal{U}_G, \mathcal{V}_G \in
S_r(E)$, nonnegativity of singular values $\sigma_G$, and squared Frobenius trace identity
$\sum_k \sigma_{G,k}^2 = \mathrm{tr}(A^\top A)$. -/
theorem alg1_stiefel_and_singularValues {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K L r : ℕ}
    {Q_C : PiLp 2 (fun _ : Fin K ↦ E)} {Q_R : PiLp 2 (fun _ : Fin L ↦ E)}
    (hQC : Q_C ∈ stiefelSet E K) (hQR : Q_R ∈ stiefelSet E L)
    {A : Matrix (Fin K) (Fin L) ℝ} {S : Matrix.CompactSVD K L r} (hS : S.IsCompactSVD A) :
    alg1Left Q_C S ∈ stiefelSet E r ∧
      alg1Right Q_R S ∈ stiefelSet E r ∧
      (∀ k : Fin r, 0 ≤ alg1SingularValues S k) ∧
      (∑ k : Fin r, alg1SingularValues S k ^ 2) = (Aᵀ * A).trace := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff S A).mp hS with ⟨hU, hV, hs, _⟩
  refine ⟨quasimatrixMul_mem_stiefelSet hQC hU, quasimatrixMul_mem_stiefelSet hQR hV,
    fun k ↦ ?_, ?_⟩
  · rw [alg1SingularValues_apply]; exact hs k
  · simp_rw [alg1SingularValues_apply]; exact hS.sum_sq_eq_trace_transpose_mul_self

/-- Decreasing order `Antitone` of the singular values $\sigma_G$ when $S$ is an ordered thin
SVD. -/
theorem alg1SingularValues_antitone {K L : ℕ} {A : Matrix (Fin K) (Fin L) ℝ}
    {S : Matrix.CompactSVD K L (min K L)} (hS : S.IsOrderedThinSVD A) :
    Antitone (alg1SingularValues S) := by
  rw [alg1SingularValues_def]
  exact ((Matrix.CompactSVD.isOrderedThinSVD_iff S A).mp hS).2

/-- Pointwise exactness of the bivariate singular value expansion reconstructed from QR
factorizations $C_k(y) = \sum_i (R_C)_{ik} Q_{C,i}(y)$, $R_l(x) = \sum_j (R_R)_{jl} Q_{R,j}(x)$
and compact SVD $R_C D R_R^\top = U_A S_A V_A^\top$. -/
theorem alg1_pointwise_kernel_eq {α β : Type*} {K L r : ℕ}
    (Q_C : Fin K → α → ℝ) (Q_R : Fin L → β → ℝ)
    (R_C : Matrix (Fin K) (Fin K) ℝ) (D : Matrix (Fin K) (Fin L) ℝ)
    (R_R : Matrix (Fin L) (Fin L) ℝ)
    (C : Fin K → α → ℝ) (R : Fin L → β → ℝ)
    (hC : ∀ k y, C k y = ∑ i : Fin K, R_C i k * Q_C i y)
    (hR : ∀ l x, R l x = ∑ j : Fin L, R_R j l * Q_R j x)
    {S : Matrix.CompactSVD K L r} (hS : S.IsCompactSVD (R_C * D * R_Rᵀ)) (x : β) (y : α) :
    (∑ m : Fin r,
        alg1SingularValues S m * (∑ i : Fin K, S.U i m * Q_C i y) *
          (∑ j : Fin L, S.V j m * Q_R j x)) =
      ∑ k : Fin K, ∑ l : Fin L, D k l * C k y * R l x := by
  have hA : R_C * D * R_Rᵀ = S.eval :=
    ((Matrix.CompactSVD.isCompactSVD_iff S (R_C * D * R_Rᵀ)).mp hS).2.2.2
  have hlhs :
      (∑ m : Fin r,
          alg1SingularValues S m * (∑ i : Fin K, S.U i m * Q_C i y) *
            (∑ j : Fin L, S.V j m * Q_R j x)) =
        ∑ i : Fin K, ∑ j : Fin L, S.eval i j * Q_C i y * Q_R j x := by
    calc ∑ m : Fin r, alg1SingularValues S m *
          (∑ i : Fin K, S.U i m * Q_C i y) * (∑ j : Fin L, S.V j m * Q_R j x)
      _ = ∑ m : Fin r, ∑ i : Fin K, ∑ j : Fin L,
            S.U i m * S.s m * S.V j m * Q_C i y * Q_R j x := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [alg1SingularValues_apply, mul_comm (S.s m), Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin K, ∑ m : Fin r, ∑ j : Fin L,
            S.U i m * S.s m * S.V j m * Q_C i y * Q_R j x := Finset.sum_comm
      _ = ∑ i : Fin K, ∑ j : Fin L, S.eval i j * Q_C i y * Q_R j x := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.CompactSVD.eval_apply, Finset.sum_mul, Finset.sum_mul]
  rw [hlhs, ← hA]
  symm
  calc ∑ k : Fin K, ∑ l : Fin L, D k l * C k y * R l x
    _ = ∑ k : Fin K, ∑ i : Fin K, ∑ l : Fin L, ∑ j : Fin L,
          R_C i k * D k l * R_R j l * Q_C i y * Q_R j x := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hstep :
            (∑ l : Fin L, D k l * C k y * R l x) =
              ∑ l : Fin L, ∑ i : Fin K, ∑ j : Fin L,
                R_C i k * D k l * R_R j l * Q_C i y * Q_R j x := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hC, hR, mul_comm (D k l), Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hstep, Finset.sum_comm]
    _ = ∑ i : Fin K, ∑ k : Fin K, ∑ j : Fin L, ∑ l : Fin L,
          R_C i k * D k l * R_R j l * Q_C i y * Q_R j x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ i : Fin K, ∑ j : Fin L, (R_C * D * R_Rᵀ) i j * Q_C i y * Q_R j x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hentry :
            (R_C * D * R_Rᵀ) i j * Q_C i y * Q_R j x =
              ∑ k : Fin K, ∑ l : Fin L, R_C i k * D k l * R_R j l * Q_C i y * Q_R j x := by
          rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.sum_mul,
            Finset.sum_mul]
        rw [hentry]

/-- Diagonal-pivot specialization (`D = Matrix.diagonal d`) of pointwise SVE kernel
exactness. -/
theorem alg1_pointwise_diag_kernel_eq {α β : Type*} {K r : ℕ}
    (Q_C : Fin K → α → ℝ) (Q_R : Fin K → β → ℝ)
    (R_C R_R : Matrix (Fin K) (Fin K) ℝ) (d : Fin K → ℝ)
    (C : Fin K → α → ℝ) (R : Fin K → β → ℝ)
    (hC : ∀ k y, C k y = ∑ i : Fin K, R_C i k * Q_C i y)
    (hR : ∀ l x, R l x = ∑ j : Fin K, R_R j l * Q_R j x)
    {S : Matrix.CompactSVD K K r}
    (hS : S.IsCompactSVD (R_C * Matrix.diagonal d * R_Rᵀ)) (x : β) (y : α) :
    (∑ m : Fin r,
        alg1SingularValues S m * (∑ i : Fin K, S.U i m * Q_C i y) *
          (∑ j : Fin K, S.V j m * Q_R j x)) =
      ∑ k : Fin K, d k * C k y * R k x := by
  rw [alg1_pointwise_kernel_eq Q_C Q_R R_C (Matrix.diagonal d) R_R C R hC hR hS]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; simp [Matrix.diagonal_apply_ne' _ hlk]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- Exact Hilbert-space integral-operator equality: for quasimatrix QR factorizations
$C = Q_C R_C$ and $R = Q_R R_R$ and compact SVD $R_C D R_R^\top = U_A S_A V_A^\top$, the SVE
integral operator of $(\mathcal{U}_G, \sigma_G, \mathcal{V}_G)$ equals the CDR integral operator
of $(C, D, R)$. -/
theorem alg1_integralOp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L r : ℕ}
    (Q_C : PiLp 2 (fun _ : Fin K ↦ E)) (Q_R : PiLp 2 (fun _ : Fin L ↦ E))
    (R_C : Matrix (Fin K) (Fin K) ℝ) (D : Matrix (Fin K) (Fin L) ℝ)
    (R_R : Matrix (Fin L) (Fin L) ℝ)
    {C : PiLp 2 (fun _ : Fin K ↦ E)} {R : PiLp 2 (fun _ : Fin L ↦ E)}
    (hC : C = rightMatMul Q_C R_C) (hR : R = rightMatMul Q_R R_R)
    {S : Matrix.CompactSVD K L r} (hS : S.IsCompactSVD (R_C * D * R_Rᵀ)) :
    sveIntegralOp (alg1Left Q_C S) (alg1SingularValues S) (alg1Right Q_R S) =
      cdrIntegralOp C D R := by
  ext f
  refine ext_inner_right ℝ fun g ↦ ?_
  have hlhs :
      ⟪sveIntegralOp (alg1Left Q_C S) (alg1SingularValues S) (alg1Right Q_R S) f, g⟫_ℝ =
        ∑ m : Fin r, alg1SingularValues S m *
          (∑ i : Fin K, S.U i m * ⟪Q_C i, g⟫_ℝ) *
          (∑ j : Fin L, S.V j m * ⟪Q_R j, f⟫_ℝ) := by
    simp only [sveIntegralOp_apply, alg1Left_apply, alg1Right_apply, sum_inner,
      real_inner_smul_left]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hrhs :
      ⟪cdrIntegralOp C D R f, g⟫_ℝ =
        ∑ k : Fin K, ∑ l : Fin L, D k l * ⟪C k, g⟫_ℝ * ⟪R l, f⟫_ℝ := by
    simp only [cdrIntegralOp_apply, sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hlhs, hrhs]
  exact alg1_pointwise_kernel_eq
    (fun i (_ : Unit) ↦ ⟪Q_C i, g⟫_ℝ) (fun j (_ : Unit) ↦ ⟪Q_R j, f⟫_ℝ)
    R_C D R_R (fun k (_ : Unit) ↦ ⟪C k, g⟫_ℝ) (fun l (_ : Unit) ↦ ⟪R l, f⟫_ℝ)
    (fun k _ ↦ by simp [hC, rightMatMul_apply, sum_inner, real_inner_smul_left])
    (fun l _ ↦ by simp [hR, rightMatMul_apply, sum_inner, real_inner_smul_left])
    hS () ()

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

/-- Almost-everywhere bivariate kernel reconstruction on $\Omega \times \Omega$ with respect to
the restricted product Lebesgue measure $(\mathrm{volume}|_\Omega) \times
(\mathrm{volume}|_\Omega)$. -/
theorem alg1_l2_kernel_ae_eq {Ω : Set ℝ} {K L r : ℕ}
    (Q_C : QuasimatrixSpace Ω K) (Q_R : QuasimatrixSpace Ω L)
    (R_C : Matrix (Fin K) (Fin K) ℝ) (D : Matrix (Fin K) (Fin L) ℝ)
    (R_R : Matrix (Fin L) (Fin L) ℝ)
    {C : QuasimatrixSpace Ω K} {R : QuasimatrixSpace Ω L}
    (hC : C = rightMatMul Q_C R_C) (hR : R = rightMatMul Q_R R_R)
    {S : Matrix.CompactSVD K L r} (hS : S.IsCompactSVD (R_C * D * R_Rᵀ)) :
    ∀ᵐ p : ℝ × ℝ ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)),
      (∑ m : Fin r, alg1SingularValues S m * alg1Left Q_C S m p.2 * alg1Right Q_R S m p.1) =
        ∑ k : Fin K, ∑ l : Fin L, D k l * C k p.2 * R l p.1 := by
  let μ := MeasureTheory.volume.restrict Ω
  have hU_ae : ∀ᵐ y ∂μ, ∀ m : Fin r, alg1Left Q_C S m y = ∑ i : Fin K, S.U i m * Q_C i y :=
    Filter.eventually_all.mpr fun m ↦ by
      rw [alg1Left_apply]
      exact lp_finset_sum_coeFn_ae (fun i ↦ S.U i m) (fun i ↦ Q_C i)
  have hV_ae : ∀ᵐ x ∂μ, ∀ m : Fin r, alg1Right Q_R S m x = ∑ j : Fin L, S.V j m * Q_R j x :=
    Filter.eventually_all.mpr fun m ↦ by
      rw [alg1Right_apply]
      exact lp_finset_sum_coeFn_ae (fun j ↦ S.V j m) (fun j ↦ Q_R j)
  have hC_ae : ∀ᵐ y ∂μ, ∀ k : Fin K, C k y = ∑ i : Fin K, R_C i k * Q_C i y :=
    Filter.eventually_all.mpr fun k ↦ by
      rw [hC, rightMatMul_apply]
      exact lp_finset_sum_coeFn_ae (fun i ↦ R_C i k) (fun i ↦ Q_C i)
  have hR_ae : ∀ᵐ x ∂μ, ∀ l : Fin L, R l x = ∑ j : Fin L, R_R j l * Q_R j x :=
    Filter.eventually_all.mpr fun l ↦ by
      rw [hR, rightMatMul_apply]
      exact lp_finset_sum_coeFn_ae (fun j ↦ R_R j l) (fun j ↦ Q_R j)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
      (hV_ae.and hR_ae),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
      (hU_ae.and hC_ae)] with p ⟨hVx, hRx⟩ ⟨hUy, hCy⟩
  simp only [hUy, hVx]
  exact alg1_pointwise_kernel_eq (fun i (_ : Unit) ↦ Q_C i p.2) (fun j (_ : Unit) ↦ Q_R j p.1)
    R_C D R_R (fun k (_ : Unit) ↦ C k p.2) (fun l (_ : Unit) ↦ R l p.1)
    (fun k _ ↦ hCy k) (fun l _ ↦ hRx l) hS () ()

/-- Squared $L^2(\Omega \times \Omega)$ Hilbert–Schmidt norm identity for any orthonormal
singular value expansion: if $U, V \in S_r(L^2(\Omega))$, then
$\int_{\Omega \times \Omega} (\sum_{k=1}^r \sigma_k U_k(y) V_k(x))^2\,d(x, y) =
\sum_{k=1}^r \sigma_k^2$. -/
theorem sve_l2_prod_norm_sq {Ω : Set ℝ} {r : ℕ}
    {U V : QuasimatrixSpace Ω r} (hU : U ∈ stiefelSet (L2Space Ω) r)
    (hV : V ∈ stiefelSet (L2Space Ω) r) (σ : Fin r → ℝ) :
    ∫ p : ℝ × ℝ, (∑ k : Fin r, σ k * U k p.2 * V k p.1) ^ 2
        ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)) =
      ∑ k : Fin r, σ k ^ 2 := by
  let μ := MeasureTheory.volume.restrict Ω
  have hsq : ∀ p : ℝ × ℝ,
      (∑ k : Fin r, σ k * U k p.2 * V k p.1) ^ 2 =
        ∑ j : Fin r, ∑ k : Fin r, (σ j * σ k) * ((V j p.1 * V k p.1) * (U j p.2 * U k p.2)) := by
    intro p
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hsq]
  have hint : ∀ j k : Fin r,
      Integrable (fun p : ℝ × ℝ ↦ (σ j * σ k) * ((V j p.1 * V k p.1) * (U j p.2 * U k p.2)))
        (μ.prod μ) := by
    intro j k
    have hiV : Integrable (fun x : ℝ ↦ V j x * V k x) μ := by
      simpa [mul_comm] using (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (V j) (V k))
    have hiU : Integrable (fun y : ℝ ↦ U j y * U k y) μ := by
      simpa [mul_comm] using (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (U j) (U k))
    exact (hiV.mul_prod hiU).const_mul (σ j * σ k)
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hint j k]
  calc ∑ j : Fin r, ∫ p : ℝ × ℝ,
        ∑ k : Fin r, (σ j * σ k) * ((V j p.1 * V k p.1) * (U j p.2 * U k p.2)) ∂(μ.prod μ)
      = ∑ j : Fin r, ∑ k : Fin r, (σ j * σ k) * (⟪V j, V k⟫_ℝ * ⟪U j, U k⟫_ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun k _ ↦ hint j k]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul,
            integral_prod_mul (fun x : ℝ ↦ V j x * V k x) (fun y : ℝ ↦ U j y * U k y)]
          have hVjVk : ∫ x : ℝ, V j x * V k x ∂μ = ⟪V j, V k⟫_ℝ := by
            rw [MeasureTheory.L2.inner_def]
            exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
          have hUjUk : ∫ y : ℝ, U j y * U k y ∂μ = ⟪U j, U k⟫_ℝ := by
            rw [MeasureTheory.L2.inner_def]
            exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [mul_comm])
          rw [hVjVk, hUjUk]
    _ = ∑ k : Fin r, σ k ^ 2 := by
          have hUorth := mem_stiefelSet_iff.mp hU
          have hVorth := mem_stiefelSet_iff.mp hV
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · have hUjj : ⟪U j, U j⟫_ℝ = 1 := by
              simpa [outerProd_apply] using congr_fun (congr_fun hUorth j) j
            have hVjj : ⟪V j, V j⟫_ℝ = 1 := by
              simpa [outerProd_apply] using congr_fun (congr_fun hVorth j) j
            rw [hVjj, hUjj]; ring
          · intro k _ hkj
            have hUjk : ⟪U j, U k⟫_ℝ = 0 := by
              simpa [outerProd_apply, hkj.symm] using congr_fun (congr_fun hUorth j) k
            rw [hUjk, mul_zero, mul_zero]
          · exact fun hj ↦ absurd (Finset.mem_univ j) hj

end Papers.arxiv_2501_18715
