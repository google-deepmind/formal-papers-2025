module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Daniela Lupu, Ion
   Necoara, "Coordinate projected gradient descent minimization and its application to
   orthogonal nonnegative matrix factorization", arXiv:2504.00770 (v1),
   https://arxiv.org/abs/2504.00770, DOI: https://doi.org/10.1109/CDC51059.2022.9992996.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.VariationalAnalysis.TwoSidedKL
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Problem Setting, KL Condition, and Cyclic CPGD Algorithm

Formalizes the composite nonconvex optimization model, block-coordinate assumptions,
Kurdyka--Łojasiewicz (KL) property, and cyclic Coordinate Projected Gradient Descent (CPGD)
algorithm from Sections I--III of Chorobura, Lupu, and Necoara (`arXiv:2504.00770v1`).

## Main declarations

- `Papers.arxiv_2504_00770.BlockVec`, `Papers.arxiv_2504_00770.blockInject`,
  `Papers.arxiv_2504_00770.blockProj`, `Papers.arxiv_2504_00770.BlockPermDecomp`.
- `Papers.arxiv_2504_00770.compositeObj`, `Papers.arxiv_2504_00770.Assumption1`,
  `Papers.arxiv_2504_00770.subdiffDist`, `Papers.arxiv_2504_00770.SatisfiesPaperKL`.
- `Papers.arxiv_2504_00770.adaptiveStepAlpha`, `Papers.arxiv_2504_00770.adaptiveStepHF`,
  `Papers.arxiv_2504_00770.cpgdBlockUpdate`, `Papers.arxiv_2504_00770.cpgdInnerState`,
  `Papers.arxiv_2504_00770.cpgdStep`, `Papers.arxiv_2504_00770.cpgdSeq`.

## Source correspondence (`RCD_matrix_fact_cdc22_vers2.tex`)

- Problem Eq. (1) (`RCD_matrix_fact_cdc22_vers2.tex:105`): `compositeObj`.
- Assumption 1, Eq. (2) (`RCD_matrix_fact_cdc22_vers2.tex:143-163`): `Assumption1`,
  `BlockPermDecomp`.
- Eq. (3) (`RCD_matrix_fact_cdc22_vers2.tex:179`): `subdiffDist`.
- Definition 1, Eq. (4) (`RCD_matrix_fact_cdc22_vers2.tex:189-200`): `SatisfiesPaperKL`.
- Algorithm 1, Eqs. (5)-(10) (`RCD_matrix_fact_cdc22_vers2.tex:212-278`): `adaptiveStepAlpha`,
  `adaptiveStepHF`, `cpgdBlockUpdate`, `cpgdInnerState`, `cpgdStep`, `cpgdSeq`, and projection
  equivalence lemmas.

## Formalization Notes

`Assumption1` requires `0 ≤ HPsi i` (`RCD_matrix_fact_cdc22_vers2.tex:152` writes `H_{ψ_i} > 0`,
while Section IV at `RCD_matrix_fact_cdc22_vers2.tex:452` sets `H_{ψ_1} = 0`); see
`README.md#formalization-notes` for all cross-module notes.
-/

public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace Papers.arxiv_2504_00770

/-! ### Block-Separable Hilbert Space and Column-Permutation Decomposition -/

section BlockStructure

variable {N : ℕ} (E : Fin N → Type*)
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Canonical `N`-block Hilbert space carrier `PiLp 2 E` for block-separable optimization. -/
abbrev BlockVec : Type _ := PiLp 2 E

/-- Orthogonal injection `U_i : E i →L[ℝ] BlockVec E` of the `i`-th coordinate block. -/
noncomputable def blockInject (i : Fin N) : E i →L[ℝ] BlockVec E :=
  LinearMap.mkContinuous
    { toFun := fun d ↦ PiLp.single 2 i d
      map_add' := fun d₁ d₂ ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      map_smul' := fun c d ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
    1 (fun d ↦ by simp)

/-- Orthogonal projection `U_i^T : BlockVec E →L[ℝ] E i` onto the `i`-th coordinate block. -/
noncomputable def blockProj (i : Fin N) : BlockVec E →L[ℝ] E i :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.ofLp i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by
      rw [one_mul]
      exact PiLp.norm_apply_le x i)

theorem blockInject_def (i : Fin N) (d : E i) :
    blockInject E i d = PiLp.single 2 i d := by rfl

theorem blockProj_def (i : Fin N) (x : BlockVec E) :
    blockProj E i x = x.ofLp i := by rfl

@[simp, grind =]
theorem blockInject_apply (i : Fin N) (d : E i) :
    blockInject E i d = PiLp.single 2 i d := by rfl

@[simp, grind =]
theorem blockProj_apply (i : Fin N) (x : BlockVec E) :
    blockProj E i x = x.ofLp i := by rfl

theorem blockProj_blockInject_same (i : Fin N) (d : E i) :
    blockProj E i (blockInject E i d) = d := by
  simp

theorem blockProj_blockInject_of_ne {i j : Fin N} (hij : j ≠ i) (d : E i) :
    blockProj E j (blockInject E i d) = 0 := by
  simp [hij]

theorem norm_blockInject (i : Fin N) (d : E i) :
    ‖blockInject E i d‖ = ‖d‖ := by
  simp

theorem inner_blockInject_left (i : Fin N) (d : E i) (y : BlockVec E) :
    ⟪blockInject E i d, y⟫_ℝ = ⟪d, blockProj E i y⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

theorem inner_blockInject_right (i : Fin N) (x : BlockVec E) (d : E i) :
    ⟪x, blockInject E i d⟫_ℝ = ⟪blockProj E i x, d⟫_ℝ := by
  rw [real_inner_comm, inner_blockInject_left, real_inner_comm]

theorem norm_sq_eq_sum_blocks (x : BlockVec E) :
    ‖x‖ ^ 2 = ∑ i : Fin N, ‖blockProj E i x‖ ^ 2 := by
  simpa only [blockProj_apply] using PiLp.norm_sq_eq_of_L2 E x

/-- Orthogonal block decomposition `U = [U_0, ..., U_{N-1}]` of `EuclideanSpace ℝ (Fin n)` into
`N` Euclidean subspaces of dimensions `blockDim i`, capturing column permutations of `I_n`. -/
structure BlockPermDecomp (n N : ℕ) where
  /-- Dimension `n_i` of each coordinate block. -/
  blockDim : Fin N → ℕ
  /-- Isometric block embeddings `U_i : ℝ^{n_i} →ₗᵢ[ℝ] ℝ^n`. -/
  embed : ∀ i : Fin N, EuclideanSpace ℝ (Fin (blockDim i)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)
  /-- Pairwise orthogonality of distinct block ranges `U_i^T U_j = 0` for `i ≠ j`. -/
  pairwise_orth : ∀ i j : Fin N, i ≠ j →
    ∀ (u : EuclideanSpace ℝ (Fin (blockDim i))) (v : EuclideanSpace ℝ (Fin (blockDim j))),
      ⟪embed i u, embed j v⟫_ℝ = 0
  /-- Spanning completeness: every `x ∈ ℝ^n` decomposes as `∑ i, U_i x^{(i)}`. -/
  span_univ : ∀ x : EuclideanSpace ℝ (Fin n),
    ∃ z : BlockVec (fun i ↦ EuclideanSpace ℝ (Fin (blockDim i))),
      (∑ i : Fin N, embed i (z.ofLp i)) = x

/-- Linear isometry equivalence `PiLp 2 (fun i ↦ ℝ^{n_i}) ≃ₗᵢ[ℝ] ℝ^n` induced by
`U = [U_0, ..., U_{N-1}]`. -/
noncomputable def BlockPermDecomp.linearIsometryEquiv {n N : ℕ} (U : BlockPermDecomp n N) :
    BlockVec (fun i ↦ EuclideanSpace ℝ (Fin (U.blockDim i))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun z ↦ ∑ i : Fin N, U.embed i (z.ofLp i)
      map_add' := fun z w ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by simp [Finset.smul_sum]
      norm_map' := fun z ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          PiLp.norm_sq_eq_of_L2 (fun i ↦ EuclideanSpace ℝ (Fin (U.blockDim i))) z,
          ← real_inner_self_eq_norm_sq, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_inner, Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq, (U.embed i).norm_map]
        · intro j _ hj; exact U.pairwise_orth j i hj _ _
        · intro hi; exact False.elim (hi (Finset.mem_univ i)) }
    U.span_univ

end BlockStructure

/-! ### Composite Objective, Standing Assumptions, and Kurdyka--Łojasiewicz Condition -/

section ObjectiveAndAssumptions

variable {N : ℕ} {E : Fin N → Type*}

/-- Extended-real composite objective `F(x) = f(x) + ψ(x) + φ(x)` of Eq. (1)
(`RCD_matrix_fact_cdc22_vers2.tex:105-108`), where `φ` is the extended-real indicator of
`Q = ∏_{i=1}^N Q_i`. -/
noncomputable def compositeObj
    (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i)) (x : BlockVec E) : EReal :=
  ((f x + ψ x : ℝ) : EReal) + Optimization.erealIndicator (Optimization.productSet Q) x

theorem compositeObj_def
    (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i)) (x : BlockVec E) :
    compositeObj f ψ Q x =
      ((f x + ψ x : ℝ) : EReal) + Optimization.erealIndicator (Optimization.productSet Q) x := by
  rfl

@[simp]
theorem compositeObj_of_mem
    {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    {x : BlockVec E} (hx : x ∈ Optimization.productSet Q) :
    compositeObj f ψ Q x = ((f x + ψ x : ℝ) : EReal) := by
  simp [compositeObj_def, hx]

@[simp]
theorem compositeObj_of_notMem
    {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    {x : BlockVec E} (hx : x ∉ Optimization.productSet Q) :
    compositeObj f ψ Q x = ⊤ := by
  simp [compositeObj_def, hx]

@[simp]
theorem compositeObj_ne_bot
    (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i)) (x : BlockVec E) :
    compositeObj f ψ Q x ≠ ⊥ := by
  by_cases hx : x ∈ Optimization.productSet Q <;> simp [hx]

theorem compositeObj_toReal_of_mem
    {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    {x : BlockVec E} (hx : x ∈ Optimization.productSet Q) :
    (compositeObj f ψ Q x).toReal = f x + ψ x := by
  rw [compositeObj_of_mem hx, EReal.toReal_coe]

/-- Effective domain of `compositeObj f ψ Q` coincides with `Optimization.productSet Q`. -/
theorem mem_dom_compositeObj_iff
    {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)} {x : BlockVec E} :
    (compositeObj f ψ Q x ≠ ⊥ ∧ compositeObj f ψ Q x ≠ ⊤) ↔ x ∈ Optimization.productSet Q := by
  by_cases hx : x ∈ Optimization.productSet Q <;> simp [hx]

/-- **Assumption 1** (`RCD_matrix_fact_cdc22_vers2.tex:143-163`) for Eq. (1):
- `A.1`: `f` is differentiable and `∇ f` is block coordinate-wise Lipschitz with constants
  `L_i(x^{\neq i}) ≥ 0`;
- `A.2`: `ψ` is `C^2` and there exist `p ≥ 1` and constants `H_{ψ_i} ≥ 0` bounding the block
  Hessian operator norm `‖U_i^T ∇^2 ψ(y) U_i‖ ≤ H_{ψ_i} ‖y‖^p`;
- `A.3`: each constraint set `Q_i ⊆ E_i` is nonempty, closed, and convex;
- `A.4`: a global minimizer exists on `Q = ∏_i Q_i`, so `F^* > -∞`. -/
structure Assumption1 [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i)) where
  /-- Block coordinate-wise Lipschitz constant `L_i(x^{\neq i})`. -/
  L : Fin N → BlockVec E → ℝ
  /-- `f` is Fréchet differentiable everywhere. -/
  f_diff : Differentiable ℝ f
  /-- Nonnegativity of `L_i(x^{\neq i})`. -/
  L_nonneg : ∀ i x, 0 ≤ L i x
  /-- `L_i` depends only on coordinates `j ≠ i`. -/
  L_indep_block : ∀ i x (h : E i), L i (x + blockInject E i h) = L i x
  /-- Block coordinate-wise Lipschitz gradient inequality Eq. (2)
  (`RCD_matrix_fact_cdc22_vers2.tex:147-151`). -/
  grad_f_block_lip : ∀ i x (h : E i),
    ‖blockProj E i (gradient f (x + blockInject E i h)) - blockProj E i (gradient f x)‖ ≤
      L i x * ‖h‖
  /-- `ψ` is twice continuously differentiable (`C^2`). -/
  psi_contDiff : ContDiff ℝ 2 ψ
  /-- Polynomial growth exponent `p ≥ 1` for the Hessian of `ψ`. -/
  p : ℕ
  /-- `p ≥ 1`. -/
  one_le_p : 1 ≤ p
  /-- Block Hessian constants `H_{ψ_i} ≥ 0`. -/
  HPsi : Fin N → ℝ
  /-- Nonnegativity of `H_{ψ_i}`. -/
  H_psi_nonneg : ∀ i, 0 ≤ HPsi i
  /-- Block Hessian operator-norm bound `‖U_i^T ∇^2 ψ(y) U_i‖ ≤ H_{ψ_i} ‖y‖^p`. -/
  hess_psi_bound : ∀ i (y : BlockVec E) (h : E i),
    ‖blockProj E i (fderiv ℝ (gradient ψ) y (blockInject E i h))‖ ≤
      HPsi i * ‖y‖ ^ p * ‖h‖
  /-- Each `Q_i` is nonempty. -/
  Q_nonempty : ∀ i, (Q i).Nonempty
  /-- Each `Q_i` is closed. -/
  Q_closed : ∀ i, IsClosed (Q i)
  /-- Each `Q_i` is convex. -/
  Q_convex : ∀ i, Convex ℝ (Q i)
  /-- Global minimum value `F^* > -∞`. -/
  FStar : ℝ
  /-- Existence of a global minimizer `x^* ∈ Q` achieving `F^*`. -/
  exists_minimizer : ∃ xStar ∈ Optimization.productSet Q,
    f xStar + ψ xStar = FStar ∧ ∀ x ∈ Optimization.productSet Q, FStar ≤ f x + ψ x

/-- Distance `S_F(x) = dist(0, ∂ F(x))` from the origin to the limiting subdifferential
Eq. (3) (`RCD_matrix_fact_cdc22_vers2.tex:179-183`). -/
noncomputable def subdiffDist {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H → EReal) (x : H) : ℝ :=
  Metric.infDist 0 (VariationalAnalysis.limitingSubdiff F x)

theorem subdiffDist_def {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H → EReal) (x : H) :
    subdiffDist F x = Metric.infDist 0 (VariationalAnalysis.limitingSubdiff F x) := by rfl

theorem subdiffDist_nonneg {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H → EReal) (x : H) : 0 ≤ subdiffDist F x := by
  exact Metric.infDist_nonneg

theorem subdiffDist_le_norm_of_mem {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → EReal} {x : H} {ξ : H →L[ℝ] ℝ}
    (hξ : ξ ∈ VariationalAnalysis.limitingSubdiff F x) :
    subdiffDist F x ≤ ‖ξ‖ := by
  have h : Metric.infDist 0 (VariationalAnalysis.limitingSubdiff F x) ≤ dist 0 ξ :=
    Metric.infDist_le_dist_of_mem hξ
  rwa [dist_zero_left] at h

/-- **Definition 1** (Eq. (4), `RCD_matrix_fact_cdc22_vers2.tex:189-200`): `F` satisfies the
Kurdyka--Łojasiewicz (KL) property on a compact constant-level set `Ω ⊆ dom F` (with value `F_*`)
and parameters `q, σ_q, δ, ε > 0` if `F(x) - F_* ≤ σ_q S_F(x)^q` whenever `dist(x, Ω) ≤ δ` and
`F_* < F(x) < F_* + ε`. -/
def SatisfiesPaperKL {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H → EReal) (Ω : Set H) (FStar q σ_q δ ε : ℝ) : Prop :=
  IsCompact Ω ∧
    (∀ x ∈ Ω, F x = (FStar : EReal)) ∧
    0 < q ∧ 0 < σ_q ∧ 0 < δ ∧ 0 < ε ∧
    ∀ x : H, Metric.infDist x Ω ≤ δ → F x ≠ ⊥ → F x ≠ ⊤ →
      FStar < (F x).toReal → (F x).toReal < FStar + ε →
      (F x).toReal - FStar ≤ σ_q * subdiffDist F x ^ q

theorem satisfiesPaperKL_def {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H → EReal) (Ω : Set H) (FStar q σ_q δ ε : ℝ) :
    SatisfiesPaperKL F Ω FStar q σ_q δ ε =
      (IsCompact Ω ∧
        (∀ x ∈ Ω, F x = (FStar : EReal)) ∧
        0 < q ∧ 0 < σ_q ∧ 0 < δ ∧ 0 < ε ∧
        ∀ x : H, Metric.infDist x Ω ≤ δ → F x ≠ ⊥ → F x ≠ ⊤ →
          FStar < (F x).toReal → (F x).toReal < FStar + ε →
          (F x).toReal - FStar ≤ σ_q * subdiffDist F x ^ q) := by rfl

theorem satisfiesPaperKL_iff {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → EReal} {Ω : Set H} {FStar q σ_q δ ε : ℝ} :
    SatisfiesPaperKL F Ω FStar q σ_q δ ε ↔
      IsCompact Ω ∧
        (∀ x ∈ Ω, F x = (FStar : EReal)) ∧
        0 < q ∧ 0 < σ_q ∧ 0 < δ ∧ 0 < ε ∧
        ∀ x : H, Metric.infDist x Ω ≤ δ → F x ≠ ⊥ → F x ≠ ⊤ →
          FStar < (F x).toReal → (F x).toReal < FStar + ε →
          (F x).toReal - FStar ≤ σ_q * subdiffDist F x ^ q := by rfl

end ObjectiveAndAssumptions

/-! ### Adaptive Stepsize Polynomial Root and Cyclic CPGD Algorithm -/

section AdaptiveStepsize

/-- Univariate polynomial function `g(α) = 2^{p-1} H_ψ α^{p+1} + (2^{p-1} H_ψ r^p + H_f) α - gNorm`
from Step 1 Eq. (5) (`RCD_matrix_fact_cdc22_vers2.tex:219-222`) of Algorithm CPGD. -/
def stepPoly (p : ℕ) (H_psi r H_f gNorm α : ℝ) : ℝ :=
  (2 : ℝ) ^ (p - 1) * H_psi * α ^ (p + 1) +
    ((2 : ℝ) ^ (p - 1) * H_psi * r ^ p + H_f) * α - gNorm

theorem stepPoly_zero (p : ℕ) (H_psi r H_f gNorm : ℝ) :
    stepPoly p H_psi r H_f gNorm 0 = -gNorm := by
  simp [stepPoly]

theorem stepPoly_nonneg_at_ratio (p : ℕ) {H_psi r H_f gNorm : ℝ}
    (hHpsi : 0 ≤ H_psi) (hr : 0 ≤ r) (hHf : 0 < H_f) (hg : 0 ≤ gNorm) :
    0 ≤ stepPoly p H_psi r H_f gNorm (gNorm / H_f) := by
  unfold stepPoly
  have hw : 0 ≤ gNorm / H_f := div_nonneg hg hHf.le
  have h1 : 0 ≤ (2 : ℝ) ^ (p - 1) * H_psi * (gNorm / H_f) ^ (p + 1) := by positivity
  have h2 : 0 ≤ (2 : ℝ) ^ (p - 1) * H_psi * r ^ p * (gNorm / H_f) := by positivity
  have h3 : H_f * (gNorm / H_f) = gNorm := mul_div_cancel₀ gNorm hHf.ne'
  linarith

theorem stepPoly_strictMonoOn (p : ℕ) {H_psi r : ℝ} (hHpsi : 0 ≤ H_psi) (hr : 0 ≤ r)
    (H_f gNorm : ℝ) (hHf : 0 < H_f) :
    StrictMonoOn (stepPoly p H_psi r H_f gNorm) (Ici 0) := by
  intro a ha b hb hab
  unfold stepPoly
  have ha0 : 0 ≤ a := ha
  have hpow : a ^ (p + 1) ≤ b ^ (p + 1) := pow_le_pow_left₀ ha0 hab.le (p + 1)
  have hterm1 : (2 : ℝ) ^ (p - 1) * H_psi * a ^ (p + 1) ≤
      (2 : ℝ) ^ (p - 1) * H_psi * b ^ (p + 1) :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  have hcoeff : 0 < (2 : ℝ) ^ (p - 1) * H_psi * r ^ p + H_f := by positivity
  have hterm2 : ((2 : ℝ) ^ (p - 1) * H_psi * r ^ p + H_f) * a <
      ((2 : ℝ) ^ (p - 1) * H_psi * r ^ p + H_f) * b :=
    mul_lt_mul_of_pos_left hab hcoeff
  linarith

theorem exists_unique_stepPoly_root (p : ℕ) {H_psi r H_f gNorm : ℝ}
    (hHpsi : 0 ≤ H_psi) (hr : 0 ≤ r) (hHf : 0 < H_f) (hg : 0 ≤ gNorm) :
    ∃! α : ℝ, 0 ≤ α ∧ stepPoly p H_psi r H_f gNorm α = 0 := by
  have hw : 0 ≤ gNorm / H_f := div_nonneg hg hHf.le
  have hcont : ContinuousOn (stepPoly p H_psi r H_f gNorm) (Icc 0 (gNorm / H_f)) := by
    unfold stepPoly
    fun_prop
  have h0 : stepPoly p H_psi r H_f gNorm 0 ≤ 0 := by
    rw [stepPoly_zero]; linarith
  have hw_ge : 0 ≤ stepPoly p H_psi r H_f gNorm (gNorm / H_f) :=
    stepPoly_nonneg_at_ratio p hHpsi hr hHf hg
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hw hcont ⟨h0, hw_ge⟩
  refine ⟨α, ⟨hα_mem.1, hα_eq⟩, fun β ⟨hβ0, hβ_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy β α with hlt | rfl | hgt
  · linarith [stepPoly_strictMonoOn p hHpsi hr H_f gNorm hHf hβ0 hα_mem.1 hlt]
  · rfl
  · linarith [stepPoly_strictMonoOn p hHpsi hr H_f gNorm hHf hα_mem.1 hβ0 hgt]

/-- Unique nonnegative root `α_{i_k} ≥ 0` of the stepsize polynomial (Eq. (5), line 221 of
`RCD_matrix_fact_cdc22_vers2.tex`) in Step 1 of Algorithm CPGD (defaulting to `0` outside the
parameter domain). -/
noncomputable def adaptiveStepAlpha (p : ℕ) (H_psi r H_f gNorm : ℝ) : ℝ :=
  @dite ℝ (0 ≤ H_psi ∧ 0 ≤ r ∧ 0 < H_f ∧ 0 ≤ gNorm) (Classical.propDecidable _)
    (fun h ↦ (exists_unique_stepPoly_root p h.1 h.2.1 h.2.2.1 h.2.2.2).choose) (fun _ ↦ 0)

theorem adaptiveStepAlpha_def (p : ℕ) (H_psi r H_f gNorm : ℝ) :
    adaptiveStepAlpha p H_psi r H_f gNorm =
      @dite ℝ (0 ≤ H_psi ∧ 0 ≤ r ∧ 0 < H_f ∧ 0 ≤ gNorm) (Classical.propDecidable _)
        (fun h ↦ (exists_unique_stepPoly_root p h.1 h.2.1 h.2.2.1 h.2.2.2).choose)
        (fun _ ↦ 0) := by rfl

theorem adaptiveStepAlpha_nonneg (p : ℕ) {H_psi r H_f gNorm : ℝ}
    (hHpsi : 0 ≤ H_psi) (hr : 0 ≤ r) (hHf : 0 < H_f) (hg : 0 ≤ gNorm) :
    0 ≤ adaptiveStepAlpha p H_psi r H_f gNorm := by
  rw [adaptiveStepAlpha_def, dite_eq_left ⟨hHpsi, hr, hHf, hg⟩]
  exact (exists_unique_stepPoly_root p hHpsi hr hHf hg).choose_spec.1.1

theorem adaptiveStepAlpha_spec (p : ℕ) {H_psi r H_f gNorm : ℝ}
    (hHpsi : 0 ≤ H_psi) (hr : 0 ≤ r) (hHf : 0 < H_f) (hg : 0 ≤ gNorm) :
    (2 : ℝ) ^ (p - 1) * H_psi * adaptiveStepAlpha p H_psi r H_f gNorm ^ (p + 1) +
      ((2 : ℝ) ^ (p - 1) * H_psi * r ^ p + H_f) * adaptiveStepAlpha p H_psi r H_f gNorm =
      gNorm := by
  rw [adaptiveStepAlpha_def, dite_eq_left ⟨hHpsi, hr, hHf, hg⟩]
  exact sub_eq_zero.mp (exists_unique_stepPoly_root p hHpsi hr hHf hg).choose_spec.1.2

theorem adaptiveStepAlpha_unique (p : ℕ) {H_psi r H_f gNorm α : ℝ}
    (hHpsi : 0 ≤ H_psi) (hr : 0 ≤ r) (hHf : 0 < H_f) (hg : 0 ≤ gNorm) (hα : 0 ≤ α)
    (heq : (2 : ℝ) ^ (p - 1) * H_psi * α ^ (p + 1) +
      ((2 : ℝ) ^ (p - 1) * H_psi * r ^ p + H_f) * α = gNorm) :
    α = adaptiveStepAlpha p H_psi r H_f gNorm := by
  rw [adaptiveStepAlpha_def, dite_eq_left ⟨hHpsi, hr, hHf, hg⟩]
  refine (exists_unique_stepPoly_root p hHpsi hr hHf hg).choose_spec.2 α ⟨hα, ?_⟩
  unfold stepPoly; linarith

theorem adaptiveStepAlpha_le_div (p : ℕ) {H_psi r H_f gNorm : ℝ}
    (hHpsi : 0 ≤ H_psi) (hr : 0 ≤ r) (hHf : 0 < H_f) (hg : 0 ≤ gNorm) :
    adaptiveStepAlpha p H_psi r H_f gNorm ≤ gNorm / H_f := by
  by_contra hlt
  push Not at hlt
  have hα0 := adaptiveStepAlpha_nonneg p hHpsi hr hHf hg
  have hw0 : 0 ≤ gNorm / H_f := div_nonneg hg hHf.le
  have hmono := stepPoly_strictMonoOn p hHpsi hr H_f gNorm hHf hw0 hα0 hlt
  have hpoly0 : stepPoly p H_psi r H_f gNorm (adaptiveStepAlpha p H_psi r H_f gNorm) = 0 := by
    unfold stepPoly
    linarith [adaptiveStepAlpha_spec p hHpsi hr hHf hg]
  linarith [stepPoly_nonneg_at_ratio p hHpsi hr hHf hg]

/-- Adaptive stepsize parameter `H_{F_{i_k}^k}` in Step 2 of Algorithm CPGD:
`H_{F_{i_k}^k} = 2^{p-1} H_{ψ_{i_k}} r^p + 2^{p-1} H_{ψ_{i_k}} α_{i_k}^p + H_{f, U_{i_k}}`. -/
noncomputable def adaptiveStepHF (p : ℕ) (H_psi r H_f gNorm : ℝ) : ℝ :=
  (2 : ℝ) ^ (p - 1) * H_psi * r ^ p +
    (2 : ℝ) ^ (p - 1) * H_psi * adaptiveStepAlpha p H_psi r H_f gNorm ^ p + H_f

theorem adaptiveStepHF_def (p : ℕ) (H_psi r H_f gNorm : ℝ) :
    adaptiveStepHF p H_psi r H_f gNorm =
      (2 : ℝ) ^ (p - 1) * H_psi * r ^ p +
        (2 : ℝ) ^ (p - 1) * H_psi * adaptiveStepAlpha p H_psi r H_f gNorm ^ p + H_f := by rfl

theorem adaptiveStepHF_ge (p : ℕ) {H_psi r H_f gNorm : ℝ}
    (hHpsi : 0 ≤ H_psi) (hr : 0 ≤ r) (hHf : 0 < H_f) (hg : 0 ≤ gNorm) :
    H_f ≤ adaptiveStepHF p H_psi r H_f gNorm := by
  rw [adaptiveStepHF_def]
  have hα := adaptiveStepAlpha_nonneg p hHpsi hr hHf hg
  have h1 : 0 ≤ (2 : ℝ) ^ (p - 1) * H_psi * r ^ p := by positivity
  have h2 : 0 ≤ (2 : ℝ) ^ (p - 1) * H_psi * adaptiveStepAlpha p H_psi r H_f gNorm ^ p := by
    positivity
  linarith

theorem adaptiveStepHF_pos (p : ℕ) {H_psi r H_f gNorm : ℝ}
    (hHpsi : 0 ≤ H_psi) (hr : 0 ≤ r) (hHf : 0 < H_f) (hg : 0 ≤ gNorm) :
    0 < adaptiveStepHF p H_psi r H_f gNorm := by
  exact lt_of_lt_of_le hHf (adaptiveStepHF_ge p hHpsi hr hHf hg)

theorem adaptiveStepHF_mul_alpha (p : ℕ) {H_psi r H_f gNorm : ℝ}
    (hHpsi : 0 ≤ H_psi) (hr : 0 ≤ r) (hHf : 0 < H_f) (hg : 0 ≤ gNorm) :
    adaptiveStepHF p H_psi r H_f gNorm * adaptiveStepAlpha p H_psi r H_f gNorm = gNorm := by
  rw [adaptiveStepHF_def]
  have hspec := adaptiveStepAlpha_spec p hHpsi hr hHf hg
  set α := adaptiveStepAlpha p H_psi r H_f gNorm
  have hpow : α ^ (p + 1) = α ^ p * α := pow_succ α p
  calc ((2 : ℝ) ^ (p - 1) * H_psi * r ^ p + (2 : ℝ) ^ (p - 1) * H_psi * α ^ p + H_f) * α
      = (2 : ℝ) ^ (p - 1) * H_psi * (α ^ p * α) +
          ((2 : ℝ) ^ (p - 1) * H_psi * r ^ p + H_f) * α := by ring
    _ = (2 : ℝ) ^ (p - 1) * H_psi * α ^ (p + 1) +
          ((2 : ℝ) ^ (p - 1) * H_psi * r ^ p + H_f) * α := by rw [← hpow]
    _ = gNorm := hspec

theorem inv_adaptiveStepHF_mul_eq_alpha (p : ℕ) {H_psi r H_f gNorm : ℝ}
    (hHpsi : 0 ≤ H_psi) (hr : 0 ≤ r) (hHf : 0 < H_f) (hg : 0 ≤ gNorm) :
    (1 / adaptiveStepHF p H_psi r H_f gNorm) * gNorm =
      adaptiveStepAlpha p H_psi r H_f gNorm := by
  have hpos := adaptiveStepHF_pos p hHpsi hr hHf hg
  rw [one_div, inv_mul_eq_iff_eq_mul₀ hpos.ne']
  exact (adaptiveStepHF_mul_alpha p hHpsi hr hHf hg).symm

end AdaptiveStepsize

/-! ### Cyclic CPGD Algorithm and Quadratic Subproblem Equivalence -/

section CPGDAlgorithm

variable {N : ℕ} {E : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- Quadratic subproblem objective (Eq. (6), lines 229–232 of `RCD_matrix_fact_cdc22_vers2.tex`)
on feasible directions `x_i + d ∈ Q_i`: `⟪g_i, d⟫ + (H_F / 2) ‖d‖^2`. -/
noncomputable def subproblemQuadObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g_i : H) (H_F : ℝ) (d : H) : ℝ :=
  ⟪g_i, d⟫_ℝ + (H_F / 2) * ‖d‖ ^ 2

theorem subproblemQuadObj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g_i : H) (H_F : ℝ) (d : H) :
    subproblemQuadObj g_i H_F d = ⟪g_i, d⟫_ℝ + (H_F / 2) * ‖d‖ ^ 2 := by rfl

/-- Exact equivalence between Eq. (6) and Eqs. (7)–(8) (lines 229–247 of
`RCD_matrix_fact_cdc22_vers2.tex`): for `H_F > 0` and nonempty closed convex `Q_i`,
`d^* = proj_{Q_i}(x_i - (1 / H_F) g_i) - x_i` uniquely minimizes `subproblemQuadObj g_i H_F d`
subject to `x_i + d ∈ Q_i`. -/
theorem metricProj_sub_isMinOn_subproblem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q_i : Set H} (hne : Q_i.Nonempty) (hclosed : IsClosed Q_i) (hconv : Convex ℝ Q_i)
    (x_i g_i : H) {H_F : ℝ} (hHF : 0 < H_F) :
    let xbar := x_i - (1 / H_F) • g_i
    let dStar := Optimization.metricProj Q_i xbar - x_i
    x_i + dStar ∈ Q_i ∧
      ∀ d : H, x_i + d ∈ Q_i → subproblemQuadObj g_i H_F dStar ≤ subproblemQuadObj g_i H_F d := by
  intro xbar dStar
  have hp_mem : Optimization.metricProj Q_i xbar ∈ Q_i :=
    Optimization.metricProj_mem hne hclosed hconv xbar
  refine ⟨by simpa [dStar] using hp_mem, fun d hd ↦ ?_⟩
  have hvi : ⟪xbar - Optimization.metricProj Q_i xbar,
      (x_i + d) - Optimization.metricProj Q_i xbar⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hne hclosed hconv xbar hd
  have hxbar_sub : xbar - Optimization.metricProj Q_i xbar = -dStar - (1 / H_F) • g_i := by
    simp only [xbar, dStar]; abel
  have hyd_sub : (x_i + d) - Optimization.metricProj Q_i xbar = d - dStar := by
    simp only [dStar]; abel
  rw [hxbar_sub, hyd_sub, inner_sub_left, inner_neg_left, real_inner_smul_left] at hvi
  have hmul := mul_le_mul_of_nonneg_left hvi hHF.le
  have hHF_cancel : H_F * (1 / H_F) = 1 := mul_one_div_cancel hHF.ne'
  have hexp : H_F * (-⟪dStar, d - dStar⟫_ℝ - (1 / H_F) * ⟪g_i, d - dStar⟫_ℝ) =
      -H_F * ⟪dStar, d - dStar⟫_ℝ - ⟪g_i, d - dStar⟫_ℝ := by
    calc H_F * (-⟪dStar, d - dStar⟫_ℝ - (1 / H_F) * ⟪g_i, d - dStar⟫_ℝ)
        = -H_F * ⟪dStar, d - dStar⟫_ℝ - (H_F * (1 / H_F)) * ⟪g_i, d - dStar⟫_ℝ := by ring
      _ = -H_F * ⟪dStar, d - dStar⟫_ℝ - ⟪g_i, d - dStar⟫_ℝ := by rw [hHF_cancel, one_mul]
  rw [hexp] at hmul
  have hnorm_id : ‖d‖ ^ 2 - ‖dStar‖ ^ 2 = 2 * ⟪dStar, d - dStar⟫_ℝ + ‖d - dStar‖ ^ 2 := by
    have hd_split : d = dStar + (d - dStar) := by abel
    conv_lhs => rw [hd_split, norm_add_sq_real]
    ring
  have hquad_diff : subproblemQuadObj g_i H_F d - subproblemQuadObj g_i H_F dStar =
      ⟪g_i, d - dStar⟫_ℝ + H_F * ⟪dStar, d - dStar⟫_ℝ + (H_F / 2) * ‖d - dStar‖ ^ 2 := by
    unfold subproblemQuadObj
    calc ⟪g_i, d⟫_ℝ + H_F / 2 * ‖d‖ ^ 2 - (⟪g_i, dStar⟫_ℝ + H_F / 2 * ‖dStar‖ ^ 2)
        = (⟪g_i, d⟫_ℝ - ⟪g_i, dStar⟫_ℝ) + H_F / 2 * (‖d‖ ^ 2 - ‖dStar‖ ^ 2) := by ring
      _ = ⟪g_i, d - dStar⟫_ℝ + H_F / 2 * (2 * ⟪dStar, d - dStar⟫_ℝ + ‖d - dStar‖ ^ 2) := by
            rw [← inner_sub_right, hnorm_id]
      _ = ⟪g_i, d - dStar⟫_ℝ + H_F * ⟪dStar, d - dStar⟫_ℝ + H_F / 2 * ‖d - dStar‖ ^ 2 := by ring
  have hnonneg : 0 ≤ (H_F / 2) * ‖d - dStar‖ ^ 2 := by positivity
  linarith

/-- Single block update of Algorithm CPGD at outer step `k`, inner index `i`, current state `x`,
and proximal parameter `H_f > L_i(x) / 2`. -/
noncomputable def cpgdBlockUpdate (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i))
    (p : ℕ) (H_psi : Fin N → ℝ) (i : Fin N) (H_f : ℝ) (x : BlockVec E) : BlockVec E :=
  let g_i := blockProj E i (gradient (fun z ↦ f z + ψ z) x)
  let H_F := adaptiveStepHF p (H_psi i) ‖x‖ H_f ‖g_i‖
  let xbar_i := blockProj E i x - (1 / H_F) • g_i
  let x_next_i := Optimization.metricProj (Q i) xbar_i
  x + blockInject E i (x_next_i - blockProj E i x)

theorem cpgdBlockUpdate_def (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i))
    (p : ℕ) (H_psi : Fin N → ℝ) (i : Fin N) (H_f : ℝ) (x : BlockVec E) :
    cpgdBlockUpdate f ψ Q p H_psi i H_f x =
      let g_i := blockProj E i (gradient (fun z ↦ f z + ψ z) x)
      let H_F := adaptiveStepHF p (H_psi i) ‖x‖ H_f ‖g_i‖
      let xbar_i := blockProj E i x - (1 / H_F) • g_i
      let x_next_i := Optimization.metricProj (Q i) xbar_i
      x + blockInject E i (x_next_i - blockProj E i x) := by rfl

/-- Step-norm identity (Eq. (9), line 256 of `RCD_matrix_fact_cdc22_vers2.tex`):
`‖xbar_k^{(i)} - x_k^{(i)}‖ = α_i`. -/
theorem norm_xbar_sub_eq_alpha (p : ℕ) {H_psi r H_f : ℝ} (hHpsi : 0 ≤ H_psi) (hr : 0 ≤ r)
    (hHf : 0 < H_f) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x_i g_i : H) :
    let H_F := adaptiveStepHF p H_psi r H_f ‖g_i‖
    ‖(x_i - (1 / H_F) • g_i) - x_i‖ = adaptiveStepAlpha p H_psi r H_f ‖g_i‖ := by
  intro H_F
  have hHF_pos := adaptiveStepHF_pos p hHpsi hr hHf (norm_nonneg g_i)
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_adaptiveStepHF_mul_eq_alpha p hHpsi hr hHf (norm_nonneg g_i)

/-- Intermediate inner-loop iterate `x_{k, m}` (`0 ≤ m ≤ N`) within outer cycle `k` of Algorithm
CPGD (`x_{k, 0} = x_k`, `x_{k, N} = x_{k+1}`). -/
noncomputable def cpgdInnerState (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i))
    (p : ℕ) (H_psi : Fin N → ℝ) (H_f_seq : ℕ → Fin N → ℝ) (k : ℕ) :
    ℕ → BlockVec E → BlockVec E
  | 0, x => x
  | m + 1, x =>
      if hm : m < N then
        cpgdBlockUpdate f ψ Q p H_psi ⟨m, hm⟩ (H_f_seq k ⟨m, hm⟩)
          (cpgdInnerState f ψ Q p H_psi H_f_seq k m x)
      else
        cpgdInnerState f ψ Q p H_psi H_f_seq k m x

@[simp]
theorem cpgdInnerState_zero (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i))
    (p : ℕ) (H_psi : Fin N → ℝ) (H_f_seq : ℕ → Fin N → ℝ) (k : ℕ) (x : BlockVec E) :
    cpgdInnerState f ψ Q p H_psi H_f_seq k 0 x = x := by rfl

theorem cpgdInnerState_succ_of_lt (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i))
    (p : ℕ) (H_psi : Fin N → ℝ) (H_f_seq : ℕ → Fin N → ℝ) (k : ℕ) {m : ℕ} (hm : m < N)
    (x : BlockVec E) :
    cpgdInnerState f ψ Q p H_psi H_f_seq k (m + 1) x =
      cpgdBlockUpdate f ψ Q p H_psi ⟨m, hm⟩ (H_f_seq k ⟨m, hm⟩)
        (cpgdInnerState f ψ Q p H_psi H_f_seq k m x) := by
  simp [cpgdInnerState, hm]

/-- Full cyclic pass `x_{k+1} = cpgdStep ... k x_k` over all blocks `i = 0, ..., N - 1`. -/
noncomputable def cpgdStep (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i))
    (p : ℕ) (H_psi : Fin N → ℝ) (H_f_seq : ℕ → Fin N → ℝ) (k : ℕ) (x : BlockVec E) :
    BlockVec E :=
  cpgdInnerState f ψ Q p H_psi H_f_seq k N x

theorem cpgdStep_def (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i))
    (p : ℕ) (H_psi : Fin N → ℝ) (H_f_seq : ℕ → Fin N → ℝ) (k : ℕ) (x : BlockVec E) :
    cpgdStep f ψ Q p H_psi H_f_seq k x =
      cpgdInnerState f ψ Q p H_psi H_f_seq k N x := by rfl

/-- Sequence `(x_k)_{k ≥ 0}` generated by Algorithm CPGD from starting point `x_0`. -/
noncomputable def cpgdSeq (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i))
    (p : ℕ) (H_psi : Fin N → ℝ) (H_f_seq : ℕ → Fin N → ℝ) (x₀ : BlockVec E) :
    ℕ → BlockVec E
  | 0 => x₀
  | k + 1 => cpgdStep f ψ Q p H_psi H_f_seq k (cpgdSeq f ψ Q p H_psi H_f_seq x₀ k)

@[simp]
theorem cpgdSeq_zero (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i))
    (p : ℕ) (H_psi : Fin N → ℝ) (H_f_seq : ℕ → Fin N → ℝ) (x₀ : BlockVec E) :
    cpgdSeq f ψ Q p H_psi H_f_seq x₀ 0 = x₀ := by rfl

@[simp]
theorem cpgdSeq_succ (f ψ : BlockVec E → ℝ) (Q : ∀ i : Fin N, Set (E i))
    (p : ℕ) (H_psi : Fin N → ℝ) (H_f_seq : ℕ → Fin N → ℝ) (x₀ : BlockVec E) (k : ℕ) :
    cpgdSeq f ψ Q p H_psi H_f_seq x₀ (k + 1) =
      cpgdStep f ψ Q p H_psi H_f_seq k (cpgdSeq f ψ Q p H_psi H_f_seq x₀ k) := by rfl

/-- Block-`i` update preserves feasibility `x ∈ Optimization.productSet Q`. -/
theorem cpgdBlockUpdate_mem_productSet {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    (hne : ∀ i, (Q i).Nonempty) (hclosed : ∀ i, IsClosed (Q i)) (hconv : ∀ i, Convex ℝ (Q i))
    (p : ℕ) (H_psi : Fin N → ℝ) (i : Fin N) (H_f : ℝ) {x : BlockVec E}
    (hx : x ∈ Optimization.productSet Q) :
    cpgdBlockUpdate f ψ Q p H_psi i H_f x ∈ Optimization.productSet Q := by
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [cpgdBlockUpdate_def, PiLp.add_apply, blockInject_apply, PiLp.single_eq_same,
      blockProj_apply, add_sub_cancel]
    exact Optimization.metricProj_mem (hne j) (hclosed j) (hconv j) _
  · simp only [cpgdBlockUpdate_def, PiLp.add_apply, blockInject_apply, PiLp.single_eq_of_ne 2 hji,
      add_zero]
    exact hx j

/-- Every inner iterate `x_{k, m}` remains feasible in `Optimization.productSet Q`. -/
theorem cpgdInnerState_mem_productSet {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    (hne : ∀ i, (Q i).Nonempty) (hclosed : ∀ i, IsClosed (Q i)) (hconv : ∀ i, Convex ℝ (Q i))
    (p : ℕ) (H_psi : Fin N → ℝ) (H_f_seq : ℕ → Fin N → ℝ) (k m : ℕ) {x : BlockVec E}
    (hx : x ∈ Optimization.productSet Q) :
    cpgdInnerState f ψ Q p H_psi H_f_seq k m x ∈ Optimization.productSet Q := by
  induction m with
  | zero => exact hx
  | succ m ih =>
      by_cases hm : m < N
      · rw [cpgdInnerState_succ_of_lt _ _ _ _ _ _ _ hm]
        exact cpgdBlockUpdate_mem_productSet hne hclosed hconv p H_psi ⟨m, hm⟩ _ ih
      · simp [cpgdInnerState, hm, ih]

/-- Every outer iterate `x_k` remains feasible in `Optimization.productSet Q`. -/
theorem cpgdSeq_mem_productSet {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    (hne : ∀ i, (Q i).Nonempty) (hclosed : ∀ i, IsClosed (Q i)) (hconv : ∀ i, Convex ℝ (Q i))
    (p : ℕ) (H_psi : Fin N → ℝ) (H_f_seq : ℕ → Fin N → ℝ) {x₀ : BlockVec E}
    (hx₀ : x₀ ∈ Optimization.productSet Q) (k : ℕ) :
    cpgdSeq f ψ Q p H_psi H_f_seq x₀ k ∈ Optimization.productSet Q := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
      rw [cpgdSeq_succ, cpgdStep_def]
      exact cpgdInnerState_mem_productSet hne hclosed hconv p H_psi H_f_seq k N ih

/-- After inner step `m` (`m ≤ N`), coordinates `j < m` have already been updated to `x_{k+1}^{(j)}`
while coordinates `j ≥ m` remain equal to `x_k^{(j)}` (notation `x_{k, i_k}` in Section II). -/
theorem cpgdInnerState_apply_of_le {f ψ : BlockVec E → ℝ} {Q : ∀ i : Fin N, Set (E i)}
    {p : ℕ} {H_psi : Fin N → ℝ} {H_f_seq : ℕ → Fin N → ℝ} {k m : ℕ} (hm : m ≤ N)
    (x : BlockVec E) (j : Fin N) :
    (cpgdInnerState f ψ Q p H_psi H_f_seq k m x).ofLp j =
      if j.1 < m then (cpgdStep f ψ Q p H_psi H_f_seq k x).ofLp j else x.ofLp j := by
  have hfreeze : ∀ r : ℕ, m ≤ r → r ≤ N → ∀ i : Fin N, i.1 < m →
      (cpgdInnerState f ψ Q p H_psi H_f_seq k r x).ofLp i =
        (cpgdInnerState f ψ Q p H_psi H_f_seq k m x).ofLp i := by
    intro r hmr hrN i him
    induction r with
    | zero =>
        have hm0 : m = 0 := Nat.le_zero.mp hmr
        omega
    | succ r ih =>
        by_cases hmr' : m ≤ r
        · have hrlt : r < N := Nat.lt_of_succ_le hrN
          rw [cpgdInnerState_succ_of_lt _ _ _ _ _ _ _ hrlt]
          have hne : i ≠ ⟨r, hrlt⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          simp only [cpgdBlockUpdate_def, PiLp.add_apply, blockInject_apply,
            PiLp.single_eq_of_ne 2 hne, add_zero]
          exact ih hmr' hrlt.le
        · have hmeq : m = r + 1 := by omega
          subst hmeq; rfl
  have hunmod : ∀ r : ℕ, r ≤ N → ∀ i : Fin N, r ≤ i.1 →
      (cpgdInnerState f ψ Q p H_psi H_f_seq k r x).ofLp i = x.ofLp i := by
    intro r hrN i hri
    induction r with
    | zero => rfl
    | succ r ih =>
        have hrlt : r < N := Nat.lt_of_succ_le hrN
        rw [cpgdInnerState_succ_of_lt _ _ _ _ _ _ _ hrlt]
        have hne : i ≠ ⟨r, hrlt⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [cpgdBlockUpdate_def, PiLp.add_apply, blockInject_apply,
          PiLp.single_eq_of_ne 2 hne, add_zero]
        exact ih hrlt.le (Nat.le_of_succ_le hri)
  split_ifs with hjm
  · rw [cpgdStep_def]
    exact (hfreeze N hm le_rfl j hjm).symm
  · exact hunmod m hm j (Nat.not_lt.mp hjm)

end CPGDAlgorithm

end Papers.arxiv_2504_00770
