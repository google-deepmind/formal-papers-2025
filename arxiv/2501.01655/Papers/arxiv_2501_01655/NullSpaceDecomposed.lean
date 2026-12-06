module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Krylov iterative methods for
   linear least squares problems with linear equality constraints", arXiv:2501.01655 (v1),
   https://arxiv.org/abs/2501.01655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode; Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01655.GeneralizedLSE

/-!
# Null-Space Restricted Least Squares and Second Decomposed-Form Solution

This module formalizes the second half of Section 3 (`manuscript.tex` lines 380–514) of Haibo Li,
*"Krylov iterative methods for linear least squares problems with linear equality constraints"*
(`arXiv:2501.01655v1`), under standard Lean axioms, developing the operator-type null-space
least-squares characterization of $x_2^\dagger$, the null-space restricted pseudoinverse
$A_{\mathcal{N}(C)}^\dagger$, the dual pseudoinverse identities, and the second decomposed-form
minimum 2-norm LSE solution:

1. **Null-space restricted least squares and operator formulation
   (`Papers.arxiv_2501_01655.IsNullSpaceLSSol`, `Papers.arxiv_2501_01655.nullSpaceOp`)**:
   variational formulation $\min_{x \in \ker(C)} \|A x - b\|_2$, specialization of
   `Papers.arxiv_2501_01655.IsStrictLSESol` at $d = 0$, the restricted Hilbert-space operator
   $\mathcal{A} : \ker(C) \to \mathbb{R}^m$ and its adjoint
   $\mathcal{A}^* u = \mathcal{P}_{\ker(C)} A^{\mathsf{T}} u$, and the projected normal-equation
   plus joint-kernel orthogonality optimality criterion.
2. **Characterization of $x_2^\dagger$ and `Papers.arxiv_2501_01655.nullSpaceRestrictedPinv`**:
   proof that $x_2^\dagger = (\mathcal{P}_{\mathcal{R}(G)} - C_A^\dagger C) A^\dagger b$ is the
   unique minimum 2-norm solution of $\min_{x \in \ker(C)} \|A x - b\|_2$, and canonical matrix
   realization $A_{\mathcal{N}(C)}^\dagger = (A \mathcal{P}_{\mathcal{N}(C)})^\dagger$ of
   $\mathcal{A}^\dagger$.
3. **Dual pseudoinverse identities and second decomposed-form solution**: matrix identities
   $(I - A_{\mathcal{N}(C)}^\dagger A) C^\dagger = C_A^\dagger$ and
   $(\mathcal{P}_{\mathcal{R}(G)} - C_A^\dagger C) A^\dagger = A_{\mathcal{N}(C)}^\dagger$, a
   `Fin 2` counterexample showing that replacing $\mathcal{P}_{\mathcal{R}(G)}$ by
   $\mathcal{P}_{\mathcal{R}(C)}$ or $\mathcal{P}_{\mathcal{R}(C^{\mathsf{T}})}$ fails even when
   $A^{\mathsf{T}} A + C^{\mathsf{T}} C$ is positive definite, the second decomposed-form formula
   $x^\dagger = C^\dagger d + A_{\mathcal{N}(C)}^\dagger (b - A C^\dagger d)$, equivalence of the
   two computational approaches, and a consistent `Fin 3` witness with nonvanishing components.

## Main declarations

- `Papers.arxiv_2501_01655.IsNullSpaceLSSol`, `Papers.arxiv_2501_01655.nullSpaceOp`,
  `Papers.arxiv_2501_01655.coe_adjoint_nullSpaceOp`,
  `Papers.arxiv_2501_01655.coe_adjoint_nullSpaceOp_eq_nullSpaceProj`,
  `Papers.arxiv_2501_01655.isNullSpaceLSSol_and_forall_norm_le_iff_starProjection`,
  `Papers.arxiv_2501_01655.isNullSpaceLSSol_and_forall_norm_le_iff_nullSpaceProj`.
- `Papers.arxiv_2501_01655.lseSecondComp_mem_ker`,
  `Papers.arxiv_2501_01655.isNullSpaceLSSol_lseSecondComp`,
  `Papers.arxiv_2501_01655.eq_lseSecondComp_iff_isNullSpaceLSSol_and_forall_norm_le`.
- `Papers.arxiv_2501_01655.nullSpaceRestrictedPinv`,
  `Papers.arxiv_2501_01655.toEuclideanLin_nullSpaceRestrictedPinv_eq_moorePenroseInverse`,
  `Papers.arxiv_2501_01655.toEuclideanLin_nullSpaceRestrictedPinv_eq_lseSecondComp`,
  `Papers.arxiv_2501_01655.eq_nullSpaceRestrictedPinv_iff_isNullSpaceLSSol_and_forall_norm_le`.
- `Papers.arxiv_2501_01655.one_sub_nullSpaceRestrictedPinv_mul_pinv`,
  `Papers.arxiv_2501_01655.rangeProj_jointGram_sub_weightedPinv_mul_pinv`,
  `Papers.arxiv_2501_01655.prop_two_pseudoinverse_identities`,
  `Papers.arxiv_2501_01655.exists_prop_2pi_printed_rangeProj_counterexample`.
- `Papers.arxiv_2501_01655.weightedPinv_add_nullSpaceRestrictedPinv_eq`,
  `Papers.arxiv_2501_01655.lseMinNormSol_eq_pinv_add_nullSpaceRestrictedPinv`,
  `Papers.arxiv_2501_01655.eq_pinv_add_nullSpaceRestrictedPinv_iff_isLSESol_and_forall_norm_le`,
  `Papers.arxiv_2501_01655.exists_consistent_decomposed_isLSESol_fin_three`.

## Source correspondence

- `manuscript.tex` (`arXiv:2501.01655v1`), Section 3 (lines 380–514):
  - Theorem 3.3, Eq. (3.11), Lemma 3.1, and Eq. (3.12) (lines 381–448):
    `Papers.arxiv_2501_01655.IsNullSpaceLSSol`,
    `Papers.arxiv_2501_01655.isNullSpaceLSSol_def`,
    `Papers.arxiv_2501_01655.isNullSpaceLSSol_iff`,
    `Papers.arxiv_2501_01655.isNullSpaceLSSol_iff_isStrictLSESol_zero`,
    `Papers.arxiv_2501_01655.nullSpaceOp`, `Papers.arxiv_2501_01655.nullSpaceOp_def`,
    `Papers.arxiv_2501_01655.nullSpaceOp_apply`,
    `Papers.arxiv_2501_01655.coe_adjoint_nullSpaceOp`,
    `Papers.arxiv_2501_01655.coe_adjoint_nullSpaceOp_eq_nullSpaceProj`,
    `Papers.arxiv_2501_01655.isNullSpaceLSSol_and_forall_norm_le_iff_starProjection`,
    `Papers.arxiv_2501_01655.isNullSpaceLSSol_and_forall_norm_le_iff_nullSpaceProj`,
    `Papers.arxiv_2501_01655.lseSecondComp_mem_ker`,
    `Papers.arxiv_2501_01655.isNullSpaceLSSol_lseSecondComp`,
    `Papers.arxiv_2501_01655.eq_lseSecondComp_iff_isNullSpaceLSSol_and_forall_norm_le`,
    `Papers.arxiv_2501_01655.nullSpaceRestrictedPinv`,
    `Papers.arxiv_2501_01655.nullSpaceRestrictedPinv_def`,
    `Papers.arxiv_2501_01655.nullSpaceRestrictedPinv_zero_left`,
    `Papers.arxiv_2501_01655.nullSpaceRestrictedPinv_zero_right`,
    `Papers.arxiv_2501_01655.mul_nullSpaceRestrictedPinv_eq_zero`,
    `Papers.arxiv_2501_01655.nullSpaceProj_mul_nullSpaceRestrictedPinv`,
    `Papers.arxiv_2501_01655.toEuclideanLin_nullSpaceRestrictedPinv_eq_moorePenroseInverse`,
    `Papers.arxiv_2501_01655.toEuclideanLin_nullSpaceRestrictedPinv_eq_lseSecondComp`,
    `Papers.arxiv_2501_01655.eq_nullSpaceRestrictedPinv_iff_isNullSpaceLSSol_and_forall_norm_le`.
  - Proposition 3.1 (lines 451–478):
    `Papers.arxiv_2501_01655.one_sub_nullSpaceRestrictedPinv_mul_pinv`,
    `Papers.arxiv_2501_01655.rangeProj_jointGram_sub_weightedPinv_mul_pinv`,
    `Papers.arxiv_2501_01655.prop_two_pseudoinverse_identities`,
    `Papers.arxiv_2501_01655.exists_prop_2pi_printed_rangeProj_counterexample`.
  - Corollary 3.1, Eq. (3.14), and two computational approaches (lines 482–511):
    `Papers.arxiv_2501_01655.weightedPinv_add_nullSpaceRestrictedPinv_eq`,
    `Papers.arxiv_2501_01655.lseMinNormSol_eq_pinv_add_nullSpaceRestrictedPinv`,
    `Papers.arxiv_2501_01655.eq_pinv_add_nullSpaceRestrictedPinv_iff_isLSESol_and_forall_norm_le`,
    `Papers.arxiv_2501_01655.exists_consistent_decomposed_isLSESol_fin_three`.

## Formalization notes

- **Section 3 notation slips (`manuscript.tex` lines 414, 476)**: line 414 labels the proof of
  Theorem 3.3 as `Proof of Lemma 3.1`, and line 476 writes a stray factor $y$
  after $\bar{x}^\dagger$ (corrected on line 477).
- **Section 3, Proposition 3.1 (`arXiv:2501.01655v1`, `manuscript.tex` line 456)**:
  the second displayed identity is printed as
  $(\mathcal{P}_{\mathcal{R}(C)} - C_A^\dagger C) A^\dagger = A_{\mathcal{N}(C)}^\dagger$ in place
  of $(\mathcal{P}_{\mathcal{R}(G)} - C_A^\dagger C) A^\dagger = A_{\mathcal{N}(C)}^\dagger$ with
  $G = A^{\mathsf{T}} A + C^{\mathsf{T}} C$ (matching Theorem 3.3 on line 382, cited on line 461).
  For rectangular $C \in \mathbb{R}^{p \times n}$ with $p \neq n$,
  $\mathcal{P}_{\mathcal{R}(C)} \in \mathbb{R}^{p \times p}$ and
  $C_A^\dagger C \in \mathbb{R}^{n \times n}$ have distinct dimensions; even when $p = n = 2$,
  `Papers.arxiv_2501_01655.exists_prop_2pi_printed_rangeProj_counterexample` exhibits $A = I_2$
  and $C = \mathrm{diag}(1, 0)$ with $G = \mathrm{diag}(2, 1)$ positive definite and
  $\ker(C) \neq \{0\}$ for which both $(\mathcal{P}_{\mathcal{R}(C)} - C_A^\dagger C) A^\dagger$
  and $(\mathcal{P}_{\mathcal{R}(C^{\mathsf{T}})} - C_A^\dagger C) A^\dagger$ vanish while
  $A_{\mathcal{N}(C)}^\dagger = \mathrm{diag}(0, 1) \neq 0$. The repaired identity is proved in
  `Papers.arxiv_2501_01655.rangeProj_jointGram_sub_weightedPinv_mul_pinv`.
-/

public section

namespace Papers.arxiv_2501_01655

open Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Null-Space Restricted Least Squares and Operator Formulation -/

section NullSpaceLSDefs

variable {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A vector `x : EuclideanSpace ℝ n` is a *null-space restricted least-squares solution* for
`(A, C, b)` if `x ∈ ker C` and `‖A x - b‖ ≤ ‖A y - b‖` for every `y ∈ ker C`. -/
def IsNullSpaceLSSol (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : Prop :=
  x ∈ LinearMap.ker C.toEuclideanLin ∧
    ∀ y ∈ LinearMap.ker C.toEuclideanLin,
      ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖

/-- Definitional characterization of `IsNullSpaceLSSol`. -/
theorem isNullSpaceLSSol_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    IsNullSpaceLSSol A C b x ↔
      x ∈ LinearMap.ker C.toEuclideanLin ∧
        ∀ y ∈ LinearMap.ker C.toEuclideanLin,
          ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖ :=
  Iff.rfl

/-- Simplification characterization of `IsNullSpaceLSSol`. -/
@[simp, grind =]
theorem isNullSpaceLSSol_iff {A : Matrix m n ℝ} {C : Matrix p n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} :
    IsNullSpaceLSSol A C b x ↔
      x ∈ LinearMap.ker C.toEuclideanLin ∧
        ∀ y ∈ LinearMap.ker C.toEuclideanLin,
          ‖A.toEuclideanLin x - b‖ ≤ ‖A.toEuclideanLin y - b‖ :=
  Iff.rfl

/-- `IsNullSpaceLSSol` coincides with `IsStrictLSESol` at homogeneous right-hand side `d = 0`. -/
theorem isNullSpaceLSSol_iff_isStrictLSESol_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    IsNullSpaceLSSol A C b x ↔ IsStrictLSESol A C b 0 x := by
  rw [isNullSpaceLSSol_iff, isStrictLSESol_iff]
  simp [LinearMap.mem_ker]

end NullSpaceLSDefs

section NullSpaceOpDefs

variable {m n p : Type*} [Fintype n] [DecidableEq n]

/-- **Null-space restricted linear operator**
`nullSpaceOp A C : LinearMap.ker C.toEuclideanLin →ₗ[ℝ] EuclideanSpace ℝ m` sending `v ↦ A v.1`. -/
noncomputable def nullSpaceOp (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    LinearMap.ker C.toEuclideanLin →ₗ[ℝ] EuclideanSpace ℝ m :=
  A.toEuclideanLin ∘ₗ (LinearMap.ker C.toEuclideanLin).subtype

/-- Unapplied linear-map definition of `nullSpaceOp`. -/
theorem nullSpaceOp_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    nullSpaceOp A C = A.toEuclideanLin ∘ₗ (LinearMap.ker C.toEuclideanLin).subtype := by
  rfl

@[simp, grind =]
theorem nullSpaceOp_apply (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (v : LinearMap.ker C.toEuclideanLin) :
    nullSpaceOp A C v = A.toEuclideanLin (v : EuclideanSpace ℝ n) := by
  rfl

end NullSpaceOpDefs

section NullSpaceOpAdjointAndCriterion

private lemma eq_moorePenroseInverse_iff_adjoint_and_mem_orthogonal_ker {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) (b : F) (v : E) :
    v = T.moorePenroseInverse b ↔ T.adjoint (T v - b) = 0 ∧ v ∈ (LinearMap.ker T)ᗮ := by
  have h := T.isMoorePenroseInverse_moorePenroseInverse
  set v₀ := T.moorePenroseInverse b
  have hv₀_adj : T.adjoint (T v₀ - b) = 0 := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [inner_zero_right, LinearMap.adjoint_inner_right, inner_sub_right]
    have hsym : ⟪T u, (T ∘ₗ T.moorePenroseInverse) b⟫_ℝ = ⟪T u, b⟫_ℝ := by
      rw [← h.isSymmetric_comp (T u) b, LinearMap.comp_apply, h.apply_apply_apply u]
    simpa only [LinearMap.comp_apply, v₀] using sub_eq_zero.mpr hsym
  have hv₀_orth : v₀ ∈ (LinearMap.ker T)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hv₀_eq : (T.moorePenroseInverse ∘ₗ T) v₀ = v₀ := h.apply_apply_apply' b
    calc ⟪z, v₀⟫_ℝ = ⟪z, (T.moorePenroseInverse ∘ₗ T) v₀⟫_ℝ := by rw [hv₀_eq]
      _ = ⟪(T.moorePenroseInverse ∘ₗ T) z, v₀⟫_ℝ := (h.isSymmetric_comp' z v₀).symm
      _ = 0 := by rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero, inner_zero_left]
  refine ⟨by rintro rfl; exact ⟨hv₀_adj, hv₀_orth⟩, fun ⟨hadj, horth⟩ ↦ ?_⟩
  have hker : v - v₀ ∈ LinearMap.ker T := LinearMap.mem_ker.mpr <| inner_self_eq_zero.mp <| by
    have hdiff : T (v - v₀) = (T v - b) - (T v₀ - b) := by rw [map_sub]; abel
    conv_lhs => enter [2]; rw [hdiff]
    rw [← LinearMap.adjoint_inner_left, map_sub, hadj, hv₀_adj, sub_self, inner_zero_left]
  have hbot : v - v₀ ∈ (⊥ : Submodule ℝ E) := by
    rw [← Submodule.inf_orthogonal_eq_bot (LinearMap.ker T)]
    exact ⟨hker, Submodule.sub_mem _ horth hv₀_orth⟩
  rw [Submodule.mem_bot] at hbot
  exact sub_eq_zero.mp hbot

private lemma moorePenroseInverse_ls_tfae {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) (b : F) (v : E) :
    ((∀ w : E, ‖T v - b‖ ≤ ‖T w - b‖) ∧
        ∀ w : E, (∀ z : E, ‖T w - b‖ ≤ ‖T z - b‖) → ‖v‖ ≤ ‖w‖) ↔
      v = T.moorePenroseInverse b := by
  set v₀ := T.moorePenroseInverse b
  obtain ⟨hv₀_adj, hv₀_orth⟩ :=
    (eq_moorePenroseInverse_iff_adjoint_and_mem_orthogonal_ker T b v₀).mp rfl
  have hres_pyth (w : E) : ‖T w - b‖ ^ 2 = ‖T (w - v₀)‖ ^ 2 + ‖T v₀ - b‖ ^ 2 := by
    have horth : ⟪T (w - v₀), T v₀ - b⟫_ℝ = 0 := by
      rw [← LinearMap.adjoint_inner_right, hv₀_adj, inner_zero_right]
    rw [show T w - b = T (w - v₀) + (T v₀ - b) by rw [map_sub]; abel, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
  have hv₀_ls (w : E) : ‖T v₀ - b‖ ≤ ‖T w - b‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [hres_pyth w]; exact le_add_of_nonneg_left (sq_nonneg _))
  have hnorm_pyth {w : E} (hw : ∀ z : E, ‖T w - b‖ ≤ ‖T z - b‖) :
      ‖w‖ ^ 2 = ‖v₀‖ ^ 2 + ‖w - v₀‖ ^ 2 := by
    have hle := pow_le_pow_left₀ (norm_nonneg _) (hw v₀) 2
    rw [hres_pyth w] at hle
    have hker : w - v₀ ∈ LinearMap.ker T := LinearMap.mem_ker.mpr <|
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖T (w - v₀)‖]))
    have horth : ⟪v₀, w - v₀⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ _).mp hv₀_orth _ hker
    conv_lhs => rw [(add_sub_cancel v₀ w).symm]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
  refine ⟨fun ⟨hls, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle := pow_le_pow_left₀ (norm_nonneg _) (hmin v₀ hv₀_ls) 2
    have hsq := hnorm_pyth hls
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖v - v₀‖])))
  · subst h
    exact ⟨hv₀_ls, fun w hw ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [hnorm_pyth hw]; exact le_add_of_nonneg_right (sq_nonneg _))⟩

private lemma mem_orthogonal_ker_nullSpaceOp_iff {m n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (C : Matrix p n ℝ) (v : LinearMap.ker C.toEuclideanLin) :
    v ∈ (LinearMap.ker (nullSpaceOp A C))ᗮ ↔
      (v : EuclideanSpace ℝ n) ∈
        (LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin)ᗮ := by
  rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  refine ⟨fun hv z ⟨hzA, hzC⟩ ↦ ?_, fun hv w hw ↦ ?_⟩
  · exact hv ⟨z, hzC⟩ (LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hzA))
  · exact hv w.1 ⟨LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hw), w.2⟩

private lemma isNullSpaceLSSol_min_norm_iff_eq_moorePenroseInverse {m n p : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) {x : EuclideanSpace ℝ n}
    (hx : x ∈ LinearMap.ker C.toEuclideanLin) :
    (IsNullSpaceLSSol A C b x ∧
        ∀ y : EuclideanSpace ℝ n, IsNullSpaceLSSol A C b y → ‖x‖ ≤ ‖y‖) ↔
      (⟨x, hx⟩ : LinearMap.ker C.toEuclideanLin) = (nullSpaceOp A C).moorePenroseInverse b := by
  let v : LinearMap.ker C.toEuclideanLin := ⟨x, hx⟩
  rw [← moorePenroseInverse_ls_tfae (nullSpaceOp A C) b v]
  have hls : ∀ y : EuclideanSpace ℝ n, (hy : y ∈ LinearMap.ker C.toEuclideanLin) →
      (IsNullSpaceLSSol A C b y ↔
        ∀ z : LinearMap.ker C.toEuclideanLin,
          ‖nullSpaceOp A C ⟨y, hy⟩ - b‖ ≤ ‖nullSpaceOp A C z - b‖) := by
    intro y hy
    rw [isNullSpaceLSSol_iff]
    exact ⟨fun ⟨_, h⟩ z ↦ h z.1 z.2, fun h ↦ ⟨hy, fun z hz ↦ h ⟨z, hz⟩⟩⟩
  rw [hls x hx]
  refine and_congr_right' ⟨fun h w hw ↦ h w.1 ((hls w.1 w.2).mpr hw),
    fun h y hy ↦ h ⟨y, hy.1⟩ ((hls y hy.1).mp hy)⟩

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Adjoint of `nullSpaceOp` in `Submodule.starProjection` form.** For every
`u : EuclideanSpace ℝ m`, the ambient vector of `(nullSpaceOp A C).adjoint u` equals
`(LinearMap.ker C.toEuclideanLin).starProjection (Aᵀ.toEuclideanLin u)`. -/
theorem coe_adjoint_nullSpaceOp (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (u : EuclideanSpace ℝ m) :
    (((nullSpaceOp A C).adjoint u : LinearMap.ker C.toEuclideanLin) : EuclideanSpace ℝ n) =
      (LinearMap.ker C.toEuclideanLin).starProjection (Aᵀ.toEuclideanLin u) := by
  set K := LinearMap.ker C.toEuclideanLin
  let w : K := ⟨K.starProjection (Aᵀ.toEuclideanLin u), K.starProjection_apply_mem _⟩
  have hw : w = (nullSpaceOp A C).adjoint u := by
    refine ext_inner_left ℝ fun v ↦ ?_
    have hproj_orth := K.starProjection_inner_eq_zero (Aᵀ.toEuclideanLin u) v.1 v.2
    rw [inner_sub_left, sub_eq_zero] at hproj_orth
    have hproj : ⟪(v : EuclideanSpace ℝ n), K.starProjection (Aᵀ.toEuclideanLin u)⟫_ℝ =
        ⟪(v : EuclideanSpace ℝ n), Aᵀ.toEuclideanLin u⟫_ℝ := by
      rw [real_inner_comm, ← hproj_orth, real_inner_comm]
    calc ⟪v, w⟫_ℝ
        = ⟪(v : EuclideanSpace ℝ n), K.starProjection (Aᵀ.toEuclideanLin u)⟫_ℝ := rfl
      _ = ⟪(v : EuclideanSpace ℝ n), Aᵀ.toEuclideanLin u⟫_ℝ := hproj
      _ = ⟪nullSpaceOp A C v, u⟫_ℝ := by
          rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
            LinearMap.adjoint_inner_right, nullSpaceOp_apply]
      _ = ⟪v, (nullSpaceOp A C).adjoint u⟫_ℝ := (LinearMap.adjoint_inner_right _ v u).symm
  exact congrArg Subtype.val hw.symm

/-- **Adjoint of `nullSpaceOp` in `Matrix.nullSpaceProj` form.** -/
theorem coe_adjoint_nullSpaceOp_eq_nullSpaceProj [Fintype p] (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (u : EuclideanSpace ℝ m) :
    (((nullSpaceOp A C).adjoint u : LinearMap.ker C.toEuclideanLin) : EuclideanSpace ℝ n) =
      C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin u) := by
  rw [coe_adjoint_nullSpaceOp, toEuclideanLin_nullSpaceProj_eq_starProjection_ker,
    ContinuousLinearMap.coe_coe]

/-- **Minimum 2-norm optimality criterion for null-space restricted least squares
(`Submodule.starProjection` form).** A vector `x ∈ ker C` is the minimum 2-norm solution of
`IsNullSpaceLSSol A C b` if and only if `(ker C).starProjection (Aᵀ (A x - b)) = 0` and
`x ∈ (ker A ⊓ ker C)ᗮ`. -/
theorem isNullSpaceLSSol_and_forall_norm_le_iff_starProjection (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) {x : EuclideanSpace ℝ n}
    (hx : x ∈ LinearMap.ker C.toEuclideanLin) :
    (IsNullSpaceLSSol A C b x ∧
        ∀ y : EuclideanSpace ℝ n, IsNullSpaceLSSol A C b y → ‖x‖ ≤ ‖y‖) ↔
      (LinearMap.ker C.toEuclideanLin).starProjection
          (Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)) = 0 ∧
        x ∈ (LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin)ᗮ := by
  rw [isNullSpaceLSSol_min_norm_iff_eq_moorePenroseInverse A C b hx,
    eq_moorePenroseInverse_iff_adjoint_and_mem_orthogonal_ker,
    mem_orthogonal_ker_nullSpaceOp_iff]
  refine and_congr_left' ?_
  rw [← Subtype.coe_inj, Submodule.coe_zero, coe_adjoint_nullSpaceOp, nullSpaceOp_apply]

/-- **Minimum 2-norm optimality criterion for null-space restricted least squares
(`Matrix.nullSpaceProj` form).** -/
theorem isNullSpaceLSSol_and_forall_norm_le_iff_nullSpaceProj [Fintype p] (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) {x : EuclideanSpace ℝ n}
    (hx : x ∈ LinearMap.ker C.toEuclideanLin) :
    (IsNullSpaceLSSol A C b x ∧
        ∀ y : EuclideanSpace ℝ n, IsNullSpaceLSSol A C b y → ‖x‖ ≤ ‖y‖) ↔
      C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)) = 0 ∧
        x ∈ (LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin)ᗮ := by
  rw [isNullSpaceLSSol_and_forall_norm_le_iff_starProjection A C b hx,
    toEuclideanLin_nullSpaceProj_eq_starProjection_ker, ContinuousLinearMap.coe_coe]

end NullSpaceOpAdjointAndCriterion

/-! ### 2. Null-Space Optimality of `lseSecondComp` and `nullSpaceRestrictedPinv` -/

section LSESecondCompNullSpaceLS

private lemma jointGram_eq_transpose_mul_add {m n p : Type*} [Fintype m] [Fintype p]
    (K : Matrix m n ℝ) (L : Matrix p n ℝ) :
    K.jointGram L = Kᵀ * K + Lᵀ * L := by
  rw [jointGram_def, conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n]

/-- `lseSecondComp A C b` lies in `LinearMap.ker C.toEuclideanLin`. -/
theorem lseSecondComp_mem_ker (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    lseSecondComp A C b ∈ LinearMap.ker C.toEuclideanLin := by
  have hG : Aᵀ * A + Cᵀ * C = C.jointGram A := by
    rw [jointGram_comm, jointGram_eq_transpose_mul_add]
  have hzero : C * (((Aᵀ * A + Cᵀ * C).rangeProj - C.weightedPinv A * C) * A.pinv) = 0 := by
    rw [hG, ← Matrix.mul_assoc, Matrix.mul_sub, mul_rangeProj_jointGram_left,
      ← Matrix.mul_assoc C (C.weightedPinv A) C, mul_weightedPinv_mul_self, sub_self,
      Matrix.zero_mul]
  rw [LinearMap.mem_ker, lseSecondComp_def, toEuclideanLin, ← LinearMap.comp_apply,
    ← toLpLin_mul_same, hzero, map_zero, LinearMap.zero_apply]

private lemma lseSecondComp_is_min_norm_nullSpaceLS (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) :
    IsNullSpaceLSSol A C b (lseSecondComp A C b) ∧
      ∀ y : EuclideanSpace ℝ n, IsNullSpaceLSSol A C b y → ‖lseSecondComp A C b‖ ≤ ‖y‖ := by
  have hx₂_ker := lseSecondComp_mem_ker A C b
  rw [isNullSpaceLSSol_and_forall_norm_le_iff_nullSpaceProj A C b hx₂_ker]
  refine ⟨?_, ?_⟩
  · set G := Aᵀ * A + Cᵀ * C
    have hG_CA : G = C.jointGram A := by rw [jointGram_comm, jointGram_eq_transpose_mul_add]
    have hAM : A * ((G.rangeProj - C.weightedPinv A * C) * A.pinv) =
        A * A.pinv - A * C.weightedPinv A * C * A.pinv := by
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, hG_CA, mul_rangeProj_jointGram_right]
      simp only [Matrix.mul_assoc]
    have hAT_proj : Aᵀ * (A * A.pinv - 1) = 0 := by
      rw [← conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc, conjTranspose_mul_self_mul_pinv, sub_self]
    have hP_ATA_W : C.nullSpaceProj * (Aᵀ * A) * C.weightedPinv A = 0 := by
      have hJG := nullSpaceProj_mul_jointGram_mul_weightedPinv C A
      rw [jointGram_def, conjTranspose_eq_transpose_of_trivial,
        conjTranspose_eq_transpose_of_trivial, Matrix.mul_add, Matrix.add_mul,
        ← Matrix.mul_assoc C.nullSpaceProj Cᵀ C, ← conjTranspose_eq_transpose_of_trivial C,
        nullSpaceProj_mul_conjTranspose, Matrix.zero_mul, Matrix.zero_mul, zero_add] at hJG
      exact hJG
    have hres_mat : C.nullSpaceProj *
        (Aᵀ * (A * ((G.rangeProj - C.weightedPinv A * C) * A.pinv) - 1)) = 0 := by
      have hsub : A * ((G.rangeProj - C.weightedPinv A * C) * A.pinv) - 1 =
          (A * A.pinv - 1) - A * C.weightedPinv A * C * A.pinv := by rw [hAM]; abel
      rw [hsub, Matrix.mul_sub Aᵀ, hAT_proj, zero_sub, Matrix.mul_neg,
        show C.nullSpaceProj * (Aᵀ * (A * C.weightedPinv A * C * A.pinv)) =
          (C.nullSpaceProj * (Aᵀ * A) * C.weightedPinv A) * (C * A.pinv) by
            simp only [Matrix.mul_assoc],
        hP_ATA_W, Matrix.zero_mul, neg_zero]
    have hrew : C.nullSpaceProj.toEuclideanLin
        (Aᵀ.toEuclideanLin (A.toEuclideanLin (lseSecondComp A C b) - b)) =
        (C.nullSpaceProj *
          (Aᵀ * (A * ((G.rangeProj - C.weightedPinv A * C) * A.pinv) - 1))).toEuclideanLin b := by
      rw [lseSecondComp_def]
      dsimp only [G]
      simp only [Matrix.mul_sub, Matrix.mul_one, map_sub, LinearMap.sub_apply, toEuclideanLin,
        toLpLin_mul_same, LinearMap.comp_apply]
    rw [hrew, hres_mat, map_zero, LinearMap.zero_apply]
  · rw [← range_toEuclideanLin_jointGram, jointGram_eq_transpose_mul_add]
    exact lseSecondComp_mem_range_jointGram A C b

/-- `lseSecondComp A C b` solves the null-space restricted least-squares problem
`IsNullSpaceLSSol A C b`. -/
theorem isNullSpaceLSSol_lseSecondComp (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) :
    IsNullSpaceLSSol A C b (lseSecondComp A C b) :=
  (lseSecondComp_is_min_norm_nullSpaceLS A C b).1

/-- **Minimum 2-norm characterization of `lseSecondComp` on `ker C`.** A vector `x` equals
`lseSecondComp A C b` if and only if `x` is the minimum 2-norm solution of
`IsNullSpaceLSSol A C b`. -/
theorem eq_lseSecondComp_iff_isNullSpaceLSSol_and_forall_norm_le (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    x = lseSecondComp A C b ↔
      IsNullSpaceLSSol A C b x ∧
        ∀ y : EuclideanSpace ℝ n, IsNullSpaceLSSol A C b y → ‖x‖ ≤ ‖y‖ := by
  have hx₂ := lseSecondComp_is_min_norm_nullSpaceLS A C b
  have hx₂_mp : (⟨lseSecondComp A C b, hx₂.1.1⟩ : LinearMap.ker C.toEuclideanLin) =
      (nullSpaceOp A C).moorePenroseInverse b :=
    (isNullSpaceLSSol_min_norm_iff_eq_moorePenroseInverse A C b hx₂.1.1).mp hx₂
  refine ⟨?_, fun ⟨hx, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact hx₂
  · have hx_mp : (⟨x, hx.1⟩ : LinearMap.ker C.toEuclideanLin) =
        (nullSpaceOp A C).moorePenroseInverse b :=
      (isNullSpaceLSSol_min_norm_iff_eq_moorePenroseInverse A C b hx.1).mp ⟨hx, hmin⟩
    exact congrArg Subtype.val (hx_mp.trans hx₂_mp.symm)

end LSESecondCompNullSpaceLS

section NullSpaceRestrictedPinvTheory

variable {m n p : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]

/-- **Null-space restricted pseudoinverse**
`nullSpaceRestrictedPinv A C = (A * C.nullSpaceProj).pinv : Matrix n m ℝ`. -/
noncomputable def nullSpaceRestrictedPinv (A : Matrix m n ℝ) (C : Matrix p n ℝ) : Matrix n m ℝ :=
  (A * C.nullSpaceProj).pinv

/-- Definitional formula for `nullSpaceRestrictedPinv`. -/
theorem nullSpaceRestrictedPinv_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    nullSpaceRestrictedPinv A C = (A * C.nullSpaceProj).pinv := by
  rfl

@[simp, grind =]
theorem nullSpaceRestrictedPinv_zero_left (C : Matrix p n ℝ) :
    nullSpaceRestrictedPinv (0 : Matrix m n ℝ) C = 0 := by
  rw [nullSpaceRestrictedPinv_def]
  simp

@[simp, grind =]
theorem nullSpaceRestrictedPinv_zero_right (A : Matrix m n ℝ) :
    nullSpaceRestrictedPinv A (0 : Matrix p n ℝ) = A.pinv := by
  rw [nullSpaceRestrictedPinv_def]
  simp

/-- `C` annihilates `nullSpaceRestrictedPinv A C` on the left. -/
@[simp, grind =]
theorem mul_nullSpaceRestrictedPinv_eq_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    C * nullSpaceRestrictedPinv A C = 0 := by
  rw [nullSpaceRestrictedPinv_def]
  exact mul_pinv_eq_zero_of_mul_conjTranspose_eq_zero (mul_conjTranspose_mul_nullSpaceProj C A)

/-- `C.nullSpaceProj` fixes `nullSpaceRestrictedPinv A C` on the left. -/
@[simp, grind =]
theorem nullSpaceProj_mul_nullSpaceRestrictedPinv (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    C.nullSpaceProj * nullSpaceRestrictedPinv A C = nullSpaceRestrictedPinv A C := by
  rw [nullSpaceProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    mul_nullSpaceRestrictedPinv_eq_zero, Matrix.mul_zero, sub_zero]

variable [DecidableEq m]

private lemma nullSpaceRestrictedPinv_is_min_norm_nullSpaceLS (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    let x₀ := (nullSpaceRestrictedPinv A C).toEuclideanLin b
    IsNullSpaceLSSol A C b x₀ ∧
      ∀ y : EuclideanSpace ℝ n, IsNullSpaceLSSol A C b y → ‖x₀‖ ≤ ‖y‖ := by
  intro x₀
  have hx₀_ker : x₀ ∈ LinearMap.ker C.toEuclideanLin := by
    rw [LinearMap.mem_ker, show x₀ = _ from rfl, toEuclideanLin, ← LinearMap.comp_apply,
      ← toLpLin_mul_same, mul_nullSpaceRestrictedPinv_eq_zero, map_zero, LinearMap.zero_apply]
  rw [isNullSpaceLSSol_and_forall_norm_le_iff_nullSpaceProj A C b hx₀_ker]
  set B := A * C.nullSpaceProj
  refine ⟨?_, ?_⟩
  · have hAB : A * nullSpaceRestrictedPinv A C = B * B.pinv := by
      conv_lhs => rw [← nullSpaceProj_mul_nullSpaceRestrictedPinv A C]
      rw [← Matrix.mul_assoc, nullSpaceRestrictedPinv_def]
    have hBH : C.nullSpaceProj * Aᵀ = Bᴴ := by
      rw [show B = _ from rfl, conjTranspose_mul, conjTranspose_nullSpaceProj,
        conjTranspose_eq_transpose_of_trivial]
    have hmat : C.nullSpaceProj * (Aᵀ * (A * nullSpaceRestrictedPinv A C - 1)) = 0 := by
      rw [← Matrix.mul_assoc, hBH, hAB, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        conjTranspose_mul_self_mul_pinv, sub_self]
    have hrew : C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin (A.toEuclideanLin x₀ - b)) =
        (C.nullSpaceProj * (Aᵀ * (A * nullSpaceRestrictedPinv A C - 1))).toEuclideanLin b := by
      dsimp [x₀]
      simp only [Matrix.mul_sub, Matrix.mul_one, map_sub, LinearMap.sub_apply, toEuclideanLin,
        toLpLin_mul_same, LinearMap.comp_apply]
    rw [hrew, hmat, map_zero, LinearMap.zero_apply]
  · rw [Submodule.mem_orthogonal]
    rintro z ⟨hzA, hzC⟩
    have hPz : C.nullSpaceProj.toEuclideanLin z = z := by
      rwa [toEuclideanLin_nullSpaceProj_eq_starProjection_ker, ContinuousLinearMap.coe_coe,
        Submodule.starProjection_eq_self_iff]
    have hBz : B.toEuclideanLin z = 0 := by
      rw [show B = _ from rfl, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply,
        ← toEuclideanLin, hPz, LinearMap.mem_ker.mp hzA]
    have hBpinv : B.pinv = Bᴴ * (B.pinvᴴ * B.pinv) := by
      calc B.pinv = (B.pinv * B) * B.pinv := (pinv_mul_self_mul_pinv B).symm
        _ = (B.pinv * B)ᴴ * B.pinv := by rw [(isHermitian_pinv_mul B).eq]
        _ = Bᴴ * (B.pinvᴴ * B.pinv) := by rw [conjTranspose_mul, Matrix.mul_assoc]
    dsimp [x₀]
    rw [nullSpaceRestrictedPinv_def, hBpinv, toEuclideanLin, toLpLin_mul_same,
      LinearMap.comp_apply, ← toEuclideanLin, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, hBz, inner_zero_left]

/-- **Canonical matrix realization of `(nullSpaceOp A C).moorePenroseInverse`.** Under the
canonical Euclidean bases, `(nullSpaceRestrictedPinv A C).toEuclideanLin b` equals the ambient
vector of `(nullSpaceOp A C).moorePenroseInverse b`. -/
theorem toEuclideanLin_nullSpaceRestrictedPinv_eq_moorePenroseInverse (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    (nullSpaceRestrictedPinv A C).toEuclideanLin b =
      (((nullSpaceOp A C).moorePenroseInverse b : LinearMap.ker C.toEuclideanLin) :
        EuclideanSpace ℝ n) := by
  have hx₀ := nullSpaceRestrictedPinv_is_min_norm_nullSpaceLS A C b
  exact congrArg Subtype.val
    ((isNullSpaceLSSol_min_norm_iff_eq_moorePenroseInverse A C b hx₀.1.1).mp hx₀)

/-- **Operator-pseudoinverse form of `lseSecondComp`.** For every `b : EuclideanSpace ℝ m`,
`(nullSpaceRestrictedPinv A C).toEuclideanLin b = lseSecondComp A C b`. -/
theorem toEuclideanLin_nullSpaceRestrictedPinv_eq_lseSecondComp (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    (nullSpaceRestrictedPinv A C).toEuclideanLin b = lseSecondComp A C b :=
  (eq_lseSecondComp_iff_isNullSpaceLSSol_and_forall_norm_le A C b _).mpr
    (nullSpaceRestrictedPinv_is_min_norm_nullSpaceLS A C b)

/-- Minimum 2-norm characterization of `(nullSpaceRestrictedPinv A C).toEuclideanLin b` on
`ker C`. -/
theorem eq_nullSpaceRestrictedPinv_iff_isNullSpaceLSSol_and_forall_norm_le (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    x = (nullSpaceRestrictedPinv A C).toEuclideanLin b ↔
      IsNullSpaceLSSol A C b x ∧
        ∀ y : EuclideanSpace ℝ n, IsNullSpaceLSSol A C b y → ‖x‖ ≤ ‖y‖ := by
  rw [toEuclideanLin_nullSpaceRestrictedPinv_eq_lseSecondComp,
    eq_lseSecondComp_iff_isNullSpaceLSSol_and_forall_norm_le]

end NullSpaceRestrictedPinvTheory

/-! ### 3. Dual Pseudoinverse Identities and Printed-Projector Counterexample -/

section DualPseudoinverseIdentities

variable {m n p : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]

/-- **First dual pseudoinverse identity**:
`(1 - nullSpaceRestrictedPinv A C * A) * C.pinv = C.weightedPinv A`. -/
theorem one_sub_nullSpaceRestrictedPinv_mul_pinv (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    (1 - nullSpaceRestrictedPinv A C * A) * C.pinv = C.weightedPinv A := by
  rw [nullSpaceRestrictedPinv_def, weightedPinv_def]

/-- **Second dual pseudoinverse identity**:
`((Aᵀ * A + Cᵀ * C).rangeProj - C.weightedPinv A * C) * A.pinv = nullSpaceRestrictedPinv A C`. -/
theorem rangeProj_jointGram_sub_weightedPinv_mul_pinv (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    ((Aᵀ * A + Cᵀ * C).rangeProj - C.weightedPinv A * C) * A.pinv =
      nullSpaceRestrictedPinv A C := by
  classical
  refine (toLpLin 2 2 (R := ℝ)).injective (LinearMap.ext fun b ↦ ?_)
  change (((Aᵀ * A + Cᵀ * C).rangeProj - C.weightedPinv A * C) * A.pinv).toEuclideanLin b =
    (nullSpaceRestrictedPinv A C).toEuclideanLin b
  rw [← lseSecondComp_def]
  exact (toEuclideanLin_nullSpaceRestrictedPinv_eq_lseSecondComp A C b).symm

/-- **Bundled dual pseudoinverse identities** relating `C.weightedPinv A` and
`nullSpaceRestrictedPinv A C`. -/
theorem prop_two_pseudoinverse_identities (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    (1 - nullSpaceRestrictedPinv A C * A) * C.pinv = C.weightedPinv A ∧
      ((Aᵀ * A + Cᵀ * C).rangeProj - C.weightedPinv A * C) * A.pinv =
        nullSpaceRestrictedPinv A C :=
  ⟨one_sub_nullSpaceRestrictedPinv_mul_pinv A C,
    rangeProj_jointGram_sub_weightedPinv_mul_pinv A C⟩

end DualPseudoinverseIdentities

section Prop2piCounterexample

/-- **Counterexample to replacing `(Aᵀ * A + Cᵀ * C).rangeProj` by `C.rangeProj` or
`Cᵀ.rangeProj`.** On `Fin 2`, `A = 1` and `C = diag(1, 0)` satisfy `A ≠ 0`, `C ≠ 0`,
`(Aᵀ * A + Cᵀ * C).PosDef`, and `ker C ≠ ⊥`, yet both
`(C.rangeProj - C.weightedPinv A * C) * A.pinv` and
`(Cᵀ.rangeProj - C.weightedPinv A * C) * A.pinv` fail to equal `nullSpaceRestrictedPinv A C`. -/
theorem exists_prop_2pi_printed_rangeProj_counterexample :
    ∃ A C : Matrix (Fin 2) (Fin 2) ℝ,
      A ≠ 0 ∧ C ≠ 0 ∧ (Aᵀ * A + Cᵀ * C).PosDef ∧ LinearMap.ker C.toEuclideanLin ≠ ⊥ ∧
        (C.rangeProj - C.weightedPinv A * C) * A.pinv ≠ nullSpaceRestrictedPinv A C ∧
        (Cᵀ.rangeProj - C.weightedPinv A * C) * A.pinv ≠ nullSpaceRestrictedPinv A C := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0
  have hCT : Cᵀ = C := by ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hCH : C.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hCT]
  have hCC : C * C = C := by ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply]
  have hCpinv : C.pinv = C := pinv_eq_iff_isMoorePenroseInverse.mpr <| by
    rw [isMoorePenroseInverse_iff, hCC, hCC]; exact ⟨rfl, rfl, hCH, hCH⟩
  have hPpinv : C.nullSpaceProj.pinv = C.nullSpaceProj :=
    pinv_eq_iff_isMoorePenroseInverse.mpr <| by
      rw [isMoorePenroseInverse_iff, nullSpaceProj_mul_self, nullSpaceProj_mul_self]
      exact ⟨rfl, rfl, isHermitian_nullSpaceProj C, isHermitian_nullSpaceProj C⟩
  have hAN : nullSpaceRestrictedPinv A C = 1 - C := by
    rw [nullSpaceRestrictedPinv_def, show A * C.nullSpaceProj = C.nullSpaceProj from
      Matrix.one_mul _, hPpinv, nullSpaceProj_def, hCpinv, hCC]
  have hCA : C.weightedPinv A = C := by
    rw [← one_sub_nullSpaceRestrictedPinv_mul_pinv A C, hAN, Matrix.mul_one, sub_sub_cancel,
      hCpinv, hCC]
  have hlhs_zero : (C.rangeProj - C.weightedPinv A * C) * A.pinv = 0 := by
    rw [rangeProj_def, hCpinv, hCA, hCC, sub_self, Matrix.zero_mul]
  have hne : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 - C := fun h ↦ by
    simpa [C] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
  have hpd : (Aᵀ * A + Cᵀ * C).PosDef := by
    rw [show Aᵀ * A = (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [A],
      show Cᵀ * C = Cᴴ * C by rw [conjTranspose_eq_transpose_of_trivial], add_comm]
    exact PosDef.posSemidef_add (posSemidef_conjTranspose_mul_self C) PosDef.one
  have hker : LinearMap.ker C.toEuclideanLin ≠ ⊥ := fun hbot ↦ by
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁_ker : e₁ ∈ LinearMap.ker C.toEuclideanLin := LinearMap.mem_ker.mpr <| by
      ext i; fin_cases i <;> simp [C, e₁, toLpLin_apply]
    rw [hbot, Submodule.mem_bot] at he₁_ker
    simpa [e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) he₁_ker
  exact ⟨A, C, fun h ↦ by simpa [A] using congrArg (fun M ↦ M 0 0) h,
    fun h ↦ by simpa [C] using congrArg (fun M ↦ M 0 0) h, hpd, hker,
    by rw [hlhs_zero, hAN]; exact hne, by rw [hCT, hlhs_zero, hAN]; exact hne⟩

end Prop2piCounterexample

/-! ### 4. Second Decomposed-Form Solution and Consistent `Fin 3` Witness -/

section SecondDecomposedForm

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype n] [DecidableEq n]

/-- **Equivalence of the first and second decomposed-form expressions**:
`(C.weightedPinv A) d + (nullSpaceRestrictedPinv A C) b` equals
`C.pinv d + (nullSpaceRestrictedPinv A C) (b - A (C.pinv d))`. -/
theorem weightedPinv_add_nullSpaceRestrictedPinv_eq (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    (C.weightedPinv A).toEuclideanLin d + (nullSpaceRestrictedPinv A C).toEuclideanLin b =
      C.pinv.toEuclideanLin d +
        (nullSpaceRestrictedPinv A C).toEuclideanLin
          (b - A.toEuclideanLin (C.pinv.toEuclideanLin d)) := by
  rw [← one_sub_nullSpaceRestrictedPinv_mul_pinv A C]
  simp only [Matrix.sub_mul, Matrix.one_mul, map_sub, LinearMap.sub_apply, toEuclideanLin,
    toLpLin_mul_same, LinearMap.comp_apply]
  abel

/-- **Second decomposed-form formula for `lseMinNormSol`**:
`lseMinNormSol A C b d = C⁺ d + A_{𝒩(C)}⁺ (b - A C⁺ d)`. -/
theorem lseMinNormSol_eq_pinv_add_nullSpaceRestrictedPinv (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (d : EuclideanSpace ℝ p) :
    lseMinNormSol A C b d =
      C.pinv.toEuclideanLin d +
        (nullSpaceRestrictedPinv A C).toEuclideanLin
          (b - A.toEuclideanLin (C.pinv.toEuclideanLin d)) := by
  rw [lseMinNormSol_def, lseFirstComp_def,
    ← toEuclideanLin_nullSpaceRestrictedPinv_eq_lseSecondComp,
    weightedPinv_add_nullSpaceRestrictedPinv_eq]

/-- **Minimum 2-norm optimality of the second decomposed-form LSE solution.** A vector `x` equals
`C⁺ d + A_{𝒩(C)}⁺ (b - A C⁺ d)` if and only if `x` is the minimum 2-norm solution of
`IsLSESol A C b d`. -/
theorem eq_pinv_add_nullSpaceRestrictedPinv_iff_isLSESol_and_forall_norm_le
    (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (d : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    x = C.pinv.toEuclideanLin d +
        (nullSpaceRestrictedPinv A C).toEuclideanLin
          (b - A.toEuclideanLin (C.pinv.toEuclideanLin d)) ↔
      IsLSESol A C b d x ∧ ∀ y : EuclideanSpace ℝ n, IsLSESol A C b d y → ‖x‖ ≤ ‖y‖ := by
  rw [← lseMinNormSol_eq_pinv_add_nullSpaceRestrictedPinv,
    eq_lseMinNormSol_iff_isLSESol_and_forall_norm_le]

end SecondDecomposedForm

section ConcreteConsistentWitness

/-- **Consistent `Fin 3` decomposed LSE witness (`m = Fin 2, n = Fin 3, p = Fin 1`).** Exhibits a
coupled `2 × 3` objective `A` and `1 × 3` constraint `C` for which `d ∈ LinearMap.range C`,
`lseFirstComp A C d ≠ 0`, `lseSecondComp A C b ≠ 0`, and `lseMinNormSol A C b d` solves both
`IsLSESol A C b d` and `IsStrictLSESol A C b d`. -/
theorem exists_consistent_decomposed_isLSESol_fin_three :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (C : Matrix (Fin 1) (Fin 3) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (d : EuclideanSpace ℝ (Fin 1)),
      d ∈ LinearMap.range C.toEuclideanLin ∧
      lseFirstComp A C d ≠ 0 ∧
      lseSecondComp A C b ≠ 0 ∧
      IsLSESol A C b d (lseMinNormSol A C b d) ∧
      IsStrictLSESol A C b d (lseMinNormSol A C b d) := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then (1 : ℝ) else 0
  let C : Matrix (Fin 1) (Fin 3) ℝ :=
    Matrix.of fun _ j ↦ if j = 0 ∨ j = 1 then (1 : ℝ) else 0
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3]
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 0]
  let x₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 3]
  have hCy : ∀ y : EuclideanSpace ℝ (Fin 3), (C.toEuclideanLin y) 0 = y 0 + y 1 := fun y ↦ by
    simp [C, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three]
  have hAy : ∀ y : EuclideanSpace ℝ (Fin 3),
      (A.toEuclideanLin y) 0 = y 0 ∧ (A.toEuclideanLin y) 1 = y 2 := fun y ↦ by
    constructor <;> simp [A, toLpLin_apply, mulVec, dotProduct]
  have hCx₁ : C.toEuclideanLin x₁ = d := by
    refine (WithLp.ofLp_injective 2) (funext fun i ↦ ?_)
    fin_cases i
    change (C.toEuclideanLin x₁) 0 = d 0; rw [hCy x₁]; simp [x₁, d]
  have hd_mem : d ∈ LinearMap.range C.toEuclideanLin := ⟨x₁, hCx₁⟩
  have hx₁_ne : lseFirstComp A C d ≠ 0 := by
    intro h0
    have hgls := isGLSSol_lseFirstComp A C d
    rw [h0] at hgls
    have hle := isLeastSquaresSol_iff.mp (isGLSSol_iff.mp hgls).1 x₁
    rw [map_zero, zero_sub, norm_neg, hCx₁, sub_self, norm_zero] at hle
    have hd0 : d = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    simpa [d] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hd0
  have hx₂_ne : lseSecondComp A C b ≠ 0 := by
    intro h0
    have hns := isNullSpaceLSSol_lseSecondComp A C b
    rw [h0] at hns
    have hx₂_ker : x₂ ∈ LinearMap.ker C.toEuclideanLin := by
      rw [LinearMap.mem_ker]
      refine (WithLp.ofLp_injective 2) (funext fun i ↦ ?_)
      fin_cases i
      change (C.toEuclideanLin x₂) 0 = 0; rw [hCy x₂]; simp [x₂]
    have hAx₂ : A.toEuclideanLin x₂ = b := by
      refine (WithLp.ofLp_injective 2) (funext fun i ↦ ?_)
      fin_cases i
      · change (A.toEuclideanLin x₂) 0 = b 0; rw [(hAy x₂).1]; simp [x₂, b]
      · change (A.toEuclideanLin x₂) 1 = b 1; rw [(hAy x₂).2]; simp [x₂, b]
    have hle := hns.2 x₂ hx₂_ker
    rw [map_zero, zero_sub, norm_neg, hAx₂, sub_self, norm_zero] at hle
    have hb0 : b = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    simpa [b] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hb0
  refine ⟨A, C, b, d, hd_mem, hx₁_ne, hx₂_ne, isLSESol_lseMinNormSol A C b d,
    (isLSESol_iff_isStrictLSESol_of_mem_range hd_mem).mp (isLSESol_lseMinNormSol A C b d)⟩

end ConcreteConsistentWitness

end Papers.arxiv_2501_01655
