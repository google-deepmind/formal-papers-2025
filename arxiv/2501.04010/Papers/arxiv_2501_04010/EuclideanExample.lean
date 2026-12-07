module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, Jun Zhang, "Pairs of Subspaces,
   Split Quaternions and the Modular Operator", arXiv:2501.04010 (v2),
   https://arxiv.org/abs/2501.04010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2501_04010.ModularOperator
public import Papers.arxiv_2501_04010.SymmetricSubspace
import Mathlib.Tactic.FinCases

/-!
# Three-Dimensional Euclidean Space Example

Formalization of Section 2.8 of Jan Naudts and Jun Zhang,
*Pairs of Subspaces, Split Quaternions and the Modular Operator* (`arXiv:2501.04010v2`),
together with a concrete $\mathbb{R}^3$ counterexample to the asymmetric display expression for
$C^2$ in Section 2.2, under standard Lean axioms.

On $V = \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), this module studies the line
$K = \{x \in \mathbb{R}^3 : x_0 = x_1 = x_2\}$ and plane $L = \{x \in \mathbb{R}^3 : x_0 = 0\}$,
proves complementarity, dimension formulas, non-orthogonality, orthogonal-complement equations,
$S = L \cap K^\perp$, and failure of Halmos generic position, computes the explicit $3 \times 3$
matrices of $P, Q, P - Q, T^2, T, T^{-1}, J, P + Q - 1, C^2, C, K, K^2 = P_{S^\perp}, J K,
(P + Q)^{-1}, S, \Delta$ and the orthonormal eigenbasis $(\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3)$
of $T^2$, and refutes $C^2 = P Q P + (1 - Q)(1 - P)(1 - Q)$.

## Main declarations

* `Papers.arxiv_2501_04010.euclidK`, `Papers.arxiv_2501_04010.euclidL`,
  `Papers.arxiv_2501_04010.isCompl_euclidK_euclidL`,
  `Papers.arxiv_2501_04010.symmSubspace_euclidK_euclidL`,
  `Papers.arxiv_2501_04010.not_isGenericPair_euclidK_euclidL`: subspaces, complementarity,
  symmetric subspace $S = L \cap K^\perp$, and failure of generic position.
* `Papers.arxiv_2501_04010.euclidLin`, `Papers.arxiv_2501_04010.starProjection_euclidK`,
  `Papers.arxiv_2501_04010.starProjection_euclidL`, `Papers.arxiv_2501_04010.opT_euclid`,
  `Papers.arxiv_2501_04010.inv_opT_euclid`, `Papers.arxiv_2501_04010.inv_opT_euclid_apply_eig`,
  `Papers.arxiv_2501_04010.inv_opT_euclid_spectral`, `Papers.arxiv_2501_04010.opJ_euclid`,
  `Papers.arxiv_2501_04010.opC_euclid`, `Papers.arxiv_2501_04010.opK_euclid`,
  `Papers.arxiv_2501_04010.opK_sq_euclid`, `Papers.arxiv_2501_04010.opJ_mul_opK_euclid`,
  `Papers.arxiv_2501_04010.tomitaS_euclid`, `Papers.arxiv_2501_04010.modularDelta_euclid`:
  explicit $3 \times 3$ matrix representations of all operators in Section 2.8.
* `Papers.arxiv_2501_04010.euclid_opC_sq_ne_asymmetric_sandwich`,
  `Papers.arxiv_2501_04010.not_forall_opC_sq_eq_asymmetric_sandwich`,
  `Papers.arxiv_2501_04010.not_forall_finiteDimensional_isCompl_opC_sq_eq_asymmetric_sandwich`:
  concrete $\mathbb{R}^3$ counterexample and universal negations for the asymmetric $C^2$
  expression in Section 2.2.

## Source correspondence

* Section 2.8 (`kms24v5.tex`, lines 968--1231): `euclidK`, `euclidL`,
  `euclidK_inf_euclidL`, `euclidK_sup_euclidL`, `isCompl_euclidK_euclidL`, `finrank_euclidK`,
  `finrank_euclidL`, `exists_inner_ne_zero_euclidK_euclidL`, `euclidK_orthogonal`,
  `euclidL_orthogonal`, `euclidK_inf_euclidL_orthogonal`, `mem_euclidL_inf_euclidK_orthogonal_iff`,
  `finrank_euclidL_inf_euclidK_orthogonal`, `symmSubspace_euclidK_euclidL`,
  `mem_symmSubspace_euclidK_euclidL_iff`, `not_isGenericPair_euclidK_euclidL`, `euclidMatP`,
  `starProjection_euclidK`, `euclidMatQ`, `starProjection_euclidL`, `euclidMatPSubQ`,
  `sub_starProjection_euclid`, `euclidMatTSq`, `opT_sq_euclid`, `euclidEig1`, `euclidEig2`,
  `euclidEig3`, `orthonormal_euclidEig`, `opT_sq_euclid_apply_eig`, `euclidMatT`, `opT_euclid`,
  `euclidMatTInv`, `euclidLin_euclidMatT_mul_inv`, `inv_opT_euclid`,
  `inv_opT_euclid_apply_eig`, `inv_opT_euclid_spectral`, `euclidMatJ`, `opJ_euclid`,
  `euclidMatJ_selfAdjoint_and_sq`, `euclidMatT_comm_euclidMatJ`, `euclidMatPAddQSubOne`,
  `add_starProjection_sub_one_euclid`, `euclidMatCSq`, `opC_sq_euclid`, `euclidMatC`, `opC_euclid`,
  `euclidMatK`, `opK_euclid`, `opK_euclid_apply_eig1`, `opK_euclid_apply_eig2`,
  `opK_euclid_apply_eig3`, `euclidMatKSq`, `opK_sq_euclid`,
  `starProjection_symmSubspace_orthogonal_euclid`, `symmSubspace_orthogonal_euclid_eq_span`,
  `euclidMatJK`, `opJ_mul_opK_euclid`, `adjoint_opJ_mul_opK_euclid`, `euclidMatPAddQInv`,
  `inv_add_starProjection_euclid`, `euclidMatS`, `tomitaS_euclid`, `euclidMatDelta`,
  `modularDelta_euclid`.
* Section 2.2 (`kms24v5.tex`, line 262): `euclid_opC_sq_ne_asymmetric_sandwich`,
  `not_forall_opC_sq_eq_asymmetric_sandwich`,
  `Papers.arxiv_2501_04010.not_forall_finiteDimensional_isCompl_opC_sq_eq_asymmetric_sandwich`.

## Formalization Notes

* In Section 2.2 (`kms24v5.tex`, line 262), Equation (4) prints
  $C^2 = P Q P + (1 - Q)(1 - P)(1 - Q)$, whereas the symmetric identities are
  $C^2 = Q P Q + (1 - Q)(1 - P)(1 - Q) = P Q P + (1 - P)(1 - Q)(1 - P)$
  (`OrthogonalProjections.lean`). Theorem `euclid_opC_sq_ne_asymmetric_sandwich` shows that for the
  complementary projections $P, Q$ of Section 2.8 on $\mathbb{R}^3$,
  $C^2 \ne P Q P + (1 - Q)(1 - P)(1 - Q)$.
* In Section 2.8 (`kms24v5.tex`, line 1079), the source prints
  $T^{-1} = \sqrt{3}\,\mathbf{e}_1 + \mathbf{e}_1 + \sqrt{3}\,\mathbf{e}_1$ for the rank-1
  spectral expansion
  $\sqrt{3}\,|\mathbf{e}_1\rangle\langle \mathbf{e}_1| +
  |\mathbf{e}_2\rangle\langle \mathbf{e}_2| +
  \sqrt{3}\,|\mathbf{e}_3\rangle\langle \mathbf{e}_3|$ (formalized by `inv_opT_euclid_spectral`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04010

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

/-! ### Vectors, $3 \times 3$ Matrices, and Continuous Linear Operators on $\mathbb{R}^3$ -/

/-- Explicit coordinate constructor $(x_0, x_1, x_2)$ for `EuclideanSpace ℝ (Fin 3)`. -/
def euclidVec (x₀ x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun | ⟨0, _⟩ => x₀ | ⟨1, _⟩ => x₁ | ⟨2, _⟩ => x₂

@[simp] theorem euclidVec_zero (x₀ x₁ x₂ : ℝ) : euclidVec x₀ x₁ x₂ 0 = x₀ := by rfl
@[simp] theorem euclidVec_one (x₀ x₁ x₂ : ℝ) : euclidVec x₀ x₁ x₂ 1 = x₁ := by rfl
@[simp] theorem euclidVec_two (x₀ x₁ x₂ : ℝ) : euclidVec x₀ x₁ x₂ 2 = x₂ := by rfl

/-- Explicit $3 \times 3$ real matrix constructor built via `Matrix.of`. -/
def euclidMat (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => a₀₀ | ⟨0, _⟩, ⟨1, _⟩ => a₀₁ | ⟨0, _⟩, ⟨2, _⟩ => a₀₂
    | ⟨1, _⟩, ⟨0, _⟩ => a₁₀ | ⟨1, _⟩, ⟨1, _⟩ => a₁₁ | ⟨1, _⟩, ⟨2, _⟩ => a₁₂
    | ⟨2, _⟩, ⟨0, _⟩ => a₂₀ | ⟨2, _⟩, ⟨1, _⟩ => a₂₁ | ⟨2, _⟩, ⟨2, _⟩ => a₂₂

/-- The bounded linear operator on `EuclideanSpace ℝ (Fin 3)` represented in the standard
orthonormal basis by a $3 \times 3$ real matrix $M$. -/
def euclidLin (M : Matrix (Fin 3) (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

theorem euclidLin_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    euclidLin M = (Matrix.toEuclideanLin M).toContinuousLinearMap := by rfl

/-- Coordinate expansion of `euclidLin M x` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem euclidLin_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : euclidLin M x i = M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2 := by
  change Matrix.mulVec M (WithLp.ofLp x) i = M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Matrix representation via `euclidLin` is injective. -/
theorem euclidLin_injective : Function.Injective euclidLin := fun _ _ h ↦
  Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ PiLp.ext fun i ↦ congr($(h) x i))

private lemma euclidLin_one : euclidLin 1 = 1 := by
  ext x i; fin_cases i <;> simp [euclidLin_apply]

private lemma euclidLin_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    euclidLin (A + B) = euclidLin A + euclidLin B := by
  ext x i; simp only [euclidLin_apply, add_apply, PiLp.add_apply, Matrix.add_apply]; ring

private lemma euclidLin_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    euclidLin (A - B) = euclidLin A - euclidLin B := by
  ext x i; simp only [euclidLin_apply, sub_apply, PiLp.sub_apply, Matrix.sub_apply]; ring

private lemma euclidLin_neg (A : Matrix (Fin 3) (Fin 3) ℝ) :
    euclidLin (-A) = -euclidLin A := by
  ext x i; simp only [euclidLin_apply, neg_apply, PiLp.neg_apply, Matrix.neg_apply]; ring

private lemma euclidLin_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    euclidLin (c • A) = c • euclidLin A := by
  ext x i
  simp only [euclidLin_apply, smul_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma euclidLin_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    euclidLin (A * B) = euclidLin A * euclidLin B := by
  ext x i
  change Matrix.toLpLin 2 2 (A * B) x i = Matrix.toLpLin 2 2 A (Matrix.toLpLin 2 2 B x) i
  rw [Matrix.toLpLin_mul_same]; rfl

private lemma euclidLin_pow (A : Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ) :
    euclidLin (A ^ n) = euclidLin A ^ n := by
  induction n with
  | zero => simp [pow_zero, euclidLin_one]
  | succ k ih => rw [pow_succ, pow_succ, euclidLin_mul, ih]

private lemma euclid_inner_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

/-- On `EuclideanSpace ℝ (Fin 3)`, the Hilbert-space adjoint of `euclidLin M` is `euclidLin Mᵀ`. -/
theorem adjoint_euclidLin (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (euclidLin M)† = euclidLin M.transpose := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [adjoint_inner_left, euclid_inner_eq, euclid_inner_eq]
  simp only [euclidLin_apply, Matrix.transpose_apply]; ring

private lemma euclid_vec_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma isSymmetric_euclidLin_of_transpose_eq {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.transpose = M) : (euclidLin M).toLinearMap.IsSymmetric := fun x y ↦ by
  change ⟪euclidLin M x, y⟫_ℝ = ⟪x, euclidLin M y⟫_ℝ
  rw [← adjoint_inner_right, adjoint_euclidLin, hM]

private lemma starProjection_eq_of_mem_and_sub_orthogonal
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hmem : ∀ x, A x ∈ U) (horth : ∀ x, x - A x ∈ Uᗮ) : U.starProjection = A := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 : U.starProjection (A x) = A x := Submodule.starProjection_eq_self_iff.2 (hmem x)
  have h2 : U.starProjection (x - A x) = 0 :=
    LinearMap.mem_ker.1 (Submodule.ker_starProjection U ▸ horth x)
  conv_lhs => rw [(add_sub_cancel (A x) x).symm]
  rw [map_add, h1, h2, add_zero]

private lemma sqrt6_eq_mul : √(6 : ℝ) = √(2 : ℝ) * √(3 : ℝ) := by
  rw [← Real.sqrt_mul (by positivity)]; norm_num

/-! ### Subspaces $K$ and $L$, Orthogonal Complements, and Symmetric Subspace $S$ -/

/-- The line $K = \{x \in \mathbb{R}^3 : x_0 = x_1 = x_2\}$ in `EuclideanSpace ℝ (Fin 3)`. -/
def euclidK : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | x 0 = x 1 ∧ x 1 = x 2}
  zero_mem' := by simp
  add_mem' {x y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' c {x} hx := ⟨by simp [hx.1], by simp [hx.2]⟩

@[simp] theorem mem_euclidK_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ euclidK ↔ x 0 = x 1 ∧ x 1 = x 2 := Iff.rfl

/-- The plane $L = \{x \in \mathbb{R}^3 : x_0 = 0\}$ in `EuclideanSpace ℝ (Fin 3)`. -/
def euclidL : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | x 0 = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (x + y) 0 = 0; rw [PiLp.add_apply, show x 0 = 0 from hx, show y 0 = 0 from hy, add_zero]
  smul_mem' c {x} hx := by
    change (c • x) 0 = 0; rw [PiLp.smul_apply, show x 0 = 0 from hx, smul_zero]

@[simp] theorem mem_euclidL_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ euclidL ↔ x 0 = 0 := Iff.rfl

/-- The subspaces $K$ and $L$ have trivial intersection $K \cap L = \{0\}$. -/
theorem euclidK_inf_euclidL : euclidK ⊓ euclidL = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rcases Submodule.mem_inf.1 hx with ⟨⟨h01, h12⟩, h0⟩
  rw [mem_euclidL_iff] at h0
  exact (Submodule.mem_bot ℝ).2
    (euclid_vec_ext h0 (h01.symm.trans h0) (h12.symm.trans (h01.symm.trans h0)))

/-- The subspaces $K$ and $L$ span all of $\mathbb{R}^3$: $K + L = \mathbb{R}^3$. -/
theorem euclidK_sup_euclidL : euclidK ⊔ euclidL = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hxyz : euclidVec (x 0) (x 0) (x 0) + euclidVec 0 (x 1 - x 0) (x 2 - x 0) = x :=
    euclid_vec_ext (by simp) (by simp) (by simp)
  exact hxyz ▸ Submodule.add_mem_sup (by simp) (by simp)

/-- The line $K$ and the plane $L$ form a complementary pair (`IsCompl euclidK euclidL`). -/
theorem isCompl_euclidK_euclidL : IsCompl euclidK euclidL :=
  ⟨disjoint_iff.2 euclidK_inf_euclidL, codisjoint_iff.2 euclidK_sup_euclidL⟩

/-- The subspace $K$ is spanned by $(1, 1, 1)$ and has dimension $1$. -/
theorem finrank_euclidK : Module.finrank ℝ euclidK = 1 := by
  have hv0 : euclidVec 1 1 1 ≠ 0 := fun h ↦ by simpa using congr($h 0)
  have hspan : euclidK = Submodule.span ℝ {euclidVec 1 1 1} := by
    ext x; rw [mem_euclidK_iff, Submodule.mem_span_singleton]
    exact ⟨fun ⟨h01, h12⟩ ↦ ⟨x 0, euclid_vec_ext (by simp) (by simp [h01]) (by simp [h01, h12])⟩,
      fun ⟨c, hc⟩ ↦ hc ▸ by simp⟩
  rw [hspan, finrank_span_singleton hv0]

/-- The subspace $L$ has dimension $2$ in $\mathbb{R}^3$. -/
theorem finrank_euclidL : Module.finrank ℝ euclidL = 2 := by
  have htot := Submodule.finrank_sup_add_finrank_inf_eq euclidK euclidL
  rw [euclidK_sup_euclidL, euclidK_inf_euclidL, finrank_top, finrank_euclideanSpace_fin,
    finrank_bot, add_zero, finrank_euclidK] at htot
  omega

/-- The plane $L$ is not orthogonal to the line $K$. -/
theorem exists_inner_ne_zero_euclidK_euclidL :
    ∃ y ∈ euclidK, ∃ z ∈ euclidL, ⟪y, z⟫_ℝ ≠ 0 :=
  ⟨euclidVec 1 1 1, by simp, euclidVec 0 1 0, by simp, by rw [euclid_inner_eq]; norm_num⟩

/-- Explicit equation $K^\perp = \{x \in \mathbb{R}^3 : x_0 + x_1 + x_2 = 0\}$. -/
theorem euclidK_orthogonal (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ euclidKᗮ ↔ x 0 + x 1 + x 2 = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hx ↦ ?_, fun hsum y hy ↦ ?_⟩
  · have h := hx (euclidVec 1 1 1) (by simp); rw [euclid_inner_eq] at h; simpa [add_assoc] using h
  · rcases mem_euclidK_iff.1 hy with ⟨h01, h12⟩
    rw [euclid_inner_eq, ← h12, ← h01]; linear_combination y 0 * hsum

/-- Explicit equation $L^\perp = \{x \in \mathbb{R}^3 : x_1 = 0 \wedge x_2 = 0\}$. -/
theorem euclidL_orthogonal (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ euclidLᗮ ↔ x 1 = 0 ∧ x 2 = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hx ↦ ⟨?_, ?_⟩, fun ⟨hx1, hx2⟩ z hz ↦ ?_⟩
  · have h1 := hx (euclidVec 0 1 0) (by simp); rw [euclid_inner_eq] at h1; simpa using h1
  · have h2 := hx (euclidVec 0 0 1) (by simp); rw [euclid_inner_eq] at h2; simpa using h2
  · rw [mem_euclidL_iff] at hz; rw [euclid_inner_eq, hz, hx1, hx2]; ring

/-- The intersection $K \cap L^\perp$ is trivial: $K \cap L^\perp = \{0\}$. -/
theorem euclidK_inf_euclidL_orthogonal : euclidK ⊓ euclidLᗮ = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rcases Submodule.mem_inf.1 hx with ⟨hxK, hxL⟩
  rw [mem_euclidK_iff] at hxK; rw [euclidL_orthogonal] at hxL
  exact (Submodule.mem_bot ℝ).2 (euclid_vec_ext (hxK.1.trans hxL.1) hxL.1 hxL.2)

/-- Coordinate characterization $L \cap K^\perp = \{x \in \mathbb{R}^3 : x_0 = 0 \wedge
x_1 + x_2 = 0\}$. -/
theorem mem_euclidL_inf_euclidK_orthogonal_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ euclidL ⊓ euclidKᗮ ↔ x 0 = 0 ∧ x 1 + x 2 = 0 := by
  rw [Submodule.mem_inf, mem_euclidL_iff, euclidK_orthogonal]
  exact ⟨fun ⟨h0, hsum⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, h12⟩ ↦ ⟨h0, by linarith⟩⟩

/-- The intersection $L \cap K^\perp$ is one-dimensional. -/
theorem finrank_euclidL_inf_euclidK_orthogonal :
    Module.finrank ℝ ↥(euclidL ⊓ euclidKᗮ) = 1 := by
  have hw0 : euclidVec 0 1 (-1) ≠ 0 := fun h ↦ by simpa using congr($h 1)
  have hspan : euclidL ⊓ euclidKᗮ = Submodule.span ℝ {euclidVec 0 1 (-1)} := by
    ext x; rw [mem_euclidL_inf_euclidK_orthogonal_iff, Submodule.mem_span_singleton]
    exact ⟨fun ⟨h0, h12⟩ ↦ ⟨x 1, euclid_vec_ext (by simp [h0]) (by simp) (by simp; linarith)⟩,
      fun ⟨c, hc⟩ ↦ hc ▸ by simp⟩
  rw [hspan, finrank_span_singleton hw0]

/-- For the Euclidean pair $(K, L)$, the symmetric subspace reduces to $S = L \cap K^\perp$. -/
theorem symmSubspace_euclidK_euclidL :
    symmSubspace euclidK.starProjection euclidL.starProjection = euclidL ⊓ euclidKᗮ := by
  rw [symmSubspace_eq_sup euclidK euclidL isCompl_euclidK_euclidL,
    inf_comm euclidLᗮ euclidK, euclidK_inf_euclidL_orthogonal, bot_sup_eq,
    inf_comm euclidKᗮ euclidL]

/-- Coordinate characterization $S = \{x \in \mathbb{R}^3 : x_0 = 0 \wedge x_1 + x_2 = 0\}$. -/
theorem mem_symmSubspace_euclidK_euclidL_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ symmSubspace euclidK.starProjection euclidL.starProjection ↔
      x 0 = 0 ∧ x 1 + x 2 = 0 := by
  rw [symmSubspace_euclidK_euclidL, mem_euclidL_inf_euclidK_orthogonal_iff]

/-- The subspaces $K$ and $L$ are not in Halmos generic position. -/
theorem not_isGenericPair_euclidK_euclidL : ¬ IsGenericPair euclidK euclidL := by
  rw [← symmSubspace_eq_bot_iff_isGenericPair euclidK euclidL isCompl_euclidK_euclidL]
  intro hbot
  have hmem : euclidVec 0 1 (-1) ∈ symmSubspace euclidK.starProjection euclidL.starProjection := by
    rw [mem_symmSubspace_euclidK_euclidL_iff]; simp
  rw [hbot, Submodule.mem_bot] at hmem; simpa using congr($hmem 1)

/-! ### Explicit $3 \times 3$ Matrices of $P$, $Q$, $P - Q$, $T^2$, $T$, $T^{-1}$, and $J$ -/

/-- Matrix of the orthogonal projection $P$ onto $K$: all entries equal $1 / 3$. -/
def euclidMatP : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • euclidMat 1 1 1 1 1 1 1 1 1

/-- The orthogonal projection onto $K$ is represented by `euclidMatP`. -/
theorem starProjection_euclidK : euclidK.starProjection = euclidLin euclidMatP := by
  refine starProjection_eq_of_mem_and_sub_orthogonal euclidK (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [mem_euclidK_iff]; simp only [euclidLin_apply]; dsimp [euclidMatP, euclidMat]
    exact ⟨by ring, by ring⟩
  · rw [euclidK_orthogonal, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply]
    simp only [euclidLin_apply]; dsimp [euclidMatP, euclidMat]; ring

/-- Matrix $\mathrm{diag}(0, 1, 1)$ of the orthogonal projection $Q$ onto $L$. -/
def euclidMatQ : Matrix (Fin 3) (Fin 3) ℝ := euclidMat 0 0 0 0 1 0 0 0 1

/-- The orthogonal projection onto $L$ is represented by `euclidMatQ`. -/
theorem starProjection_euclidL : euclidL.starProjection = euclidLin euclidMatQ := by
  refine starProjection_eq_of_mem_and_sub_orthogonal euclidL (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [mem_euclidL_iff, euclidLin_apply]; dsimp [euclidMatQ, euclidMat]; ring
  · rw [euclidL_orthogonal, PiLp.sub_apply, PiLp.sub_apply]
    simp only [euclidLin_apply]; dsimp [euclidMatQ, euclidMat]; exact ⟨by ring, by ring⟩

/-- Explicit $3 \times 3$ matrix of $P - Q$. -/
def euclidMatPSubQ : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • euclidMat 1 1 1 1 (-2) 1 1 1 (-2)

/-- The difference of projections $P - Q$ is represented by `euclidMatPSubQ`. -/
theorem sub_starProjection_euclid :
    euclidK.starProjection - euclidL.starProjection = euclidLin euclidMatPSubQ := by
  rw [starProjection_euclidK, starProjection_euclidL, ← euclidLin_sub]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;>
    (dsimp [euclidMatP, euclidMatQ, euclidMatPSubQ, euclidMat]; norm_num)

/-- Explicit $3 \times 3$ matrix of $T^2 = (P - Q)^2$. -/
def euclidMatTSq : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • euclidMat 1 0 0 0 2 (-1) 0 (-1) 2

/-- The squared modulus $T^2$ is represented by `euclidMatTSq`. -/
theorem opT_sq_euclid :
    opT euclidK.starProjection euclidL.starProjection ^ 2 = euclidLin euclidMatTSq := by
  have hP : IsStarProjection euclidK.starProjection := isStarProjection_starProjection
  have hQ : IsStarProjection euclidL.starProjection := isStarProjection_starProjection
  rw [opT_sq_eq_sub_sq hP.isSelfAdjoint hQ.isSelfAdjoint, sub_starProjection_euclid,
    ← euclidLin_pow]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;>
    (rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
     dsimp [euclidMatPSubQ, euclidMatTSq, euclidMat]; norm_num)

/-- First orthonormal eigenvector $\mathbf{e}_1 = (1, 0, 0)$ of $T^2$ (eigenvalue $1 / 3$). -/
def euclidEig1 : EuclideanSpace ℝ (Fin 3) := euclidVec 1 0 0

/-- Second orthonormal eigenvector $\mathbf{e}_2 = \frac{1}{\sqrt{2}}(0, 1, -1)$ of $T^2$
(eigenvalue $1$). -/
def euclidEig2 : EuclideanSpace ℝ (Fin 3) := (1 / √(2 : ℝ)) • euclidVec 0 1 (-1)

/-- Third orthonormal eigenvector $\mathbf{e}_3 = \frac{1}{\sqrt{2}}(0, 1, 1)$ of $T^2$
(eigenvalue $1 / 3$). -/
def euclidEig3 : EuclideanSpace ℝ (Fin 3) := (1 / √(2 : ℝ)) • euclidVec 0 1 1

/-- Indexed family $(\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3)$ of orthonormal eigenvectors of
$T^2$. -/
def euclidEig : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩ => euclidEig1
  | ⟨1, _⟩ => euclidEig2
  | ⟨2, _⟩ => euclidEig3

/-- The vectors $(\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3)$ form an orthonormal family in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem orthonormal_euclidEig : Orthonormal ℝ euclidEig := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
    (rw [euclid_inner_eq]; dsimp [euclidEig, euclidEig1, euclidEig2, euclidEig3, euclidVec]
     field_simp; try rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
     norm_num)

/-- Eigenvalue equations $T^2 \mathbf{e}_1 = \frac{1}{3} \mathbf{e}_1$,
$T^2 \mathbf{e}_2 = \mathbf{e}_2$, and $T^2 \mathbf{e}_3 = \frac{1}{3} \mathbf{e}_3$. -/
theorem opT_sq_euclid_apply_eig :
    let P := euclidK.starProjection
    let Q := euclidL.starProjection
    (opT P Q ^ 2) euclidEig1 = (1 / 3 : ℝ) • euclidEig1 ∧
      (opT P Q ^ 2) euclidEig2 = euclidEig2 ∧
      (opT P Q ^ 2) euclidEig3 = (1 / 3 : ℝ) • euclidEig3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [opT_sq_euclid]; refine euclid_vec_ext ?_ ?_ ?_ <;>
      (rw [euclidLin_apply]; dsimp [euclidMatTSq, euclidMat, euclidEig1, euclidEig2, euclidEig3,
        euclidVec]; ring))

/-- Explicit $3 \times 3$ matrix of the positive operator $T = \sqrt{T^2}$. -/
def euclidMatT : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (2 * √(3 : ℝ))) •
    euclidMat 2 0 0 0 (1 + √(3 : ℝ)) (1 - √(3 : ℝ)) 0 (1 - √(3 : ℝ)) (1 + √(3 : ℝ))

private lemma isPositive_euclidLin_euclidMatT : (euclidLin euclidMatT).IsPositive := by
  have hsymm : euclidMatT.transpose = euclidMatT := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨isSymmetric_euclidLin_of_transpose_eq hsymm, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, RCLike.re_to_real]
  have hquad : ⟪euclidLin euclidMatT x, x⟫_ℝ =
      (2 * x 0 ^ 2 + (x 1 + x 2) ^ 2 + √(3 : ℝ) * (x 1 - x 2) ^ 2) / (2 * √(3 : ℝ)) := by
    rw [euclid_inner_eq]; simp only [euclidLin_apply]; dsimp [euclidMatT, euclidMat]
    field_simp; ring
  rw [hquad]; positivity

/-- The positive modulus $T = |P - Q|$ is represented by `euclidMatT`. -/
theorem opT_euclid :
    opT euclidK.starProjection euclidL.starProjection = euclidLin euclidMatT := by
  have hP : IsStarProjection euclidK.starProjection := isStarProjection_starProjection
  have hQ : IsStarProjection euclidL.starProjection := isStarProjection_starProjection
  rw [opT_def]; refine (eq_modulus_iff.2 ⟨isPositive_euclidLin_euclidMatT, ?_⟩).symm
  have hsub : (euclidK.starProjection - euclidL.starProjection)† =
      euclidK.starProjection - euclidL.starProjection := hP.isSelfAdjoint.sub hQ.isSelfAdjoint
  change euclidLin euclidMatT ^ 2 = (euclidK.starProjection - euclidL.starProjection)† *
    (euclidK.starProjection - euclidL.starProjection)
  rw [hsub, ← sq, ← opT_sq_eq_sub_sq hP.isSelfAdjoint hQ.isSelfAdjoint, opT_sq_euclid,
    ← euclidLin_pow]
  congr 1; ext i j; fin_cases i <;> fin_cases j
  all_goals
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    dsimp [euclidMatT, euclidMatTSq, euclidMat]; field_simp
  all_goals ring_nf
  all_goals rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]; ring

/-- Explicit $3 \times 3$ matrix of the inverse $T^{-1}$. -/
def euclidMatTInv : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) •
    euclidMat (2 * √(3 : ℝ)) 0 0 0 (1 + √(3 : ℝ)) (-1 + √(3 : ℝ)) 0 (-1 + √(3 : ℝ)) (1 + √(3 : ℝ))

private lemma euclidMatT_mul_euclidMatTInv :
    euclidMatT * euclidMatTInv = 1 ∧ euclidMatTInv * euclidMatT = 1 := by
  refine ⟨?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_three]
     dsimp [euclidMatT, euclidMatTInv, euclidMat, Matrix.one_apply]; field_simp; ring))

/-- Two-sided inverse identities `T * T⁻¹ = 1` and `T⁻¹ * T = 1` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem euclidLin_euclidMatT_mul_inv :
    euclidLin euclidMatT * euclidLin euclidMatTInv = 1 ∧
      euclidLin euclidMatTInv * euclidLin euclidMatT = 1 := by
  rw [← euclidLin_mul, ← euclidLin_mul, euclidMatT_mul_euclidMatTInv.1,
    euclidMatT_mul_euclidMatTInv.2, euclidLin_one]
  exact ⟨rfl, rfl⟩

/-- The inverse of $T$ equals `euclidLin euclidMatTInv`. -/
theorem inv_opT_euclid :
    Ring.inverse (opT euclidK.starProjection euclidL.starProjection) =
      euclidLin euclidMatTInv := by
  rw [opT_euclid]
  exact Ring.inverse_unit
    ⟨euclidLin euclidMatT, euclidLin euclidMatTInv,
      euclidLin_euclidMatT_mul_inv.1, euclidLin_euclidMatT_mul_inv.2⟩

/-- Eigenvalue equations $T^{-1} \mathbf{e}_1 = \sqrt{3}\,\mathbf{e}_1$,
$T^{-1} \mathbf{e}_2 = \mathbf{e}_2$, and $T^{-1} \mathbf{e}_3 = \sqrt{3}\,\mathbf{e}_3$. -/
theorem inv_opT_euclid_apply_eig :
    let P := euclidK.starProjection
    let Q := euclidL.starProjection
    Ring.inverse (opT P Q) euclidEig1 = √(3 : ℝ) • euclidEig1 ∧
      Ring.inverse (opT P Q) euclidEig2 = euclidEig2 ∧
      Ring.inverse (opT P Q) euclidEig3 = √(3 : ℝ) • euclidEig3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inv_opT_euclid]; refine euclid_vec_ext ?_ ?_ ?_ <;>
      (rw [euclidLin_apply]; dsimp [euclidMatTInv, euclidMat, euclidEig1, euclidVec]; ring)
  · rw [inv_opT_euclid]; refine euclid_vec_ext ?_ ?_ ?_
    all_goals
      rw [euclidLin_apply]; dsimp [euclidMatTInv, euclidMat, euclidEig2, euclidVec]; ring
  · rw [inv_opT_euclid]; refine euclid_vec_ext ?_ ?_ ?_
    all_goals
      rw [euclidLin_apply]; dsimp [euclidMatTInv, euclidMat, euclidEig3, euclidVec]; ring

/-- Spectral expansion $T^{-1} x = \sqrt{3}\langle \mathbf{e}_1, x\rangle \mathbf{e}_1 +
\langle \mathbf{e}_2, x\rangle \mathbf{e}_2 + \sqrt{3}\langle \mathbf{e}_3, x\rangle \mathbf{e}_3$
(`kms24v5.tex`, Section 2.8, line 1079). -/
theorem inv_opT_euclid_spectral (x : EuclideanSpace ℝ (Fin 3)) :
    Ring.inverse (opT euclidK.starProjection euclidL.starProjection) x =
      (√(3 : ℝ) * ⟪euclidEig1, x⟫_ℝ) • euclidEig1 +
        ⟪euclidEig2, x⟫_ℝ • euclidEig2 +
        (√(3 : ℝ) * ⟪euclidEig3, x⟫_ℝ) • euclidEig3 := by
  rw [inv_opT_euclid]; refine euclid_vec_ext ?_ ?_ ?_
  · rw [euclidLin_apply, euclid_inner_eq, euclid_inner_eq, euclid_inner_eq]
    dsimp [euclidMatTInv, euclidMat, euclidEig1, euclidEig2, euclidEig3, euclidVec]
    ring
  · rw [euclidLin_apply, euclid_inner_eq, euclid_inner_eq, euclid_inner_eq]
    dsimp [euclidMatTInv, euclidMat, euclidEig1, euclidEig2, euclidEig3, euclidVec]
    field_simp
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    ring
  · rw [euclidLin_apply, euclid_inner_eq, euclid_inner_eq, euclid_inner_eq]
    dsimp [euclidMatTInv, euclidMat, euclidEig1, euclidEig2, euclidEig3, euclidVec]
    field_simp
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    ring

/-- Explicit $3 \times 3$ matrix of the conjugation isometry $J = (P - Q) T^{-1}$. -/
def euclidMatJ : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 6 : ℝ) • euclidMat
    (2 * √(3 : ℝ)) (2 * √(3 : ℝ)) (2 * √(3 : ℝ))
    (2 * √(3 : ℝ)) (-3 - √(3 : ℝ)) (3 - √(3 : ℝ))
    (2 * √(3 : ℝ)) (3 - √(3 : ℝ)) (-3 - √(3 : ℝ))

/-- The conjugation isometry $J$ is represented by `euclidMatJ`. -/
theorem opJ_euclid :
    opJ euclidK.starProjection euclidL.starProjection = euclidLin euclidMatJ := by
  let P := euclidK.starProjection; let Q := euclidL.starProjection
  have hJT : opJ P Q * euclidLin euclidMatT = euclidLin euclidMatPSubQ := by
    rw [← opT_euclid, opJ_mul_opT, sub_starProjection_euclid]
  calc
    opJ P Q = (opJ P Q * euclidLin euclidMatT) * euclidLin euclidMatTInv := by
      rw [mul_assoc, euclidLin_euclidMatT_mul_inv.1, mul_one]
    _ = euclidLin (euclidMatPSubQ * euclidMatTInv) := by rw [hJT, ← euclidLin_mul]
    _ = euclidLin euclidMatJ := by
      congr 1; ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_three]
         dsimp [euclidMatPSubQ, euclidMatTInv, euclidMatJ, euclidMat]; ring)

/-- Verification that `euclidLin euclidMatJ` is self-adjoint ($J^\dagger = J$) and involutive
($J^2 = 1$). -/
theorem euclidMatJ_selfAdjoint_and_sq :
    (euclidLin euclidMatJ)† = euclidLin euclidMatJ ∧ euclidLin euclidMatJ ^ 2 = 1 := by
  have hP : IsStarProjection euclidK.starProjection := isStarProjection_starProjection
  have hQ : IsStarProjection euclidL.starProjection := isStarProjection_starProjection
  rw [← opJ_euclid]
  exact ⟨adjoint_opJ hP.isSelfAdjoint hQ.isSelfAdjoint,
    opJ_sq_eq_one euclidK euclidL isCompl_euclidK_euclidL⟩

/-- Verification of $T J = P - Q$ and $J T = P - Q$ on the explicit matrices. -/
theorem euclidMatT_comm_euclidMatJ :
    euclidLin euclidMatT * euclidLin euclidMatJ = euclidLin euclidMatPSubQ ∧
      euclidLin euclidMatJ * euclidLin euclidMatT = euclidLin euclidMatPSubQ := by
  have hP : IsStarProjection euclidK.starProjection := isStarProjection_starProjection
  have hQ : IsStarProjection euclidL.starProjection := isStarProjection_starProjection
  rw [← opT_euclid, ← opJ_euclid, ← sub_starProjection_euclid]
  exact ⟨opT_mul_opJ hP.isSelfAdjoint hQ.isSelfAdjoint, opJ_mul_opT _ _⟩

/-! ### Explicit $3 \times 3$ Matrices of $P + Q - 1$, $C^2$, $C$, $K$, $K^2$, and $J K$ -/

/-- Explicit $3 \times 3$ matrix of $P + Q - 1$. -/
def euclidMatPAddQSubOne : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • euclidMat (-2) 1 1 1 1 1 1 1 1

/-- The operator $P + Q - 1$ is represented by `euclidMatPAddQSubOne`. -/
theorem add_starProjection_sub_one_euclid :
    euclidK.starProjection + euclidL.starProjection - 1 = euclidLin euclidMatPAddQSubOne := by
  rw [starProjection_euclidK, starProjection_euclidL, ← euclidLin_one, ← euclidLin_add,
    ← euclidLin_sub]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;>
    (dsimp [euclidMatP, euclidMatQ, euclidMatPAddQSubOne, euclidMat, Matrix.one_apply]; norm_num)

/-- Explicit $3 \times 3$ matrix of $C^2 = (P + Q - 1)^2$. -/
def euclidMatCSq : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • euclidMat 2 0 0 0 1 1 0 1 1

/-- The squared modulus $C^2 = (P + Q - 1)^2$ is represented by `euclidMatCSq`. -/
theorem opC_sq_euclid :
    opC euclidK.starProjection euclidL.starProjection ^ 2 = euclidLin euclidMatCSq := by
  have hP : IsStarProjection euclidK.starProjection := isStarProjection_starProjection
  have hQ : IsStarProjection euclidL.starProjection := isStarProjection_starProjection
  rw [opC_sq_eq_add_sub_one_sq hP.isSelfAdjoint hQ.isSelfAdjoint,
    add_starProjection_sub_one_euclid, ← euclidLin_pow]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;>
    (rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
     dsimp [euclidMatPAddQSubOne, euclidMatCSq, euclidMat]; norm_num)

/-- Explicit $3 \times 3$ matrix of the positive operator $C = \sqrt{C^2}$. -/
def euclidMatC : Matrix (Fin 3) (Fin 3) ℝ := (1 / √(6 : ℝ)) • euclidMat 2 0 0 0 1 1 0 1 1

private lemma isPositive_euclidLin_euclidMatC : (euclidLin euclidMatC).IsPositive := by
  have hsymm : euclidMatC.transpose = euclidMatC := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨isSymmetric_euclidLin_of_transpose_eq hsymm, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, RCLike.re_to_real]
  have hquad : ⟪euclidLin euclidMatC x, x⟫_ℝ =
      (2 * x 0 ^ 2 + (x 1 + x 2) ^ 2) / √(6 : ℝ) := by
    rw [euclid_inner_eq]; simp only [euclidLin_apply]; dsimp [euclidMatC, euclidMat]
    field_simp; ring
  rw [hquad]; positivity

/-- The positive modulus $C = |P + Q - 1|$ is represented by `euclidMatC`. -/
theorem opC_euclid :
    opC euclidK.starProjection euclidL.starProjection = euclidLin euclidMatC := by
  have hP : IsStarProjection euclidK.starProjection := isStarProjection_starProjection
  have hQ : IsStarProjection euclidL.starProjection := isStarProjection_starProjection
  rw [opC_def]; refine (eq_modulus_iff.2 ⟨isPositive_euclidLin_euclidMatC, ?_⟩).symm
  have hcomb : (euclidK.starProjection + euclidL.starProjection - 1)† =
      euclidK.starProjection + euclidL.starProjection - 1 :=
    (hP.isSelfAdjoint.add hQ.isSelfAdjoint).sub (IsSelfAdjoint.one _)
  change euclidLin euclidMatC ^ 2 = (euclidK.starProjection + euclidL.starProjection - 1)† *
    (euclidK.starProjection + euclidL.starProjection - 1)
  rw [hcomb, ← sq, ← opC_sq_eq_add_sub_one_sq hP.isSelfAdjoint hQ.isSelfAdjoint, opC_sq_euclid,
    ← euclidLin_pow]
  congr 1; ext i j; fin_cases i <;> fin_cases j
  all_goals
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    dsimp [euclidMatC, euclidMatCSq, euclidMat]; field_simp
  all_goals rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6)]; ring

/-- Explicit $3 \times 3$ matrix of the partial isometry $K$ in $P + Q - 1 = K C$. -/
def euclidMatK : Matrix (Fin 3) (Fin 3) ℝ := (1 / √(6 : ℝ)) • euclidMat (-2) 1 1 1 1 1 1 1 1

/-- The partial isometry $K$ is represented by `euclidMatK`. -/
theorem opK_euclid :
    opK euclidK.starProjection euclidL.starProjection = euclidLin euclidMatK := by
  rw [opK_def]
  refine ((euclidK.starProjection + euclidL.starProjection - 1).eq_polarFactor ?_ ?_).symm
  · change euclidLin euclidMatK *
        (euclidK.starProjection + euclidL.starProjection - 1).modulus =
      euclidK.starProjection + euclidL.starProjection - 1
    rw [← opC_def, opC_euclid, add_starProjection_sub_one_euclid, ← euclidLin_mul]
    congr 1; ext i j; fin_cases i <;> fin_cases j
    all_goals
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      dsimp [euclidMatK, euclidMatC, euclidMatPAddQSubOne, euclidMat]; field_simp
    all_goals rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6)]; ring
  · intro x hx
    have hx0 : (euclidK.starProjection + euclidL.starProjection - 1) x = 0 :=
      LinearMap.mem_ker.1 hx
    have hscale : euclidLin euclidMatK =
        (3 / √(6 : ℝ)) • (euclidK.starProjection + euclidL.starProjection - 1) := by
      rw [add_starProjection_sub_one_euclid, ← euclidLin_smul]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;>
        (dsimp [euclidMatK, euclidMatPAddQSubOne, euclidMat]; ring)
    rw [hscale, smul_apply, hx0, smul_zero]

/-- Action of $K$ on $\mathbf{e}_1$: $K \mathbf{e}_1 = \frac{1}{\sqrt{6}}(-2, 1, 1)$. -/
theorem opK_euclid_apply_eig1 :
    opK euclidK.starProjection euclidL.starProjection euclidEig1 =
      (1 / √(6 : ℝ)) • euclidVec (-2) 1 1 := by
  rw [opK_euclid]; refine euclid_vec_ext ?_ ?_ ?_ <;>
    (rw [euclidLin_apply]; dsimp [euclidMatK, euclidMat, euclidEig1, euclidVec]; ring)

/-- Action of $K$ on $\mathbf{e}_2$: $K \mathbf{e}_2 = 0$. -/
theorem opK_euclid_apply_eig2 :
    opK euclidK.starProjection euclidL.starProjection euclidEig2 = 0 := by
  rw [opK_euclid]; refine euclid_vec_ext ?_ ?_ ?_ <;>
    (rw [euclidLin_apply]; dsimp [euclidMatK, euclidMat, euclidEig2, euclidVec]; ring)

/-- Action of $K$ on $\mathbf{e}_3$: $K \mathbf{e}_3 = \frac{1}{\sqrt{3}}(1, 1, 1)$. -/
theorem opK_euclid_apply_eig3 :
    opK euclidK.starProjection euclidL.starProjection euclidEig3 =
      (1 / √(3 : ℝ)) • euclidVec 1 1 1 := by
  rw [opK_euclid]; refine euclid_vec_ext ?_ ?_ ?_
  all_goals
    rw [euclidLin_apply]; dsimp [euclidMatK, euclidMat, euclidEig3, euclidVec]
    rw [sqrt6_eq_mul]; field_simp; rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]; ring

/-- Explicit $3 \times 3$ matrix of $K^2 = P_{S^\perp}$. -/
def euclidMatKSq : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • euclidMat 2 0 0 0 1 1 0 1 1

/-- The operator $K^2$ is represented by `euclidMatKSq`. -/
theorem opK_sq_euclid :
    opK euclidK.starProjection euclidL.starProjection ^ 2 = euclidLin euclidMatKSq := by
  rw [opK_euclid, ← euclidLin_pow]
  congr 1; ext i j; fin_cases i <;> fin_cases j
  all_goals
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    dsimp [euclidMatK, euclidMatKSq, euclidMat]; field_simp
  all_goals rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6)]; ring

/-- The orthogonal projection onto $S^\perp$ equals `euclidLin euclidMatKSq`. -/
theorem starProjection_symmSubspace_orthogonal_euclid :
    (symmSubspace euclidK.starProjection euclidL.starProjection)ᗮ.starProjection =
      euclidLin euclidMatKSq := by
  have hP : IsStarProjection euclidK.starProjection := isStarProjection_starProjection
  have hQ : IsStarProjection euclidL.starProjection := isStarProjection_starProjection
  rw [← opK_sq_eq_symmSubspace_orthogonal_starProjection hP hQ, opK_sq_euclid]

/-- The orthogonal complement $S^\perp$ of the symmetric subspace is spanned by $\mathbf{e}_1$ and
$\mathbf{e}_3$. -/
theorem symmSubspace_orthogonal_euclid_eq_span :
    (symmSubspace euclidK.starProjection euclidL.starProjection)ᗮ =
      Submodule.span ℝ {euclidEig1, euclidEig3} := by
  ext x; rw [Submodule.mem_orthogonal]
  refine ⟨fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
  · have hmem2 : euclidVec 0 1 (-1) ∈
        symmSubspace euclidK.starProjection euclidL.starProjection := by
      rw [mem_symmSubspace_euclidK_euclidL_iff]; simp
    have h12 : x 1 = x 2 := by
      have h0 := hx (euclidVec 0 1 (-1)) hmem2
      rw [euclid_inner_eq] at h0; simp at h0; linarith
    have hdecomp : x = x 0 • euclidEig1 + (√(2 : ℝ) * x 1) • euclidEig3 := by
      refine euclid_vec_ext ?_ ?_ ?_
      · dsimp [euclidEig1, euclidEig3, euclidVec]; ring
      · dsimp [euclidEig1, euclidEig3, euclidVec]; field_simp; ring
      · dsimp [euclidEig1, euclidEig3, euclidVec]; rw [← h12]; field_simp; ring
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [mem_symmSubspace_euclidK_euclidL_iff] at hy
    rcases Submodule.mem_span_pair.1 hx with ⟨a, b, rfl⟩
    rw [euclid_inner_eq]; dsimp [euclidEig1, euclidEig3, euclidVec]
    rw [hy.1, show y 2 = -y 1 by linarith [hy.2]]; ring

/-- Explicit $3 \times 3$ skew-symmetric matrix of $J K$. -/
def euclidMatJK : Matrix (Fin 3) (Fin 3) ℝ := (1 / √(2 : ℝ)) • euclidMat 0 1 1 (-1) 0 0 (-1) 0 0

/-- The product $J K$ is represented by `euclidMatJK`. -/
theorem opJ_mul_opK_euclid :
    opJ euclidK.starProjection euclidL.starProjection *
      opK euclidK.starProjection euclidL.starProjection = euclidLin euclidMatJK := by
  rw [opJ_euclid, opK_euclid, ← euclidLin_mul]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_three]
     dsimp [euclidMatJ, euclidMatK, euclidMatJK, euclidMat]; rw [sqrt6_eq_mul]; field_simp; ring)

/-- The product $J K$ is anti-Hermitian (skew-adjoint): $(J K)^\dagger = -J K$. -/
theorem adjoint_opJ_mul_opK_euclid :
    (opJ euclidK.starProjection euclidL.starProjection *
      opK euclidK.starProjection euclidL.starProjection)† =
      -(opJ euclidK.starProjection euclidL.starProjection *
        opK euclidK.starProjection euclidL.starProjection) := by
  rw [opJ_mul_opK_euclid, adjoint_euclidLin, ← euclidLin_neg]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> (dsimp [euclidMatJK, euclidMat]; ring)

/-! ### Explicit $3 \times 3$ Matrices of $(P + Q)^{-1}$, $S$, and $\Delta$ -/

/-- Explicit $3 \times 3$ matrix of $(P + Q)^{-1}$. -/
def euclidMatPAddQInv : Matrix (Fin 3) (Fin 3) ℝ := euclidMat 5 (-1) (-1) (-1) 1 0 (-1) 0 1

/-- The inverse $(P + Q)^{-1}$ is represented by `euclidMatPAddQInv`. -/
theorem inv_add_starProjection_euclid :
    Ring.inverse (euclidK.starProjection + euclidL.starProjection) =
      euclidLin euclidMatPAddQInv := by
  have h1 :
      (euclidK.starProjection + euclidL.starProjection) * euclidLin euclidMatPAddQInv = 1 := by
    rw [starProjection_euclidK, starProjection_euclidL, ← euclidLin_add, ← euclidLin_mul,
      ← euclidLin_one]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_three]
       dsimp [euclidMatP, euclidMatQ, euclidMatPAddQInv, euclidMat, Matrix.one_apply]; norm_num)
  have h2 :
      euclidLin euclidMatPAddQInv * (euclidK.starProjection + euclidL.starProjection) = 1 := by
    rw [starProjection_euclidK, starProjection_euclidL, ← euclidLin_add, ← euclidLin_mul,
      ← euclidLin_one]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_three]
       dsimp [euclidMatP, euclidMatQ, euclidMatPAddQInv, euclidMat, Matrix.one_apply]; norm_num)
  exact Ring.inverse_unit
    ⟨euclidK.starProjection + euclidL.starProjection, euclidLin euclidMatPAddQInv, h1, h2⟩

/-- Explicit $3 \times 3$ matrix of the Tomita involution $S = (P - Q)(P + Q)^{-1}$. -/
def euclidMatS : Matrix (Fin 3) (Fin 3) ℝ := euclidMat 1 0 0 2 (-1) 0 2 0 (-1)

/-- The Tomita involution $S$ for $(K, L)$ is represented by `euclidMatS`. -/
theorem tomitaS_euclid :
    tomitaS euclidK euclidL isCompl_euclidK_euclidL = euclidLin euclidMatS := by
  rw [tomitaS_eq_sub_mul_inv_add euclidK euclidL isCompl_euclidK_euclidL,
    sub_starProjection_euclid, inv_add_starProjection_euclid, ← euclidLin_mul]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_three]
     dsimp [euclidMatPSubQ, euclidMatPAddQInv, euclidMatS, euclidMat]; norm_num)

/-- Explicit $3 \times 3$ matrix of the modular operator $\Delta = S^\dagger S$. -/
def euclidMatDelta : Matrix (Fin 3) (Fin 3) ℝ := euclidMat 9 (-2) (-2) (-2) 1 0 (-2) 0 1

/-- The modular operator $\Delta$ for $(K, L)$ is represented by `euclidMatDelta`. -/
theorem modularDelta_euclid :
    modularDelta euclidK euclidL isCompl_euclidK_euclidL = euclidLin euclidMatDelta := by
  rw [← adjoint_tomitaS_mul_self euclidK euclidL isCompl_euclidK_euclidL,
    tomitaS_euclid, adjoint_euclidLin, ← euclidLin_mul]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_three]
     dsimp [euclidMatS, euclidMatDelta, euclidMat]; norm_num)

/-! ### Counterexample to the Asymmetric $C^2$ Expression in Section 2.2 -/

/-- Concrete counterexample on $\mathbb{R}^3$ showing that for the complementary orthogonal
projections $P = K.\mathrm{starProjection}$ and $Q = L.\mathrm{starProjection}$,
$C^2 \ne P Q P + (1 - Q)(1 - P)(1 - Q)$ (`kms24v5.tex`, Section 2.2, line 262). -/
theorem euclid_opC_sq_ne_asymmetric_sandwich :
    let P := euclidK.starProjection
    let Q := euclidL.starProjection
    opC P Q ^ 2 ≠ P * Q * P + (1 - Q) * (1 - P) * (1 - Q) := by
  intro P Q h
  change opC euclidK.starProjection euclidL.starProjection ^ 2 =
    euclidK.starProjection * euclidL.starProjection * euclidK.starProjection +
      (1 - euclidL.starProjection) * (1 - euclidK.starProjection) *
        (1 - euclidL.starProjection) at h
  rw [opC_sq_euclid, starProjection_euclidK, starProjection_euclidL] at h
  have hmat : euclidLin euclidMatCSq =
      euclidLin (euclidMatP * euclidMatQ * euclidMatP +
        (1 - euclidMatQ) * (1 - euclidMatP) * (1 - euclidMatQ)) := by
    simpa only [← euclidLin_one, ← euclidLin_sub, ← euclidLin_mul, ← euclidLin_add] using h
  have h01 := congr_fun (congr_fun (euclidLin_injective hmat) 0) 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    Fin.sum_univ_three] at h01
  dsimp [euclidMatCSq, euclidMatP, euclidMatQ, euclidMat] at h01
  norm_num at h01

/-- Universal negation showing that the asymmetric formula
$C^2 = P Q P + (1 - Q)(1 - P)(1 - Q)$ (`kms24v5.tex`, Section 2.2, line 262) does not hold for
all pairs of orthogonal projections on real Hilbert spaces. -/
theorem not_forall_opC_sq_eq_asymmetric_sandwich :
    ¬ ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (P Q : V →L[ℝ] V),
      IsStarProjection P → IsStarProjection Q →
        opC P Q ^ 2 = P * Q * P + (1 - Q) * (1 - P) * (1 - Q) := by
  intro h
  exact euclid_opC_sq_ne_asymmetric_sandwich
    (h (EuclideanSpace ℝ (Fin 3)) euclidK.starProjection euclidL.starProjection
      isStarProjection_starProjection isStarProjection_starProjection)

/-- Universal negation showing that the asymmetric formula
$C^2 = P Q P + (1 - Q)(1 - P)(1 - Q)$ (`kms24v5.tex`, Section 2.2, line 262) fails even when
restricted to orthogonal projections onto pairs of complementary nontrivial subspaces of
finite-dimensional real inner product spaces. -/
theorem not_forall_finiteDimensional_isCompl_opC_sq_eq_asymmetric_sandwich :
    ¬ ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (K L : Submodule ℝ V), IsCompl K L → K ≠ ⊥ → L ≠ ⊥ →
        opC K.starProjection L.starProjection ^ 2 =
          K.starProjection * L.starProjection * K.starProjection +
            (1 - L.starProjection) * (1 - K.starProjection) * (1 - L.starProjection) := by
  intro h
  have hK : euclidK ≠ ⊥ := fun hbot ↦ by
    have hf := finrank_euclidK
    rw [hbot, finrank_bot] at hf
    exact one_ne_zero hf.symm
  have hL : euclidL ≠ ⊥ := fun hbot ↦ by
    have hf := finrank_euclidL
    rw [hbot, finrank_bot] at hf
    exact OfNat.ofNat_ne_zero 2 hf.symm
  exact euclid_opC_sq_ne_asymmetric_sandwich
    (h (EuclideanSpace ℝ (Fin 3)) euclidK euclidL isCompl_euclidK_euclidL hK hL)

end Papers.arxiv_2501_04010
