module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungwoo Jeong, Alex Townsend, Christopher
   Wang, "Convergence of pivoted Cholesky for Lipschitz kernels", arXiv:2509.13582 (v3),
   https://arxiv.org/abs/2509.13582. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13582.CompletePivoting

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Convergence of Pivoted Cholesky under Other Pivoting Strategies

Formalization of Section 4 of Jeong, Townsend, and Wang
(`arXiv:2509.13582v3`):

1. **Block determinant Schur identity (`det_kernelGramMatrix_snoc`,
   `det_kernelGramMatrix_remove_eq`)**:
   $\det(K_{Z \cup \{y\}}) = \det(K_Z)\,R_Z(y, y)$ and single-pivot replacement identities.
2. **Global and local maximum volume pivoting (`IsGlobalMaxVolPivots`, `IsLocalMaxVolPivots`,
   `residualSupNorm_le_of_localMaxVol`, `residualSupNorm_le_of_globalMaxVol`)**:
   $\|R_n\|_\infty \le \frac{8LR}{n^{1/d} - 1}$ for $n \ge 2$ under global or local maximum
   volume pivoting.
3. **Complete pivoting with mistakes (`IsDeltaCompletePivoting`,
   `residualSupNorm_le_of_deltaCompletePivoting`)**:
   $\|R_n\|_\infty \le \frac{8LR}{\delta(n^{1/d} - 1)}$ for $\delta$-complete pivoting
   ($0 < \delta \le 1$).
4. **Discrete pivoting on an $\eta$-net (`IsEtaNet`, `residualSupNorm_le_four_mul_eta_add_infDist`,
   `residualSupNorm_le_four_mul_eta_add_diag_of_diagLip`, `isDeltaCompletePivoting_of_grid_capture`,
   `residualSupNorm_le_of_discretePivoting`)**:
   grid capture bounds on an $\eta$-net $G \subseteq \Omega$ and reduction to $\delta$-complete
   pivoting when $4L\eta \le (1 - \delta)\|R_k\|_\infty$.

## Main declarations

* `Papers.arxiv_2509_13582.det_kernelGramMatrix_snoc`,
  `Papers.arxiv_2509_13582.det_kernelGramMatrix_remove_eq`
* `Papers.arxiv_2509_13582.IsGlobalMaxVolPivots`,
  `Papers.arxiv_2509_13582.IsLocalMaxVolPivots`,
  `Papers.arxiv_2509_13582.IsGlobalMaxVolPivots.isLocalMaxVolPivots`,
  `Papers.arxiv_2509_13582.residualSupNorm_le_of_localMaxVol`,
  `Papers.arxiv_2509_13582.residualSupNorm_le_of_globalMaxVol`
* `Papers.arxiv_2509_13582.IsDeltaCompletePivoting`,
  `Papers.arxiv_2509_13582.residualSupNorm_le_of_deltaCompletePivoting`
* `Papers.arxiv_2509_13582.IsEtaNet`,
  `Papers.arxiv_2509_13582.residualSupNorm_le_four_mul_eta_add_infDist`,
  `Papers.arxiv_2509_13582.residualSupNorm_le_four_mul_eta_add_diag_of_diagLip`,
  `Papers.arxiv_2509_13582.isDeltaCompletePivoting_of_grid_capture`,
  `Papers.arxiv_2509_13582.residualSupNorm_le_of_discretePivoting`

## Source correspondence

`main.tex` (`arXiv:2509.13582v3`), Section 4:
* Section 4.1, Corollary 4.1:
  `det_kernelGramMatrix_snoc`, `det_kernelGramMatrix_remove_eq`, `IsGlobalMaxVolPivots`,
  `IsLocalMaxVolPivots`, `residualSupNorm_le_of_localMaxVol`,
  `residualSupNorm_le_of_globalMaxVol`.
* Section 4.2, Corollary 4.2:
  `IsDeltaCompletePivoting`, `residualSupNorm_le_of_deltaCompletePivoting`.
* Section 4.3: `IsEtaNet`,
  `residualSupNorm_le_four_mul_eta_add_infDist`,
  `residualSupNorm_le_four_mul_eta_add_diag_of_diagLip`,
  `isDeltaCompletePivoting_of_grid_capture`, `residualSupNorm_le_of_discretePivoting`.

## Formalization notes

* In Section 4.3 (`\label{sec:discretepivoting}`, `main.tex:399-401`), combining
  $M \le 4L\,\mathrm{dist}(x_\star, Z_{i-1}) \le 4L\eta + 4L\,\mathrm{dist}(y, Z_{i-1})$ with
  $R_{i-1}(y, y) \le 4L\,\mathrm{dist}(y, Z_{i-1})$ does not imply
  $M \le 4L\eta + R_{i-1}(y, y)$ because both inequalities bound the left-hand side from above
  by $4L\,\mathrm{dist}(y, Z_{i-1})$. On $\Omega = \{-10, 0, 1\} \subset \mathbb{R}$ with
  $1$-net $G = \{-10, 0\}$, $L = 1$, $z_0 = -10$, and the strictly positive definite
  diagonal-$1$-Lipschitz kernel $K$ having diagonal $10^4$ and off-diagonal entries
  $K(-10, 0) = 9999$, $K(-10, 1) = 9996.1$, and $K(0, 1) = 9999$, one obtains
  $R_1(1, 1) = 7.798479 > 5.9999 = 4L\eta + R_1(0, 0) = \max_{y \in G} (4L\eta + R_1(y, y))$.
  We prove the unconditional bound $\|R_m\|_\infty \le 4L\eta + 4L\,h_{Z_m, G}$
  (`residualSupNorm_le_four_mul_eta_add_infDist`), the additive grid-capture bound under
  diagonal Lipschitz regularity of $R_m$ (`residualSupNorm_le_four_mul_eta_add_diag_of_diagLip`),
  and the resulting $\delta$-complete pivoting reduction (`isDeltaCompletePivoting_of_grid_capture`,
  `residualSupNorm_le_of_discretePivoting`).
-/

public section

open Matrix Set Function

namespace Papers.arxiv_2509_13582

/-! ### 1. Block Determinant Schur Identities -/

section BlockDeterminant

variable {Ω : Type*}

/-- **Block determinant Schur identity (`main.tex:361-363`)**:
appending a point $y$ to a pivot tuple $z' : \mathrm{Fin}\,n \to \Omega$ with positive definite
Gram matrix scales the Gram determinant by the Schur-complement diagonal residual $R_{z'}(y, y)$:
$$\det\bigl(K_{z' \frown y}\bigr) = \det(K_{z'})\,R_{z'}(y, y).$$ -/
theorem det_kernelGramMatrix_snoc {n : ℕ} (K : Ω → Ω → ℝ) (z' : Fin n → Ω)
    (hKz' : (kernelGramMatrix K z').PosDef) (y : Ω) :
    (kernelGramMatrix K (Fin.snoc z' y)).det =
      (kernelGramMatrix K z').det * schurResidual K z' y y := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let A : Matrix (Fin n) (Fin n) ℝ := kernelGramMatrix K z'
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ K (z' i) y
  let C : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ K y (z' j)
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ K y y
  have hreindex :
      Matrix.reindex e.symm e.symm (kernelGramMatrix K (Fin.snoc z' y)) =
        Matrix.fromBlocks A B C D := by
    ext (i | u) (j | v)
    · have hi : e (Sum.inl i) = Fin.castSucc i := Fin.ext rfl
      have hj : e (Sum.inl j) = Fin.castSucc j := Fin.ext rfl
      simp [A, hi, hj]
    · have hi : e (Sum.inl i) = Fin.castSucc i := Fin.ext rfl
      have hv : e (Sum.inr v) = Fin.last n := by
        rw [Fin.eq_zero v]
        exact Fin.ext (by simp [e, finSumFinEquiv_apply_right])
      simp [B, hi, hv]
    · have hu : e (Sum.inr u) = Fin.last n := by
        rw [Fin.eq_zero u]
        exact Fin.ext (by simp [e, finSumFinEquiv_apply_right])
      have hj : e (Sum.inl j) = Fin.castSucc j := Fin.ext rfl
      simp [C, hu, hj]
    · have hu : e (Sum.inr u) = Fin.last n := by
        rw [Fin.eq_zero u]
        exact Fin.ext (by simp [e, finSumFinEquiv_apply_right])
      have hv : e (Sum.inr v) = Fin.last n := by
        rw [Fin.eq_zero v]
        exact Fin.ext (by simp [e, finSumFinEquiv_apply_right])
      simp [D, hu, hv]
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hKz'.isUnit
  let : Invertible A := Matrix.invertibleOfIsUnitDet A hunit
  have hdet_eq :
      (kernelGramMatrix K (Fin.snoc z' y)).det = A.det * (D - C * ⅟A * B).det := by
    rw [← Matrix.det_reindex_self e.symm (kernelGramMatrix K (Fin.snoc z' y)), hreindex]
    exact Matrix.det_fromBlocks₁₁ A B C D
  rw [hdet_eq, Matrix.det_fin_one]
  congr 1
  simp only [D, C, B, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
    Matrix.invOf_eq_nonsing_inv, schurResidual_def, nystromApprox_def, dotProduct, Matrix.mulVec]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [A]
  ring

/-- **Single-pivot deletion and replacement determinant identities**:
for $z : \mathrm{Fin}(n + 1) \to \Omega$ and $k : \mathrm{Fin}(n + 1)$, let
$z_{\mathrm{del}}(i) = z(\mathrm{swap}(k, n)(\mathrm{castSucc}\,i))$ be the tuple obtained by
removing $z_k$. When $K_{z_{\mathrm{del}}}$ is positive definite, both $\det(K_z)$ and
$\det(K_{z[k \mapsto y]})$ factor through $\det(K_{z_{\mathrm{del}}})$:
$$\det(K_z) = \det(K_{z_{\mathrm{del}}})\,R_{z_{\mathrm{del}}}(z_k, z_k), \qquad
  \det(K_{z[k \mapsto y]}) = \det(K_{z_{\mathrm{del}}})\,R_{z_{\mathrm{del}}}(y, y).$$ -/
theorem det_kernelGramMatrix_remove_eq {n : ℕ} (K : Ω → Ω → ℝ) (z : Fin (n + 1) → Ω)
    (k : Fin (n + 1))
    (hKz_del :
      (kernelGramMatrix K
        (fun i : Fin n ↦ z ((Equiv.swap k (Fin.last n)) (Fin.castSucc i)))).PosDef)
    (y : Ω) :
    (kernelGramMatrix K z).det =
        (kernelGramMatrix K
          (fun i : Fin n ↦ z ((Equiv.swap k (Fin.last n)) (Fin.castSucc i)))).det *
          schurResidual K
            (fun i : Fin n ↦ z ((Equiv.swap k (Fin.last n)) (Fin.castSucc i))) (z k) (z k) ∧
      (kernelGramMatrix K (Function.update z k y)).det =
        (kernelGramMatrix K
          (fun i : Fin n ↦ z ((Equiv.swap k (Fin.last n)) (Fin.castSucc i)))).det *
          schurResidual K
            (fun i : Fin n ↦ z ((Equiv.swap k (Fin.last n)) (Fin.castSucc i))) y y := by
  let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap k (Fin.last n)
  let z_del : Fin n → Ω := fun i ↦ z (e (Fin.castSucc i))
  have hsnoc_z : Fin.snoc z_del (z k) = z ∘ e := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [e]
    · simp [z_del]
  have hsnoc_upd : Fin.snoc z_del y = (Function.update z k y) ∘ e := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [e]
    · have hne : e (Fin.castSucc j) ≠ k := by
        intro heq
        have h1 : e (e (Fin.castSucc j)) = e k := congrArg e heq
        simp only [e, Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
        exact Fin.castSucc_ne_last j h1
      simp [z_del, Function.update_of_ne hne]
  have hdet_perm : ∀ w : Fin (n + 1) → Ω,
      (kernelGramMatrix K w).det = (kernelGramMatrix K (w ∘ e)).det := by
    intro w
    have hsub : kernelGramMatrix K (w ∘ e) =
        Matrix.reindex e.symm e.symm (kernelGramMatrix K w) := by
      ext i j; simp [e]
    rw [hsub, Matrix.det_reindex_self]
  refine ⟨?_, ?_⟩
  · rw [hdet_perm z, ← hsnoc_z]
    exact det_kernelGramMatrix_snoc K z_del hKz_del (z k)
  · rw [hdet_perm (Function.update z k y), ← hsnoc_upd]
    exact det_kernelGramMatrix_snoc K z_del hKz_del y

end BlockDeterminant

/-! ### 2. Global and Local Maximum Volume Pivoting -/

section MaxVolPivoting

variable {E : Type*}

/-- **Global maximum volume pivoting (`main.tex:339-342`)**:
the pivots $z_0, \dots, z_{n-1} \in \Omega$ maximize $\det(K_Z)$ globally over all $n$-tuples
$w_0, \dots, w_{n-1} \in \Omega$. -/
@[expose] def IsGlobalMaxVolPivots (Ω : Set E) (K : E → E → ℝ) (z : ℕ → E) (n : ℕ) : Prop :=
  (∀ k < n, z k ∈ Ω) ∧
    ∀ w : Fin n → E, (∀ i : Fin n, w i ∈ Ω) →
      (kernelGramMatrix K w).det ≤ (kernelGramMatrix K (fun i : Fin n ↦ z i)).det

/-- Definitional unfolding of `IsGlobalMaxVolPivots`. -/
theorem isGlobalMaxVolPivots_def (Ω : Set E) (K : E → E → ℝ) (z : ℕ → E) (n : ℕ) :
    IsGlobalMaxVolPivots Ω K z n ↔
      (∀ k < n, z k ∈ Ω) ∧
        ∀ w : Fin n → E, (∀ i : Fin n, w i ∈ Ω) →
          (kernelGramMatrix K w).det ≤ (kernelGramMatrix K (fun i : Fin n ↦ z i)).det :=
  Iff.rfl

/-- Characterization of `IsGlobalMaxVolPivots`. -/
@[simp, grind =]
theorem isGlobalMaxVolPivots_iff {Ω : Set E} {K : E → E → ℝ} {z : ℕ → E} {n : ℕ} :
    IsGlobalMaxVolPivots Ω K z n ↔
      (∀ k < n, z k ∈ Ω) ∧
        ∀ w : Fin n → E, (∀ i : Fin n, w i ∈ Ω) →
          (kernelGramMatrix K w).det ≤ (kernelGramMatrix K (fun i : Fin n ↦ z i)).det :=
  Iff.rfl

/-- **Local maximum volume pivoting (`main.tex:343-347`)**:
the pivots $z_0, \dots, z_{n-1} \in \Omega$ satisfy that replacing any single pivot $z_k$ by any
point $y \in \Omega$ cannot increase the Gram determinant $\det(K_Z)$. -/
@[expose] def IsLocalMaxVolPivots (Ω : Set E) (K : E → E → ℝ) (z : ℕ → E) (n : ℕ) : Prop :=
  (∀ k < n, z k ∈ Ω) ∧
    ∀ (k : Fin n) (y : E), y ∈ Ω →
      (kernelGramMatrix K (Function.update (fun i : Fin n ↦ z i) k y)).det ≤
        (kernelGramMatrix K (fun i : Fin n ↦ z i)).det

/-- Definitional unfolding of `IsLocalMaxVolPivots`. -/
theorem isLocalMaxVolPivots_def (Ω : Set E) (K : E → E → ℝ) (z : ℕ → E) (n : ℕ) :
    IsLocalMaxVolPivots Ω K z n ↔
      (∀ k < n, z k ∈ Ω) ∧
        ∀ (k : Fin n) (y : E), y ∈ Ω →
          (kernelGramMatrix K (Function.update (fun i : Fin n ↦ z i) k y)).det ≤
            (kernelGramMatrix K (fun i : Fin n ↦ z i)).det :=
  Iff.rfl

/-- Characterization of `IsLocalMaxVolPivots`. -/
@[simp, grind =]
theorem isLocalMaxVolPivots_iff {Ω : Set E} {K : E → E → ℝ} {z : ℕ → E} {n : ℕ} :
    IsLocalMaxVolPivots Ω K z n ↔
      (∀ k < n, z k ∈ Ω) ∧
        ∀ (k : Fin n) (y : E), y ∈ Ω →
          (kernelGramMatrix K (Function.update (fun i : Fin n ↦ z i) k y)).det ≤
            (kernelGramMatrix K (fun i : Fin n ↦ z i)).det :=
  Iff.rfl

/-- Global maximum volume pivoting implies local maximum volume pivoting. -/
theorem IsGlobalMaxVolPivots.isLocalMaxVolPivots {Ω : Set E} {K : E → E → ℝ}
    {z : ℕ → E} {n : ℕ} (hglob : IsGlobalMaxVolPivots Ω K z n) :
    IsLocalMaxVolPivots Ω K z n := by
  refine ⟨hglob.1, fun k y hy ↦ hglob.2 (Function.update (fun i : Fin n ↦ z i) k y) fun i ↦ ?_⟩
  simp only [Function.update_apply]
  split_ifs
  · exact hy
  · exact hglob.1 i i.isLt

private lemma diag_bddAbove_of_isBounded' [PseudoMetricSpace E] {Ω : Set E} (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : E → E → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L) :
    BddAbove ((fun x ↦ K x x) '' Ω) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall x₀
  refine ⟨K x₀ x₀ + 2 * L * max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := (abs_le.mp (hLip.2 x hx x₀ hx₀)).2
  have h2 : |K x₀ x₀ - K x x₀| ≤ L * dist x x₀ := by
    rw [hK.symm ⟨x, hx⟩ ⟨x₀, hx₀⟩, dist_comm]
    exact hLip.2 x₀ hx₀ x hx
  have h2' := (abs_le.mp h2).1
  have hdist : dist x x₀ ≤ max R 0 :=
    (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
  have hmul : L * dist x x₀ ≤ L * max R 0 := mul_le_mul_of_nonneg_left hdist hLip.1.le
  linarith

/-- **Pairwise pivot separation bound under local maximum volume pivoting (`main.tex:357`)**:
for pairwise distinct pivots $z_0, \dots, z_{n-1}$ satisfying local maximum volume on $\Omega$ and
a kernel $K$ strictly positive definite on $\Omega$,
$$\|R_n\|_\infty \le 4L\,\mathrm{dist}(z_i, z_j)$$
for all distinct $i, j < n$. -/
theorem residualSupNorm_le_four_mul_dist_of_localMaxVol [PseudoMetricSpace E]
    {Ω : Set E} (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {K : E → E → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → E) (n : ℕ) (hinj : Set.InjOn z (Finset.range n))
    (hlmv : IsLocalMaxVolPivots Ω K z n)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    residualSupNorm Ω (choleskyResidual K z n) ≤ 4 * L * dist (z i) (z j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (Nat.one_le_of_lt hi)).symm⟩
  let z_fin : Fin (m + 1) → Ω := fun r ↦ ⟨z r, hlmv.1 r r.isLt⟩
  have hinj_z_fin : Function.Injective z_fin := by
    intro a b hab
    exact Fin.ext (hinj (Finset.mem_range.mpr a.isLt) (Finset.mem_range.mpr b.isLt)
      (congrArg Subtype.val hab))
  let k : Fin (m + 1) := ⟨j, hj⟩
  let l : Fin (m + 1) := ⟨i, hi⟩
  have hlk : l ≠ k := fun h ↦ hij (congrArg Fin.val h)
  let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap k (Fin.last m)
  let z_del : Fin m → Ω := fun r ↦ z_fin (e (Fin.castSucc r))
  have hinj_z_del : Function.Injective z_del :=
    hinj_z_fin.comp (e.injective.comp (Fin.castSucc_injective m))
  have hKz_del : (kernelGramMatrix (fun a b : Ω ↦ K a b) z_del).PosDef :=
    hK.posDef_of_injective hinj_z_del
  have hdet_pos : 0 < (kernelGramMatrix (fun a b : Ω ↦ K a b) z_del).det := hKz_del.det_pos
  have hel_ne_last : e l ≠ Fin.last m := by
    intro heq
    have h1 : e (e l) = e (Fin.last m) := congrArg e heq
    simp only [e, Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
    exact hlk h1
  have hr₀_lt : (e l : ℕ) < m := by
    have hlt : (e l : ℕ) < m + 1 := (e l).isLt
    have hne : (e l : ℕ) ≠ m := Fin.val_ne_of_ne hel_ne_last
    omega
  let r₀ : Fin m := ⟨(e l : ℕ), hr₀_lt⟩
  have hr₀ : e l = Fin.castSucc r₀ := Fin.ext rfl
  have hz_del_r₀ : (z_del r₀ : E) = z i := by
    dsimp only [z_del]
    rw [← hr₀]
    simp only [e, Equiv.swap_apply_self]
    rfl
  have hschur_max : ∀ (y : E) (hy : y ∈ Ω),
      schurResidual (fun a b : Ω ↦ K a b) z_del ⟨y, hy⟩ ⟨y, hy⟩ ≤
        schurResidual (fun a b : Ω ↦ K a b) z_del (z_fin k) (z_fin k) := by
    intro y hy
    obtain ⟨hdet_z, hdet_upd⟩ :=
      det_kernelGramMatrix_remove_eq (fun a b : Ω ↦ K a b) z_fin k hKz_del ⟨y, hy⟩
    have hgram_z :
        kernelGramMatrix (fun a b : Ω ↦ K a b) z_fin =
          kernelGramMatrix K (fun r : Fin (m + 1) ↦ z r) := rfl
    have hgram_upd :
        kernelGramMatrix (fun a b : Ω ↦ K a b) (Function.update z_fin k ⟨y, hy⟩) =
          kernelGramMatrix K (Function.update (fun r : Fin (m + 1) ↦ z r) k y) := by
      ext a b
      simp only [kernelGramMatrix_apply, Function.update_apply]
      split_ifs <;> rfl
    have hdet_le :
        (kernelGramMatrix (fun a b : Ω ↦ K a b) (Function.update z_fin k ⟨y, hy⟩)).det ≤
          (kernelGramMatrix (fun a b : Ω ↦ K a b) z_fin).det := by
      rw [hgram_upd, hgram_z]
      exact hlmv.2 k y hy
    rw [hdet_upd, hdet_z] at hdet_le
    exact le_of_mul_le_mul_left hdet_le hdet_pos
  let z_perm : ℕ → E := fun t ↦ if ht : t < m + 1 then z (e ⟨t, ht⟩) else z t
  have hz_perm_mem : ∀ t < m + 1, z_perm t ∈ Ω := by
    intro t ht
    simp only [z_perm, dite_eq_left ht]
    exact hlmv.1 _ (e ⟨t, ht⟩).isLt
  have hz_perm_mem_m : ∀ t < m, z_perm t ∈ Ω :=
    fun t ht ↦ hz_perm_mem t (Nat.lt_succ_of_lt ht)
  have hinj_perm : Set.InjOn z_perm (Finset.range (m + 1)) := by
    intro a ha b hb hab
    have ha' : a < m + 1 := Finset.mem_range.mp ha
    have hb' : b < m + 1 := Finset.mem_range.mp hb
    simp only [z_perm, dite_eq_left ha', dite_eq_left hb'] at hab
    exact congrArg Fin.val (e.injective (Fin.ext (hinj (Finset.mem_range.mpr (e ⟨a, ha'⟩).isLt)
      (Finset.mem_range.mpr (e ⟨b, hb'⟩).isLt) hab)))
  have hinj_perm_m : Set.InjOn z_perm (Finset.range m) :=
    hinj_perm.mono (Finset.range_mono (Nat.le_succ m))
  let z_perm_sub : ℕ → Ω := fun t ↦ if ht : t < m + 1 then z_fin (e ⟨t, ht⟩) else z_fin k
  have hz_perm_sub_coe : ∀ t < m, (z_perm_sub t : E) = z_perm t := by
    intro t ht
    simp only [z_perm_sub, z_perm, dite_eq_left (Nat.lt_succ_of_lt ht), z_fin]
  have hinj_perm_sub_m : Set.InjOn z_perm_sub (Finset.range m) := by
    intro a ha b hb hab
    have ha' : a < m := Finset.mem_range.mp ha
    have hb' : b < m := Finset.mem_range.mp hb
    apply hinj_perm_m ha hb
    rw [← hz_perm_sub_coe a ha', ← hz_perm_sub_coe b hb']
    exact congrArg Subtype.val hab
  have hperm_eq : ∀ w ∈ Ω,
      choleskyResidual K z (m + 1) w w = choleskyResidual K z_perm (m + 1) w w :=
    fun w hw ↦ choleskyResidual_perm_invariant_on hK z z_perm (m + 1) hinj hlmv.1 e
      (fun t ↦ by simp only [z_perm, dite_eq_left t.isLt]) hw hw
  have hperm_m_schur : ∀ {u v : E} (hu : u ∈ Ω) (hv : v ∈ Ω),
      choleskyResidual K z_perm m u v =
        schurResidual (fun a b : Ω ↦ K a b) z_del ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v hu hv
    rw [choleskyResidual_eq_restrict hz_perm_mem_m hz_perm_sub_coe hu hv,
      choleskyResidual_eq_schurResidual hK z_perm_sub m hinj_perm_sub_m]
    congr 1
    ext r
    simp only [z_perm_sub, z_del, dite_eq_left (Nat.lt_succ_of_lt r.isLt)]
    rfl
  have hzj_bound :
      schurResidual (fun a b : Ω ↦ K a b) z_del (z_fin k) (z_fin k) ≤
        4 * L * dist (z i) (z j) := by
    have hzj_eq :
        schurResidual (fun a b : Ω ↦ K a b) z_del (z_fin k) (z_fin k) =
          choleskyResidual K z_perm m (z j) (z j) :=
      (hperm_m_schur (hlmv.1 j hj) (hlmv.1 j hj)).symm
    rw [hzj_eq, dist_comm]
    have h1 := (choleskyResidual_diag_le_four_mul_dist hK hLip z_perm m hinj_perm_m
      hz_perm_mem_m (hlmv.1 j hj) r₀.isLt).2
    have hzr₀ : z_perm r₀ = z i := by
      rw [← hz_del_r₀]
      simp only [z_perm, dite_eq_left (Nat.lt_succ_of_lt r₀.isLt), z_del, z_fin]
      rfl
    rwa [hzr₀] at h1
  have hdiag_bdd := diag_bddAbove_of_isBounded' hΩ_ne hΩ_bdd hK hLip
  have hbdd := choleskyResidual_bddAbove_of_diag_bddAbove_on hK z (m + 1) hinj hlmv.1 hdiag_bdd
  rw [residualSupNorm_le_iff hΩ_ne hbdd]
  intro x hx y hy
  have hdiag_le : ∀ w ∈ Ω, choleskyResidual K z (m + 1) w w ≤ 4 * L * dist (z i) (z j) := by
    intro w hw
    calc
      choleskyResidual K z (m + 1) w w
        = choleskyResidual K z_perm (m + 1) w w := hperm_eq w hw
      _ ≤ choleskyResidual K z_perm m w w :=
          choleskyResidual_diag_step_le_on hK z_perm m hinj_perm_m
            (fun t ht ↦ hz_perm_mem t (Nat.lt_succ_of_le ht)) hw
      _ = schurResidual (fun a b : Ω ↦ K a b) z_del ⟨w, hw⟩ ⟨w, hw⟩ := hperm_m_schur hw hw
      _ ≤ schurResidual (fun a b : Ω ↦ K a b) z_del (z_fin k) (z_fin k) := hschur_max w hw
      _ ≤ 4 * L * dist (z i) (z j) := hzj_bound
  have hx_nonneg : 0 ≤ choleskyResidual K z (m + 1) x x :=
    choleskyResidual_diag_nonneg_on hK z (m + 1) hinj hlmv.1 hx
  have hy_nonneg : 0 ≤ choleskyResidual K z (m + 1) y y :=
    choleskyResidual_diag_nonneg_on hK z (m + 1) hinj hlmv.1 hy
  have hM_nonneg : 0 ≤ 4 * L * dist (z i) (z j) :=
    mul_nonneg (mul_nonneg (by norm_num) hLip.1.le) dist_nonneg
  calc
    |choleskyResidual K z (m + 1) x y|
      ≤ Real.sqrt (choleskyResidual K z (m + 1) x x * choleskyResidual K z (m + 1) y y) :=
        abs_choleskyResidual_le_sqrt_mul_on hK z (m + 1) hinj hlmv.1 hx hy
    _ ≤ Real.sqrt ((4 * L * dist (z i) (z j)) * (4 * L * dist (z i) (z j))) :=
        Real.sqrt_le_sqrt (mul_le_mul (hdiag_le x hx) (hdiag_le y hy) hy_nonneg hM_nonneg)
    _ = 4 * L * dist (z i) (z j) := Real.sqrt_mul_self hM_nonneg

/-- **Corollary 4.1 (`\label{cor:maxvol}`, local maximum volume pivoting)**:
for $\Omega \subseteq \overline{B}(c, R) \subset \mathbb{R}^d$ ($d \ge 1$, $R > 0$) nonempty, $K$
strictly positive definite on $\Omega$ satisfying `IsDiagonalLipschitz Ω K L`, and $n \ge 2$
pairwise distinct pivots satisfying local maximum volume on $\Omega$,
$$\|R_n\|_\infty \le \frac{8LR}{n^{1/d} - 1}.$$ -/
theorem residualSupNorm_le_of_localMaxVol {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hinj : Set.InjOn z (Finset.range n))
    (hlmv : IsLocalMaxVolPivots Ω K z n) :
    residualSupNorm Ω (choleskyResidual K z n) ≤
      8 * L * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) := by
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_closedBall.subset hΩ_sub
  obtain ⟨i, hi, j, hj, hij, hdist⟩ :=
    exists_distinct_pivots_dist_le hd hn hR z (fun k hk ↦ hΩ_sub (hlmv.1 k hk))
  calc
    residualSupNorm Ω (choleskyResidual K z n)
      ≤ 4 * L * dist (z i) (z j) :=
        residualSupNorm_le_four_mul_dist_of_localMaxVol hΩ_ne hΩ_bdd hK hLip z n hinj hlmv hi hj hij
    _ ≤ 4 * L * (2 * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) :=
        mul_le_mul_of_nonneg_left hdist (mul_nonneg (by norm_num) hLip.1.le)
    _ = 8 * L * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) := by ring

/-- **Corollary 4.1 (`\label{cor:maxvol}`, global maximum volume pivoting)**:
for $\Omega \subseteq \overline{B}(c, R) \subset \mathbb{R}^d$ ($d \ge 1$, $R > 0$) nonempty, $K$
strictly positive definite on $\Omega$ satisfying `IsDiagonalLipschitz Ω K L`, and $n \ge 2$
pairwise distinct pivots satisfying global maximum volume on $\Omega$,
$$\|R_n\|_\infty \le \frac{8LR}{n^{1/d} - 1}.$$ -/
theorem residualSupNorm_le_of_globalMaxVol {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hinj : Set.InjOn z (Finset.range n))
    (hgmv : IsGlobalMaxVolPivots Ω K z n) :
    residualSupNorm Ω (choleskyResidual K z n) ≤
      8 * L * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) :=
  residualSupNorm_le_of_localMaxVol hd hn hΩ_ne hR hΩ_sub hK hLip z hinj hgmv.isLocalMaxVolPivots

end MaxVolPivoting

/-! ### 3. Complete Pivoting with Mistakes -/

section DeltaCompletePivoting

variable {E : Type*}

/-- **$\delta$-complete pivoting (`main.tex:372-375`)**:
given quality parameter $\delta \in (0, 1]$, the pivots $z_0, \dots, z_{n-1} \in \Omega$ satisfy
$$R_k(z_k, z_k) \ge \delta\,\|R_k\|_\infty \qquad \forall k < n.$$ -/
@[expose] def IsDeltaCompletePivoting (Ω : Set E) (K : E → E → ℝ) (δ : ℝ)
    (z : ℕ → E) (n : ℕ) : Prop :=
  (∀ k < n, z k ∈ Ω) ∧
    ∀ k < n, δ * residualSupNorm Ω (choleskyResidual K z k) ≤
      choleskyResidual K z k (z k) (z k)

/-- Definitional unfolding of `IsDeltaCompletePivoting`. -/
theorem isDeltaCompletePivoting_def (Ω : Set E) (K : E → E → ℝ) (δ : ℝ)
    (z : ℕ → E) (n : ℕ) :
    IsDeltaCompletePivoting Ω K δ z n ↔
      (∀ k < n, z k ∈ Ω) ∧
        ∀ k < n, δ * residualSupNorm Ω (choleskyResidual K z k) ≤
          choleskyResidual K z k (z k) (z k) :=
  Iff.rfl

/-- Characterization of `IsDeltaCompletePivoting`. -/
@[simp, grind =]
theorem isDeltaCompletePivoting_iff {Ω : Set E} {K : E → E → ℝ} {δ : ℝ}
    {z : ℕ → E} {n : ℕ} :
    IsDeltaCompletePivoting Ω K δ z n ↔
      (∀ k < n, z k ∈ Ω) ∧
        ∀ k < n, δ * residualSupNorm Ω (choleskyResidual K z k) ≤
          choleskyResidual K z k (z k) (z k) :=
  Iff.rfl

/-- Exact complete pivoting (`IsCompletePivoting`) is $1$-complete pivoting. -/
theorem IsCompletePivoting.isDeltaCompletePivoting {Ω : Set E} {K : E → E → ℝ}
    {z : ℕ → E} {n : ℕ} (hcp : IsCompletePivoting Ω K z n)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b)) :
    IsDeltaCompletePivoting Ω K 1 z n := by
  refine ⟨hcp.1, fun k hk ↦ ?_⟩
  rw [one_mul, residualSupNorm_def]
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · exact (hcp.1 k hk).elim
  · refine csSup_le ((hΩ_ne.prod hΩ_ne).image _) ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact IsCompletePivoting.abs_le_pivot_diag hcp hK hk hx hy

/-- **Pairwise pivot separation bound under $\delta$-complete pivoting (`main.tex:419`)**:
for $0 < \delta$ and $\delta$-complete pivoting on a bounded nonempty set $\Omega$ with $K$
strictly positive definite on $\Omega$,
$$\|R_n\|_\infty \le \frac{4L}{\delta}\,\mathrm{dist}(z_i, z_j)$$
for all distinct $i, j < n$. -/
theorem residualSupNorm_le_four_mul_dist_div_of_deltaCompletePivoting [PseudoMetricSpace E]
    {Ω : Set E} (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {K : E → E → ℝ} {L δ : ℝ} (hδ : 0 < δ)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → E) (n : ℕ) (hdcp : IsDeltaCompletePivoting Ω K δ z n)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    residualSupNorm Ω (choleskyResidual K z n) ≤ 4 * L * dist (z i) (z j) / δ := by
  classical
  have hdiag_bdd := diag_bddAbove_of_isBounded' hΩ_ne hΩ_bdd hK hLip
  by_cases hpos : ∀ k < n, 0 < choleskyResidual K z k (z k) (z k)
  · have hinj_n : Set.InjOn z (Finset.range n) :=
      IsCompletePivoting.injOn_of_diag_pos_on hK hdcp.1 hpos
    have hbdd := choleskyResidual_bddAbove_of_diag_bddAbove_on hK z n hinj_n hdcp.1 hdiag_bdd
    suffices hlt : ∀ {a b : ℕ}, a < b → b < n →
        residualSupNorm Ω (choleskyResidual K z n) ≤ 4 * L * dist (z a) (z b) / δ by
      rcases lt_trichotomy i j with h1 | rfl | h2
      · exact hlt h1 hj
      · exact (hij rfl).elim
      · rw [dist_comm]
        exact hlt h2 hi
    intro a b hab hb
    have hinj_b : Set.InjOn z (Finset.range b) :=
      hinj_n.mono (Finset.range_mono hb.le)
    have hz_b : ∀ k < b, z k ∈ Ω := fun k hk ↦ hdcp.1 k (hk.trans hb)
    have hbdd_b := choleskyResidual_bddAbove_of_diag_bddAbove_on hK z b hinj_b hz_b hdiag_bdd
    have hzb_bound : choleskyResidual K z b (z b) (z b) ≤ 4 * L * dist (z a) (z b) := by
      rw [dist_comm]
      exact (choleskyResidual_diag_le_four_mul_dist hK hLip z b hinj_b
        hz_b (hdcp.1 b hb) hab).2
    have hsup_b : residualSupNorm Ω (choleskyResidual K z b) ≤ 4 * L * dist (z a) (z b) / δ := by
      rw [le_div_iff₀' hδ]
      exact (hdcp.2 b hb).trans hzb_bound
    rw [residualSupNorm_le_iff hΩ_ne hbdd]
    intro x hx y hy
    have hx_le : choleskyResidual K z n x x ≤ 4 * L * dist (z a) (z b) / δ :=
      calc
        choleskyResidual K z n x x
          ≤ choleskyResidual K z b x x :=
            choleskyResidual_diag_anti_on hK z hb.le hinj_n hdcp.1 hx
        _ ≤ |choleskyResidual K z b x x| := le_abs_self _
        _ ≤ residualSupNorm Ω (choleskyResidual K z b) :=
            abs_apply_le_residualSupNorm hbdd_b hx hx
        _ ≤ 4 * L * dist (z a) (z b) / δ := hsup_b
    have hy_le : choleskyResidual K z n y y ≤ 4 * L * dist (z a) (z b) / δ :=
      calc
        choleskyResidual K z n y y
          ≤ choleskyResidual K z b y y :=
            choleskyResidual_diag_anti_on hK z hb.le hinj_n hdcp.1 hy
        _ ≤ |choleskyResidual K z b y y| := le_abs_self _
        _ ≤ residualSupNorm Ω (choleskyResidual K z b) :=
            abs_apply_le_residualSupNorm hbdd_b hy hy
        _ ≤ 4 * L * dist (z a) (z b) / δ := hsup_b
    have hx_nonneg : 0 ≤ choleskyResidual K z n x x :=
      choleskyResidual_diag_nonneg_on hK z n hinj_n hdcp.1 hx
    have hy_nonneg : 0 ≤ choleskyResidual K z n y y :=
      choleskyResidual_diag_nonneg_on hK z n hinj_n hdcp.1 hy
    have hM_nonneg : 0 ≤ 4 * L * dist (z a) (z b) / δ :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLip.1.le) dist_nonneg) hδ.le
    calc
      |choleskyResidual K z n x y|
        ≤ Real.sqrt (choleskyResidual K z n x x * choleskyResidual K z n y y) :=
          abs_choleskyResidual_le_sqrt_mul_on hK z n hinj_n hdcp.1 hx hy
      _ ≤ Real.sqrt ((4 * L * dist (z a) (z b) / δ) * (4 * L * dist (z a) (z b) / δ)) :=
          Real.sqrt_le_sqrt (mul_le_mul hx_le hy_le hy_nonneg hM_nonneg)
      _ = 4 * L * dist (z a) (z b) / δ := Real.sqrt_mul_self hM_nonneg
  · push Not at hpos
    let m : ℕ := Nat.find hpos
    have hm_spec : m < n ∧ choleskyResidual K z m (z m) (z m) ≤ 0 := Nat.find_spec hpos
    have hpos_lt : ∀ k < m, 0 < choleskyResidual K z k (z k) (z k) := by
      intro k hk
      by_contra hle
      push Not at hle
      exact Nat.find_min hpos hk ⟨hk.trans hm_spec.1, hle⟩
    have hz_m : ∀ k < m, z k ∈ Ω := fun k hk ↦ hdcp.1 k (hk.trans hm_spec.1)
    have hinj_m : Set.InjOn z (Finset.range m) :=
      IsCompletePivoting.injOn_of_diag_pos_on hK hz_m hpos_lt
    have hm_nonneg : 0 ≤ choleskyResidual K z m (z m) (z m) :=
      choleskyResidual_diag_nonneg_on hK z m hinj_m hz_m (hdcp.1 m hm_spec.1)
    have hm_zero : choleskyResidual K z m (z m) (z m) = 0 :=
      le_antisymm hm_spec.2 hm_nonneg
    have hsup_m_le : residualSupNorm Ω (choleskyResidual K z m) ≤ 0 := by
      have h1 := hdcp.2 m hm_spec.1
      rw [hm_zero] at h1
      exact nonpos_of_mul_nonpos_right h1 hδ
    have hsup_m_zero : residualSupNorm Ω (choleskyResidual K z m) = 0 :=
      le_antisymm hsup_m_le (residualSupNorm_nonneg _ _)
    have hbdd_m := choleskyResidual_bddAbove_of_diag_bddAbove_on hK z m hinj_m hz_m hdiag_bdd
    have hzero_m : ∀ x ∈ Ω, ∀ y ∈ Ω, choleskyResidual K z m x y = 0 := by
      intro x hx y hy
      have habs : |choleskyResidual K z m x y| ≤ 0 := by
        rw [← hsup_m_zero]
        exact abs_apply_le_residualSupNorm hbdd_m hx hy
      exact abs_nonpos_iff.mp habs
    have hzero_n : ∀ x ∈ Ω, ∀ y ∈ Ω, choleskyResidual K z n x y = 0 :=
      choleskyResidual_eq_zero_of_step_eq_zero hm_spec.1.le hdcp.1 hzero_m
    have hsup_zero : residualSupNorm Ω (choleskyResidual K z n) = 0 := by
      apply le_antisymm _ (residualSupNorm_nonneg _ _)
      rw [residualSupNorm_def]
      refine csSup_le ((hΩ_ne.prod hΩ_ne).image _) ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      simp [hzero_n x hx y hy]
    rw [hsup_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLip.1.le) dist_nonneg) hδ.le

/-- **Corollary 4.2 (`\label{sec:completePivotingWithMistakes}`, `main.tex:378-383`)**:
for $0 < \delta \le 1$, $\Omega \subseteq \overline{B}(c, R) \subset \mathbb{R}^d$ ($d \ge 1$,
$R > 0$) nonempty, $K$ strictly positive definite on $\Omega$ satisfying
`IsDiagonalLipschitz Ω K L`, and $n \ge 2$, the $n$th residual $R_n$ under $\delta$-complete
pivoting satisfies
$$\|R_n\|_\infty \le \frac{8LR}{\delta(n^{1/d} - 1)}.$$ -/
theorem residualSupNorm_le_of_deltaCompletePivoting {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L δ : ℝ} (hδ : 0 < δ)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (hdcp : IsDeltaCompletePivoting Ω K δ z n) :
    residualSupNorm Ω (choleskyResidual K z n) ≤
      8 * L * R / (δ * ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) := by
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_closedBall.subset hΩ_sub
  obtain ⟨i, hi, j, hj, hij, hdist⟩ :=
    exists_distinct_pivots_dist_le hd hn hR z (fun k hk ↦ hΩ_sub (hdcp.1 k hk))
  have hL_nonneg : 0 ≤ 4 * L := mul_nonneg (by norm_num) hLip.1.le
  calc
    residualSupNorm Ω (choleskyResidual K z n)
      ≤ 4 * L * dist (z i) (z j) / δ :=
        residualSupNorm_le_four_mul_dist_div_of_deltaCompletePivoting
          hΩ_ne hΩ_bdd hδ hK hLip z n hdcp hi hj hij
    _ ≤ 4 * L * (2 * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) / δ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hL_nonneg) hδ.le
    _ = 8 * L * R / (δ * ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) := by
        rw [mul_div_assoc', div_div]
        ring

end DeltaCompletePivoting

/-! ### 4. Discrete Pivoting on an $\eta$-Net -/

section DiscretePivoting

variable {E : Type*}

/-- **$\eta$-net (`main.tex:387`)**:
a subset $G \subseteq \Omega$ is an $\eta$-net of $\Omega$ if every $x \in \Omega$ lies within
distance $\eta$ of at least one grid point $y \in G$. -/
@[expose] def IsEtaNet [PseudoMetricSpace E] (G Ω : Set E) (η : ℝ) : Prop :=
  G ⊆ Ω ∧ ∀ x ∈ Ω, ∃ y ∈ G, dist x y ≤ η

/-- Definitional unfolding of `IsEtaNet`. -/
theorem isEtaNet_def [PseudoMetricSpace E] (G Ω : Set E) (η : ℝ) :
    IsEtaNet G Ω η ↔ G ⊆ Ω ∧ ∀ x ∈ Ω, ∃ y ∈ G, dist x y ≤ η :=
  Iff.rfl

/-- Characterization of `IsEtaNet`. -/
@[simp, grind =]
theorem isEtaNet_iff [PseudoMetricSpace E] {G Ω : Set E} {η : ℝ} :
    IsEtaNet G Ω η ↔ G ⊆ Ω ∧ ∀ x ∈ Ω, ∃ y ∈ G, dist x y ≤ η :=
  Iff.rfl

/-- **Unconditional $\eta$-net fill-distance residual bound (`main.tex:395-400`)**:
for an $\eta$-net $G \subseteq \Omega$, a kernel $K$ strictly positive definite on $\Omega$, and
$m \ge 1$ pairwise distinct pivots $Z_m = \{z_0, \dots, z_{m-1}\} \subseteq \Omega$,
$$\|R_m\|_\infty \le 4L\eta + 4L\,h_{Z_m, G}.$$ -/
theorem residualSupNorm_le_four_mul_eta_add_infDist [PseudoMetricSpace E]
    {G Ω : Set E} {η : ℝ} (hnet : IsEtaNet G Ω η)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {K : E → E → ℝ} {L : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L) (z : ℕ → E) {m : ℕ} (hm : 1 ≤ m)
    (hinj : Set.InjOn z (Finset.range m)) (hz : ∀ k < m, z k ∈ Ω) :
    residualSupNorm Ω (choleskyResidual K z m) ≤
      4 * L * η + 4 * L * Metric.fillDistance (z '' (Finset.range m : Set ℕ)) G := by
  let Z : Set E := z '' (Finset.range m : Set ℕ)
  have hZ_ne : Z.Nonempty := ⟨z 0, ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr hm), rfl⟩⟩
  have hG_bdd : Bornology.IsBounded G := hΩ_bdd.subset hnet.1
  have hdiag_bdd := diag_bddAbove_of_isBounded' hΩ_ne hΩ_bdd hK hLip
  have hbdd := choleskyResidual_bddAbove_of_diag_bddAbove_on hK z m hinj hz hdiag_bdd
  have h4L_nonneg : 0 ≤ 4 * L := mul_nonneg (by norm_num) hLip.1.le
  have hdiag_bound : ∀ x ∈ Ω, choleskyResidual K z m x x ≤
      4 * L * η + 4 * L * Metric.fillDistance Z G := by
    intro x hx
    obtain ⟨y, hyG, hxy⟩ := hnet.2 x hx
    have hinf_tri : Metric.infDist x Z ≤ η + Metric.fillDistance Z G := by
      have h1 : Metric.infDist x Z ≤ dist x y + Metric.infDist y Z := by
        rw [← sub_le_iff_le_add']
        refine (Metric.le_infDist hZ_ne).mpr fun w hw ↦ ?_
        rw [sub_le_iff_le_add']
        exact (Metric.infDist_le_dist_of_mem hw).trans (dist_triangle x y w)
      have h2 : Metric.infDist y Z ≤ Metric.fillDistance Z G :=
        Metric.le_fillDistance_of_mem hG_bdd hyG
      linarith
    calc
      choleskyResidual K z m x x
        ≤ 4 * L * Metric.infDist x Z :=
          (choleskyResidual_diag_le_four_mul_infDist hK hLip z hm hinj hz hx).2
      _ ≤ 4 * L * (η + Metric.fillDistance Z G) :=
          mul_le_mul_of_nonneg_left hinf_tri h4L_nonneg
      _ = 4 * L * η + 4 * L * Metric.fillDistance Z G := by ring
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ Ω := hΩ_ne
  have hM_nonneg : 0 ≤ 4 * L * η + 4 * L * Metric.fillDistance Z G :=
    (choleskyResidual_diag_nonneg_on hK z m hinj hz hx₀).trans (hdiag_bound x₀ hx₀)
  rw [residualSupNorm_le_iff ⟨x₀, hx₀⟩ hbdd]
  intro x hx y hy
  have hx_nonneg : 0 ≤ choleskyResidual K z m x x :=
    choleskyResidual_diag_nonneg_on hK z m hinj hz hx
  have hy_nonneg : 0 ≤ choleskyResidual K z m y y :=
    choleskyResidual_diag_nonneg_on hK z m hinj hz hy
  calc
    |choleskyResidual K z m x y|
      ≤ Real.sqrt (choleskyResidual K z m x x * choleskyResidual K z m y y) :=
        abs_choleskyResidual_le_sqrt_mul_on hK z m hinj hz hx hy
    _ ≤ Real.sqrt ((4 * L * η + 4 * L * Metric.fillDistance Z G) *
          (4 * L * η + 4 * L * Metric.fillDistance Z G)) :=
        Real.sqrt_le_sqrt
          (mul_le_mul (hdiag_bound x hx) (hdiag_bound y hy) hy_nonneg hM_nonneg)
    _ = 4 * L * η + 4 * L * Metric.fillDistance Z G := Real.sqrt_mul_self hM_nonneg

/-- **Additive grid-capture bound under diagonal Lipschitz residual regularity
(`main.tex:401-406`)**:
when $K$ is strictly positive definite on $\Omega$, $R_m$ is diagonal-$L_m$-Lipschitz on
$\Omega$, $G \subseteq \Omega$ is an $\eta$-net, and $y_G \in G$ maximizes the diagonal
$R_m(y, y)$ over $G$,
$$\|R_m\|_\infty \le 2 L_m \eta + R_m(y_G, y_G).$$ -/
theorem residualSupNorm_le_four_mul_eta_add_diag_of_diagLip [PseudoMetricSpace E]
    {G Ω : Set E} {η : ℝ} (hnet : IsEtaNet G Ω η)
    (hΩ_ne : Ω.Nonempty)
    {K : E → E → ℝ} {L_m : ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (z : ℕ → E) (m : ℕ) (hinj : Set.InjOn z (Finset.range m))
    (hz : ∀ k < m, z k ∈ Ω)
    (hLip_m : IsDiagonalLipschitz Ω (choleskyResidual K z m) L_m)
    {yG : E} (hyG_max : ∀ y ∈ G, choleskyResidual K z m y y ≤ choleskyResidual K z m yG yG) :
    residualSupNorm Ω (choleskyResidual K z m) ≤
      2 * L_m * η + choleskyResidual K z m yG yG := by
  have hdiag_bound : ∀ x ∈ Ω,
      choleskyResidual K z m x x ≤ 2 * L_m * η + choleskyResidual K z m yG yG := by
    intro x hx
    obtain ⟨y, hyG, hxy⟩ := hnet.2 x hx
    have hyΩ : y ∈ Ω := hnet.1 hyG
    have h1 : choleskyResidual K z m x x - choleskyResidual K z m x y ≤ L_m * dist x y :=
      (abs_le.mp (hLip_m.2 x hx y hyΩ)).2
    have h2 : choleskyResidual K z m x y - choleskyResidual K z m y y ≤ L_m * dist x y := by
      have h2' := (abs_le.mp (hLip_m.2 y hyΩ x hx)).1
      rw [choleskyResidual_symm_on hK z m hz hyΩ hx, dist_comm] at h2'
      linarith
    have hmul : L_m * dist x y ≤ L_m * η := mul_le_mul_of_nonneg_left hxy hLip_m.1.le
    have hmax := hyG_max y hyG
    linarith
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ Ω := hΩ_ne
  have hM_nonneg : 0 ≤ 2 * L_m * η + choleskyResidual K z m yG yG :=
    (choleskyResidual_diag_nonneg_on hK z m hinj hz hx₀).trans (hdiag_bound x₀ hx₀)
  have hpointwise : ∀ x ∈ Ω, ∀ y ∈ Ω,
      |choleskyResidual K z m x y| ≤ 2 * L_m * η + choleskyResidual K z m yG yG := by
    intro x hx y hy
    have hx_nonneg : 0 ≤ choleskyResidual K z m x x :=
      choleskyResidual_diag_nonneg_on hK z m hinj hz hx
    have hy_nonneg : 0 ≤ choleskyResidual K z m y y :=
      choleskyResidual_diag_nonneg_on hK z m hinj hz hy
    calc
      |choleskyResidual K z m x y|
        ≤ Real.sqrt (choleskyResidual K z m x x * choleskyResidual K z m y y) :=
          abs_choleskyResidual_le_sqrt_mul_on hK z m hinj hz hx hy
      _ ≤ Real.sqrt ((2 * L_m * η + choleskyResidual K z m yG yG) *
            (2 * L_m * η + choleskyResidual K z m yG yG)) :=
          Real.sqrt_le_sqrt
            (mul_le_mul (hdiag_bound x hx) (hdiag_bound y hy) hy_nonneg hM_nonneg)
      _ = 2 * L_m * η + choleskyResidual K z m yG yG := Real.sqrt_mul_self hM_nonneg
  have hbdd : BddAbove ((fun p : E × E ↦ |choleskyResidual K z m p.1 p.2|) '' (Ω ×ˢ Ω)) := by
    refine ⟨2 * L_m * η + choleskyResidual K z m yG yG, ?_⟩
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact hpointwise x hx y hy
  rw [residualSupNorm_le_iff ⟨x₀, hx₀⟩ hbdd]
  exact hpointwise

/-- **$\delta$-approximate pivot reduction from additive grid capture (`main.tex:407-410`)**:
if at each step $k < n$, the chosen pivot $z_k \in \Omega$ satisfies the additive grid-capture
bound $\|R_k\|_\infty \le 4 L \eta_k + R_k(z_k, z_k)$ with
$4 L \eta_k \le (1 - \delta)\|R_k\|_\infty$, then $z_0, \dots, z_{n-1}$ satisfy
$\delta$-complete pivoting on $\Omega$. -/
theorem isDeltaCompletePivoting_of_grid_capture {Ω : Set E} {K : E → E → ℝ} {L δ : ℝ}
    (z : ℕ → E) (n : ℕ) (η : ℕ → ℝ) (hz : ∀ k < n, z k ∈ Ω)
    (hcap : ∀ k < n, residualSupNorm Ω (choleskyResidual K z k) ≤
      4 * L * η k + choleskyResidual K z k (z k) (z k))
    (htol : ∀ k < n, 4 * L * η k ≤ (1 - δ) * residualSupNorm Ω (choleskyResidual K z k)) :
    IsDeltaCompletePivoting Ω K δ z n := by
  refine ⟨hz, fun k hk ↦ ?_⟩
  have h1 := hcap k hk
  have h2 := htol k hk
  linarith

/-- **Discrete-pivoting convergence rate (`main.tex:413-425`)**:
under the assumptions of Corollary 4.2 (`residualSupNorm_le_of_deltaCompletePivoting`), if each
pivot $z_k \in \Omega$ ($k < n$) is selected from a grid with spacing $\eta_k$ satisfying
$\|R_k\|_\infty \le 4 L \eta_k + R_k(z_k, z_k)$ and $4 L \eta_k \le (1 - \delta)\|R_k\|_\infty$,
then
$$\|R_n\|_\infty \le \frac{8LR}{\delta(n^{1/d} - 1)}.$$ -/
theorem residualSupNorm_le_of_discretePivoting {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L δ : ℝ} (hδ : 0 < δ)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (hz : ∀ k < n, z k ∈ Ω)
    (hcap : ∀ k < n, residualSupNorm Ω (choleskyResidual K z k) ≤
      4 * L * η k + choleskyResidual K z k (z k) (z k))
    (htol : ∀ k < n, 4 * L * η k ≤ (1 - δ) * residualSupNorm Ω (choleskyResidual K z k)) :
    residualSupNorm Ω (choleskyResidual K z n) ≤
      8 * L * R / (δ * ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) :=
  residualSupNorm_le_of_deltaCompletePivoting hd hn hΩ_ne hR hΩ_sub hδ hK hLip z
    (isDeltaCompletePivoting_of_grid_capture z n η hz hcap htol)

/-- **End-to-end $\eta$-net grid-maximizer convergence bound (`main.tex:403-425`)**:
if at each step $k < n$, $G_k \subseteq \Omega$ is an $\eta_k$-net, $z_k \in G_k$ maximizes
$y \mapsto R_k(y, y)$ over $G_k$, $R_k$ is diagonal-$L_k$-Lipschitz on $\Omega$, and
$2 L_k \eta_k \le (1 - \delta)\|R_k\|_\infty$, then
$$\|R_n\|_\infty \le \frac{8LR}{\delta(n^{1/d} - 1)}.$$ -/
theorem residualSupNorm_le_of_etaNet_gridMax {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c R)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L δ : ℝ} (hδ : 0 < δ)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hLip : IsDiagonalLipschitz Ω K L)
    (G : ℕ → Set (EuclideanSpace ℝ (Fin d))) (η L_step : ℕ → ℝ)
    (z : ℕ → EuclideanSpace ℝ (Fin d))
    (hinj : Set.InjOn z (Finset.range n))
    (hnet : ∀ k < n, IsEtaNet (G k) Ω (η k))
    (hzG : ∀ k < n, z k ∈ G k)
    (hmax : ∀ k < n, ∀ y ∈ G k,
      choleskyResidual K z k y y ≤ choleskyResidual K z k (z k) (z k))
    (hLip_step : ∀ k < n, IsDiagonalLipschitz Ω (choleskyResidual K z k) (L_step k))
    (htol : ∀ k < n,
      2 * L_step k * η k ≤ (1 - δ) * residualSupNorm Ω (choleskyResidual K z k)) :
    residualSupNorm Ω (choleskyResidual K z n) ≤
      8 * L * R / (δ * ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) := by
  have hz : ∀ k < n, z k ∈ Ω := fun k hk ↦ (hnet k hk).1 (hzG k hk)
  have hdcp : IsDeltaCompletePivoting Ω K δ z n := by
    refine ⟨hz, fun k hk ↦ ?_⟩
    have hinj_k : Set.InjOn z (Finset.range k) :=
      hinj.mono (Finset.range_mono (Nat.le_of_lt hk))
    have h1 := residualSupNorm_le_four_mul_eta_add_diag_of_diagLip (hnet k hk) hΩ_ne hK z k
      hinj_k (fun j hj ↦ hz j (hj.trans hk)) (hLip_step k hk) (hmax k hk)
    have h2 := htol k hk
    linarith
  exact residualSupNorm_le_of_deltaCompletePivoting hd hn hΩ_ne hR hΩ_sub hδ hK hLip z hdcp

end DiscretePivoting

end Papers.arxiv_2509_13582
