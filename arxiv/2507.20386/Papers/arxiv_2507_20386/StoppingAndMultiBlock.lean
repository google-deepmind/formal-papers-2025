module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Brosch, Jan Schwiddessen, Angelika
   Wiegele, "The Augmented Mixing Method: Computing High-Accuracy Primal-Dual Solutions to
   Large-Scale SDPs via Column Updates", arXiv:2507.20386, https://arxiv.org/abs/2507.20386,
   DOI: https://doi.org/10.1080/10556788.2026.2683647. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20386.MixedSDP
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Block

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stopping Criteria and Multi-Block Semidefinite Programs

Formalization of Sections 4.3 and 4.4 of Brosch–Schwiddessen–Wiegele (`arXiv:2507.20386`):
1. **Stopping criteria (Section 4.3)**: projected dual slack `MixedSdp.dualSlackProj`, norms
   `vecMaxNorm` and `matMaxNorm`, relative KKT errors (`pinf`, `gap`, `dinf`, `compl`,
   `complApprox`, `maxError`), stopping predicates (`meetsStoppingTol`, `triggersZCheck`), and
   zero-error KKT equivalence `MixedSdp.zero_error_iff_kkt`.
2. **Multi-block SDPs (Section 4.4)**: `MultiBlockSdp`, `blockDiagSymm`, `blockExtractSymm`
   (`blockExtractSymm_isSymm`), `MultiBlockSdp.toMixedSdp` reductions, `multiBlockRank`,
   `multiBlockMuStart`, `MultiBlockSdp.bm_multiBlock_equiv_barvinokPatakiRank`, and
   `multiBlockSdp_witness_fin2_fin1`.

## Main declarations

`vecMaxNorm`, `matMaxNorm`, `MixedSdp.dualSlackProj`, `MixedSdp.pinf`, `MixedSdp.gap`,
`MixedSdp.dinf`, `MixedSdp.compl`, `MixedSdp.complApprox`, `MixedSdp.maxError`,
`MixedSdp.meetsStoppingTol`, `MixedSdp.triggersZCheck`, `MixedSdp.zero_error_iff_kkt`,
`blockDiagSymm`, `blockExtractSymm`, `MultiBlockSdp`, `MultiBlockSdp.toMixedSdp`,
`MultiBlockSdp.slater_strong_duality_kkt`, `MultiBlockSdp.bm_multiBlock_equiv_barvinokPatakiRank`,
`multiBlockRank`, `multiBlockMuStart`, `multiBlockSdp_witness_fin2_fin1`.

## Source correspondence

- Section 4.3 (`eq:compute_Z`, `eq:stopping_criteria`, `eq:stopping_tolerance`, `compl*`):
  `MixedSdp.dualSlackProj` through `MixedSdp.meetsStoppingTol_of_isKktTriple`.
- Section 4.4 (`sec:multi-block`, `k_i`, `mu_start`): `blockDiagSymm`, `blockExtractSymm`,
  `MultiBlockSdp`, `MultiBlockSdp.toMixedSdp`, `multiBlockRank`, `multiBlockMuStart`,
  `MultiBlockSdp.bm_multiBlock_equiv_barvinokPatakiRank`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_20386

/-! ### 1. Maximum norms on finite vectors and matrices -/

section MaxNorms

/-- Maximum norm $\lVert v \rVert_\infty = \max_i |v_i|$ for `v : Fin m → ℝ`, `0` when `m = 0`. -/
@[expose, nolint defsWithUnderscore] noncomputable def vecMaxNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  if hm : 0 < m then Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ |v i| else 0
lemma vecMaxNorm_def {m : ℕ} (v : Fin m → ℝ) : vecMaxNorm v =
    if hm : 0 < m then Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ |v i| else 0 := rfl
theorem vecMaxNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecMaxNorm v := by
  rw [vecMaxNorm_def]; split_ifs with hm
  · exact (abs_nonneg _).trans (Finset.le_sup' (fun i : Fin m ↦ |v i|) (Finset.mem_univ ⟨0, hm⟩))
  · exact le_rfl
theorem abs_le_vecMaxNorm {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : |v i| ≤ vecMaxNorm v := by
  rw [vecMaxNorm_def]; split_ifs with hm
  · exact Finset.le_sup' (fun k : Fin m ↦ |v k|) (Finset.mem_univ i)
  · exact absurd i.pos hm
theorem vecMaxNorm_le_iff {m : ℕ} (v : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    vecMaxNorm v ≤ c ↔ ∀ i : Fin m, |v i| ≤ c := by
  refine ⟨fun h i ↦ (abs_le_vecMaxNorm v i).trans h, fun h ↦ ?_⟩
  rw [vecMaxNorm_def]; split_ifs with hm <;> [exact Finset.sup'_le _ _ fun i _ ↦ h i; exact hc]
@[simp] lemma vecMaxNorm_zero (m : ℕ) : vecMaxNorm (0 : Fin m → ℝ) = 0 :=
  le_antisymm ((vecMaxNorm_le_iff _ le_rfl).mpr fun _ ↦ by simp) (vecMaxNorm_nonneg _)
@[simp] lemma vecMaxNorm_neg {m : ℕ} (v : Fin m → ℝ) : vecMaxNorm (-v) = vecMaxNorm v := by
  simp only [vecMaxNorm_def, Pi.neg_apply, abs_neg]
@[simp] theorem vecMaxNorm_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) : vecMaxNorm v = 0 ↔ v = 0 :=
  ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp
    (le_antisymm ((abs_le_vecMaxNorm v i).trans_eq h) (abs_nonneg _)),
   fun h ↦ by rw [h, vecMaxNorm_zero]⟩

/-- Entrywise maximum norm $\lVert M \rVert_\infty = \max_{i,j} |M_{ij}|$, `0` when `n = 0`. -/
@[expose] noncomputable def matMaxNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hn : 0 < n then
    Finset.univ.sup' ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩ fun p : Fin n × Fin n ↦ |M p.1 p.2|
  else 0
lemma matMaxNorm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : matMaxNorm M =
    if hn : 0 < n then Finset.univ.sup' ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
      fun p : Fin n × Fin n ↦ |M p.1 p.2| else 0 := rfl
theorem matMaxNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matMaxNorm M := by
  rw [matMaxNorm_def]; split_ifs with hn
  · exact (abs_nonneg _).trans
      (Finset.le_sup' (fun p : Fin n × Fin n ↦ |M p.1 p.2|) (Finset.mem_univ (⟨0, hn⟩, ⟨0, hn⟩)))
  · exact le_rfl
theorem abs_le_matMaxNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ matMaxNorm M := by
  rw [matMaxNorm_def]; split_ifs with hn
  · exact Finset.le_sup' (fun p : Fin n × Fin n ↦ |M p.1 p.2|) (Finset.mem_univ (i, j))
  · exact absurd i.pos hn
theorem matMaxNorm_le_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    matMaxNorm M ≤ c ↔ ∀ i j : Fin n, |M i j| ≤ c := by
  refine ⟨fun h i j ↦ (abs_le_matMaxNorm M i j).trans h, fun h ↦ ?_⟩
  rw [matMaxNorm_def]
  split_ifs with hn <;> [exact Finset.sup'_le _ _ fun p _ ↦ h p.1 p.2; exact hc]
@[simp] lemma matMaxNorm_zero (n : ℕ) : matMaxNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 :=
  le_antisymm ((matMaxNorm_le_iff _ le_rfl).mpr fun _ _ ↦ by simp) (matMaxNorm_nonneg _)
@[simp] lemma matMaxNorm_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matMaxNorm (-M) = matMaxNorm M := by simp only [matMaxNorm_def, Matrix.neg_apply, abs_neg]
@[simp] theorem matMaxNorm_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matMaxNorm M = 0 ↔ M = 0 :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ abs_eq_zero.mp
    (le_antisymm ((abs_le_matMaxNorm M i j).trans_eq h) (abs_nonneg _)),
   fun h ↦ by rw [h, matMaxNorm_zero]⟩

end MaxNorms

namespace MixedSdp

section StoppingCriteria

variable {n mₐ m_b : ℕ}

/-- Default stopping tolerance `1e-12` for the Augmented Mixing Method. -/
@[expose, nolint defsWithUnderscore] def defaultStoppingTol : ℝ := 1e-12
/-- Default outer-iteration frequency `iters_Z = 50` for projecting the dual slack matrix `Z`. -/
@[expose, nolint defsWithUnderscore] def defaultItersZ : ℕ := 50

/-- Projected dual slack
$Z = [C - \mathcal{A}^\top(y^a) - \mathcal{B}^\top(y^b)]_+ \in \mathcal{S}_+^n$. -/
@[expose, nolint defsWithUnderscore] noncomputable def dualSlackProj (P : MixedSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    Matrix.SymmFrobenius (Fin n) := (ProperCone.psdCone (Fin n)).proj (P.dualSlack yₐ y_b)
lemma dualSlackProj_def (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.dualSlackProj yₐ y_b = (ProperCone.psdCone (Fin n)).proj (P.dualSlack yₐ y_b) := rfl
theorem dualSlackProj_eq_posPart (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) : P.dualSlackProj yₐ y_b = (P.dualSlack yₐ y_b).posPart :=
  by rw [dualSlackProj_def, ProperCone.psdCone_proj_eq_posPart]
theorem dualSlackProj_mem_psdCone (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.dualSlackProj yₐ y_b ∈ ProperCone.psdCone (Fin n) := by
  rw [dualSlackProj_eq_posPart]; exact Matrix.SymmFrobenius.posPart_mem_psdCone _
theorem norm_sub_dualSlackProj_le (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) {Z' : Matrix.SymmFrobenius (Fin n)}
    (hZ' : Z' ∈ ProperCone.psdCone (Fin n)) :
    ‖P.dualSlack yₐ y_b - P.dualSlackProj yₐ y_b‖ ≤ ‖P.dualSlack yₐ y_b - Z'‖ := by
  let z := P.dualSlack yₐ y_b; let p := P.dualSlackProj yₐ y_b
  have hle : inner ℝ (z - p) (Z' - p) ≤ 0 :=
    ProperCone.inner_sub_proj_le_zero (K := ProperCone.psdCone (Fin n)) (z := z) hZ'
  have hneg : inner ℝ (z - p) (p - Z') = -inner ℝ (z - p) (Z' - p) := by
    rw [← inner_neg_right]; congr 1; abel
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [show z - Z' = (z - p) + (p - Z') by abel, norm_add_sq_real, hneg]
  nlinarith [hle, sq_nonneg ‖p - Z'‖]
theorem norm_sub_dualSlackProj_eq_norm_negPart (P : MixedSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    ‖P.dualSlack yₐ y_b - P.dualSlackProj yₐ y_b‖ = ‖(P.dualSlack yₐ y_b).negPart‖ := by
  rw [dualSlackProj_def, ProperCone.norm_sub_psdCone_proj]
theorem dualSlackProj_eq_dualSlack_iff (P : MixedSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.dualSlackProj yₐ y_b = P.dualSlack yₐ y_b ↔
      P.dualSlack yₐ y_b ∈ ProperCone.psdCone (Fin n) := by
  rw [dualSlackProj_def, ProperCone.proj_eq_self_iff]
theorem dualSlackProj_eq_of_isDualFeasible (P : MixedSdp n mₐ m_b)
    {yₐ : EuclideanSpace ℝ (Fin mₐ)} {y_b : EuclideanSpace ℝ (Fin m_b)}
    (hY : P.IsDualFeasible yₐ y_b) : P.dualSlackProj yₐ y_b = P.dualSlack yₐ y_b :=
  (P.dualSlackProj_eq_dualSlack_iff yₐ y_b).mpr ((P.isDualFeasible_iff yₐ y_b).mp hY).2

/-- Relative primal infeasibility error $\texttt{pinf} = \frac{\max\{\|a - \mathcal{A}(X)\|_\infty,
\|[b - \mathcal{B}(X)]_+\|_\infty\}}{1 + \max\{\|a\|_\infty, \|b\|_\infty\}}$. -/
@[expose] noncomputable def pinf (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  max (vecMaxNorm fun i ↦ P.a i - (P.eqOp X).ofLp i)
    (vecMaxNorm fun j ↦ max (P.b j - (P.ineqOp X).ofLp j) 0) /
    (1 + max (vecMaxNorm P.a) (vecMaxNorm P.b))
lemma pinf_def (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) :
    P.pinf X = max (vecMaxNorm fun i ↦ P.a i - (P.eqOp X).ofLp i)
      (vecMaxNorm fun j ↦ max (P.b j - (P.ineqOp X).ofLp j) 0) /
      (1 + max (vecMaxNorm P.a) (vecMaxNorm P.b)) := rfl
private lemma pinf_denom_pos (P : MixedSdp n mₐ m_b) :
    0 < 1 + max (vecMaxNorm P.a) (vecMaxNorm P.b) :=
  by linarith [(vecMaxNorm_nonneg P.a).trans (le_max_left (vecMaxNorm P.a) (vecMaxNorm P.b))]
theorem pinf_nonneg (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) : 0 ≤ P.pinf X :=
  div_nonneg ((vecMaxNorm_nonneg _).trans (le_max_left _ _)) (pinf_denom_pos P).le
theorem pinf_eq_zero_iff (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n)) :
    P.pinf X = 0 ↔ P.eqOp X = WithLp.toLp 2 P.a ∧ ∀ j, P.b j ≤ (P.ineqOp X).ofLp j := by
  rw [pinf_def, div_eq_zero_iff, or_iff_left (pinf_denom_pos P).ne']
  have hmax : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (max x y = 0 ↔ x = 0 ∧ y = 0) := fun x y hx hy ↦
    ⟨fun h ↦ ⟨le_antisymm ((le_max_left _ _).trans_eq h) hx,
        le_antisymm ((le_max_right _ _).trans_eq h) hy⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, max_self]⟩
  rw [hmax _ _ (vecMaxNorm_nonneg _) (vecMaxNorm_nonneg _), vecMaxNorm_eq_zero_iff,
    vecMaxNorm_eq_zero_iff, funext_iff, funext_iff, WithLp.ext_iff]
  simp only [Pi.zero_apply, sub_eq_zero, max_eq_right_iff, sub_nonpos, funext_iff]
  exact and_congr_left fun _ ↦ forall_congr' fun _ ↦ eq_comm
/-- Relative duality gap error $\texttt{gap} = \frac{|\langle C, X \rangle - (\langle a, y^a
\rangle + \langle b, y^b \rangle)|}{1 + |\langle C, X \rangle| + |\langle a, y^a \rangle +
\langle b, y^b \rangle|}$. -/
@[expose] noncomputable def gap (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  |P.primalObj X - P.dualObj yₐ y_b| / (1 + |P.primalObj X| + |P.dualObj yₐ y_b|)
lemma gap_def (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : P.gap X yₐ y_b =
    |P.primalObj X - P.dualObj yₐ y_b| / (1 + |P.primalObj X| + |P.dualObj yₐ y_b|) := rfl
private lemma obj_denom_pos (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    0 < 1 + |P.primalObj X| + |P.dualObj yₐ y_b| :=
  by linarith [abs_nonneg (P.primalObj X), abs_nonneg (P.dualObj yₐ y_b)]
theorem gap_nonneg (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : 0 ≤ P.gap X yₐ y_b :=
  div_nonneg (abs_nonneg _) (obj_denom_pos P X yₐ y_b).le
theorem gap_eq_zero_iff (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.gap X yₐ y_b = 0 ↔ P.primalObj X = P.dualObj yₐ y_b := by
  rw [gap_def, div_eq_zero_iff, or_iff_left (obj_denom_pos P X yₐ y_b).ne', abs_eq_zero,
    sub_eq_zero]
/-- Relative dual infeasibility error $\texttt{dinf} = \frac{\|C - \mathcal{A}^\top(y^a) -
\mathcal{B}^\top(y^b) - Z\|_\infty}{1 + \|C\|_\infty}$. -/
@[expose] noncomputable def dinf (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (Z : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  matMaxNorm (P.dualSlack yₐ y_b - Z).toMatrix / (1 + matMaxNorm P.C.toMatrix)
lemma dinf_def (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (Z : Matrix.SymmFrobenius (Fin n)) : P.dinf yₐ y_b Z =
    matMaxNorm (P.dualSlack yₐ y_b - Z).toMatrix / (1 + matMaxNorm P.C.toMatrix) := rfl
private lemma dinf_denom_pos (P : MixedSdp n mₐ m_b) : 0 < 1 + matMaxNorm P.C.toMatrix :=
  by linarith [matMaxNorm_nonneg P.C.toMatrix]
theorem dinf_nonneg (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (Z : Matrix.SymmFrobenius (Fin n)) : 0 ≤ P.dinf yₐ y_b Z :=
  div_nonneg (matMaxNorm_nonneg _) (dinf_denom_pos P).le
theorem dinf_eq_zero_iff (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (Z : Matrix.SymmFrobenius (Fin n)) :
    P.dinf yₐ y_b Z = 0 ↔ P.dualSlack yₐ y_b = Z := by
  rw [dinf_def, div_eq_zero_iff, or_iff_left (dinf_denom_pos P).ne', matMaxNorm_eq_zero_iff,
    map_sub, sub_eq_zero, Matrix.SymmFrobenius.toMatrix_inj]
/-- Relative complementarity error $\texttt{compl} = \frac{\langle X, Z \rangle}
{1 + |\langle C, X \rangle| + |\langle a, y^a \rangle + \langle b, y^b \rangle|}$. -/
@[expose] noncomputable def compl (P : MixedSdp n mₐ m_b) (X Z : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  inner ℝ X Z / (1 + |P.primalObj X| + |P.dualObj yₐ y_b|)
lemma compl_def (P : MixedSdp n mₐ m_b) (X Z : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.compl X Z yₐ y_b = inner ℝ X Z / (1 + |P.primalObj X| + |P.dualObj yₐ y_b|) := rfl
theorem compl_nonneg (P : MixedSdp n mₐ m_b) {X Z : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ ProperCone.psdCone (Fin n)) (hZ : Z ∈ ProperCone.psdCone (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    0 ≤ P.compl X Z yₐ y_b :=
  div_nonneg (ProperCone.inner_nonneg_of_mem_psdCone hX hZ) (obj_denom_pos P X yₐ y_b).le
theorem compl_eq_zero_iff (P : MixedSdp n mₐ m_b) (X Z : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.compl X Z yₐ y_b = 0 ↔ inner ℝ X Z = 0 := by
  rw [compl_def, div_eq_zero_iff, or_iff_left (obj_denom_pos P X yₐ y_b).ne']
theorem compl_eq_zero_iff_mul_eq_zero (P : MixedSdp n mₐ m_b) {X Z : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ ProperCone.psdCone (Fin n)) (hZ : Z ∈ ProperCone.psdCone (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.compl X Z yₐ y_b = 0 ↔ X.toMatrix * Z.toMatrix = 0 :=
  (P.compl_eq_zero_iff X Z yₐ y_b).trans
    (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX hZ)
/-- Approximate complementarity $\texttt{compl}^*$ used before projecting onto $\mathcal{S}_+^n$. -/
@[expose] noncomputable def complApprox (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  |inner ℝ X (P.dualSlack yₐ y_b)| / (1 + |P.primalObj X| + |P.dualObj yₐ y_b|)
lemma complApprox_def (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : P.complApprox X yₐ y_b =
    |inner ℝ X (P.dualSlack yₐ y_b)| / (1 + |P.primalObj X| + |P.dualObj yₐ y_b|) := rfl
theorem complApprox_nonneg (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    0 ≤ P.complApprox X yₐ y_b := div_nonneg (abs_nonneg _) (obj_denom_pos P X yₐ y_b).le
theorem complApprox_eq_zero_iff (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.complApprox X yₐ y_b = 0 ↔ inner ℝ X (P.dualSlack yₐ y_b) = 0 := by
  rw [complApprox_def, div_eq_zero_iff, or_iff_left (obj_denom_pos P X yₐ y_b).ne', abs_eq_zero]
/-- Maximum relative KKT error
$\max\{\texttt{pinf}, \texttt{gap}, \texttt{dinf}, \texttt{compl}\}$. -/
@[expose] noncomputable def maxError (P : MixedSdp n mₐ m_b) (X Z : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  max (max (P.pinf X) (P.gap X yₐ y_b)) (max (P.dinf yₐ y_b Z) (P.compl X Z yₐ y_b))
lemma maxError_def (P : MixedSdp n mₐ m_b) (X Z : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : P.maxError X Z yₐ y_b =
    max (max (P.pinf X) (P.gap X yₐ y_b)) (max (P.dinf yₐ y_b Z) (P.compl X Z yₐ y_b)) := rfl
theorem maxError_nonneg (P : MixedSdp n mₐ m_b) (X Z : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    0 ≤ P.maxError X Z yₐ y_b := (P.pinf_nonneg X).trans ((le_max_left _ _).trans (le_max_left _ _))
lemma pinf_le_maxError (P : MixedSdp n mₐ m_b) (X Z : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.pinf X ≤ P.maxError X Z yₐ y_b := (le_max_left _ _).trans (le_max_left _ _)
lemma gap_le_maxError (P : MixedSdp n mₐ m_b) (X Z : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.gap X yₐ y_b ≤ P.maxError X Z yₐ y_b := (le_max_right _ _).trans (le_max_left _ _)
lemma dinf_le_maxError (P : MixedSdp n mₐ m_b) (X Z : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.dinf yₐ y_b Z ≤ P.maxError X Z yₐ y_b := (le_max_left _ _).trans (le_max_right _ _)
lemma compl_le_maxError (P : MixedSdp n mₐ m_b) (X Z : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.compl X Z yₐ y_b ≤ P.maxError X Z yₐ y_b := (le_max_right _ _).trans (le_max_right _ _)
/-- Stopping criterion $\max\{\texttt{pinf}, \texttt{gap}, \texttt{dinf}, \texttt{compl}\} <
\texttt{tol}$. -/
@[expose] def meetsStoppingTol (P : MixedSdp n mₐ m_b) (X Z : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (tol : ℝ) : Prop :=
  P.maxError X Z yₐ y_b < tol
lemma meetsStoppingTol_def (P : MixedSdp n mₐ m_b) (X Z : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (tol : ℝ) :
    P.meetsStoppingTol X Z yₐ y_b tol = (P.maxError X Z yₐ y_b < tol) := rfl
@[simp, grind =] lemma meetsStoppingTol_iff (P : MixedSdp n mₐ m_b)
    (X Z : Matrix.SymmFrobenius (Fin n)) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (tol : ℝ) : P.meetsStoppingTol X Z yₐ y_b tol ↔
    P.pinf X < tol ∧ P.gap X yₐ y_b < tol ∧ P.dinf yₐ y_b Z < tol ∧ P.compl X Z yₐ y_b < tol := by
  rw [meetsStoppingTol_def, maxError_def, max_lt_iff, max_lt_iff, max_lt_iff, and_assoc]
/-- Maximum of projection-free errors $\max\{\texttt{pinf}, \texttt{gap}, \texttt{compl}^*\}$. -/
@[expose]
noncomputable def maxApproxError (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  max (max (P.pinf X) (P.gap X yₐ y_b)) (P.complApprox X yₐ y_b)
lemma maxApproxError_def (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : P.maxApproxError X yₐ
    y_b = max (max (P.pinf X) (P.gap X yₐ y_b)) (P.complApprox X yₐ y_b) := rfl
theorem maxApproxError_nonneg (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    0 ≤ P.maxApproxError X yₐ y_b := (P.complApprox_nonneg X yₐ y_b).trans (le_max_right _ _)
/-- Trigger condition $\max\{\texttt{pinf}, \texttt{gap}, \texttt{compl}^*\} < \texttt{tol}$. -/
@[expose] def triggersZCheck (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (tol : ℝ) : Prop :=
  P.maxApproxError X yₐ y_b < tol
lemma triggersZCheck_def (P : MixedSdp n mₐ m_b) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (tol : ℝ) :
    P.triggersZCheck X yₐ y_b tol = (P.maxApproxError X yₐ y_b < tol) := rfl
@[simp, grind =] lemma triggersZCheck_iff (P : MixedSdp n mₐ m_b)
    (X : Matrix.SymmFrobenius (Fin n)) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (tol : ℝ) : P.triggersZCheck X yₐ y_b tol ↔
    P.pinf X < tol ∧ P.gap X yₐ y_b < tol ∧ P.complApprox X yₐ y_b < tol := by
  rw [triggersZCheck_def, maxApproxError_def, max_lt_iff, max_lt_iff, and_assoc]

theorem complApprox_eq_compl_of_dinf_eq_zero (P : MixedSdp n mₐ m_b)
    {X Z : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ ProperCone.psdCone (Fin n))
    (hZ : Z ∈ ProperCone.psdCone (Fin n)) {yₐ : EuclideanSpace ℝ (Fin mₐ)}
    {y_b : EuclideanSpace ℝ (Fin m_b)} (hdinf : P.dinf yₐ y_b Z = 0) :
    P.complApprox X yₐ y_b = P.compl X Z yₐ y_b := by
  rw [complApprox_def, compl_def, (P.dinf_eq_zero_iff yₐ y_b Z).mp hdinf,
    abs_of_nonneg (ProperCone.inner_nonneg_of_mem_psdCone hX hZ)]
theorem complApprox_eq_compl_of_mem_psdCone (P : MixedSdp n mₐ m_b)
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ ProperCone.psdCone (Fin n))
    {yₐ : EuclideanSpace ℝ (Fin mₐ)} {y_b : EuclideanSpace ℝ (Fin m_b)}
    (hZ : P.dualSlack yₐ y_b ∈ ProperCone.psdCone (Fin n)) :
    P.complApprox X yₐ y_b = P.compl X (P.dualSlackProj yₐ y_b) yₐ y_b ∧
      P.maxApproxError X yₐ y_b = P.maxError X (P.dualSlackProj yₐ y_b) yₐ y_b := by
  have hdinf := (P.dinf_eq_zero_iff yₐ y_b (P.dualSlackProj yₐ y_b)).mpr
    ((P.dualSlackProj_eq_dualSlack_iff yₐ y_b).mpr hZ).symm
  have hc := P.complApprox_eq_compl_of_dinf_eq_zero hX (P.dualSlackProj_mem_psdCone yₐ y_b) hdinf
  exact ⟨hc, by rw [maxApproxError_def, maxError_def, hc, hdinf,
    max_eq_right (P.compl_nonneg hX (P.dualSlackProj_mem_psdCone yₐ y_b) yₐ y_b)]⟩

/-- **Exact zero-error KKT equivalence (general PSD slack `Z`)**. -/
theorem zero_error_iff_kkt_of_mem_psdCone (P : MixedSdp n mₐ m_b)
    {X Z : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ ProperCone.psdCone (Fin n))
    (hZ : Z ∈ ProperCone.psdCone (Fin n)) {yₐ : EuclideanSpace ℝ (Fin mₐ)}
    {y_b : EuclideanSpace ℝ (Fin m_b)} (hy_b : ∀ j, 0 ≤ y_b.ofLp j) :
    P.maxError X Z yₐ y_b = 0 ↔ P.IsKktTriple X yₐ y_b ∧ Z = P.dualSlack yₐ y_b := by
  have hall : P.maxError X Z yₐ y_b = 0 ↔
      P.pinf X = 0 ∧ P.gap X yₐ y_b = 0 ∧ P.dinf yₐ y_b Z = 0 ∧ P.compl X Z yₐ y_b = 0 :=
    ⟨fun h ↦ ⟨le_antisymm ((P.pinf_le_maxError X Z yₐ y_b).trans_eq h) (P.pinf_nonneg X),
        le_antisymm ((P.gap_le_maxError X Z yₐ y_b).trans_eq h) (P.gap_nonneg X yₐ y_b),
        le_antisymm ((P.dinf_le_maxError X Z yₐ y_b).trans_eq h) (P.dinf_nonneg yₐ y_b Z),
        le_antisymm ((P.compl_le_maxError X Z yₐ y_b).trans_eq h) (P.compl_nonneg hX hZ yₐ y_b)⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ by rw [maxError_def, h1, h2, h3, h4, max_self, max_self]⟩
  rw [hall, P.pinf_eq_zero_iff, P.gap_eq_zero_iff, P.dinf_eq_zero_iff, P.compl_eq_zero_iff]
  exact ⟨fun ⟨⟨ha, hb⟩, hg, hZ_eq, _⟩ ↦ ⟨(P.zero_gap_iff_kkt ((P.isPrimalFeasible_iff X).mpr
      ⟨hX, ha, hb⟩) ((P.isDualFeasible_iff yₐ y_b).mpr ⟨hy_b, hZ_eq ▸ hZ⟩)).mp hg, hZ_eq.symm⟩,
    fun ⟨hkkt, hZ_eq⟩ ↦ by
      subst hZ_eq; obtain ⟨hP, hD, htr, _⟩ := (P.isKktTriple_iff X yₐ y_b).mp hkkt
      exact ⟨((P.isPrimalFeasible_iff X).mp hP).2, (P.zero_gap_iff_kkt hP hD).mpr hkkt, rfl, htr⟩⟩

/-- **Exact zero-error KKT equivalence** at `Z = P.dualSlackProj yₐ y_b`. -/
theorem zero_error_iff_kkt (P : MixedSdp n mₐ m_b)
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ ProperCone.psdCone (Fin n))
    {yₐ : EuclideanSpace ℝ (Fin mₐ)} {y_b : EuclideanSpace ℝ (Fin m_b)}
    (hy_b : ∀ j, 0 ≤ y_b.ofLp j) :
    P.maxError X (P.dualSlackProj yₐ y_b) yₐ y_b = 0 ↔ P.IsKktTriple X yₐ y_b := by
  rw [P.zero_error_iff_kkt_of_mem_psdCone hX (P.dualSlackProj_mem_psdCone yₐ y_b) hy_b]
  exact ⟨fun h ↦ h.1, fun hkkt ↦ ⟨hkkt,
    P.dualSlackProj_eq_of_isDualFeasible ((P.isKktTriple_iff X yₐ y_b).mp hkkt).2.1⟩⟩
theorem optimal_of_zero_error (P : MixedSdp n mₐ m_b)
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ ProperCone.psdCone (Fin n))
    {yₐ : EuclideanSpace ℝ (Fin mₐ)} {y_b : EuclideanSpace ℝ (Fin m_b)}
    (hy_b : ∀ j, 0 ≤ y_b.ofLp j)
    (herr : P.maxError X (P.dualSlackProj yₐ y_b) yₐ y_b = 0) :
    P.IsKktTriple X yₐ y_b ∧ (∀ X', P.IsPrimalFeasible X' → P.primalObj X ≤ P.primalObj X') ∧
      (∀ yₐ' y_b', P.IsDualFeasible yₐ' y_b' → P.dualObj yₐ' y_b' ≤ P.dualObj yₐ y_b) := by
  obtain ⟨hP, hD, _, _⟩ := (P.isKktTriple_iff X yₐ y_b).mp ((P.zero_error_iff_kkt hX hy_b).mp herr)
  exact P.optimal_of_zero_gap hP hD
    ((P.zero_gap_iff_kkt hP hD).mpr ((P.zero_error_iff_kkt hX hy_b).mp herr))
theorem meetsStoppingTol_of_isKktTriple (P : MixedSdp n mₐ m_b)
    {X : Matrix.SymmFrobenius (Fin n)} {yₐ : EuclideanSpace ℝ (Fin mₐ)}
    {y_b : EuclideanSpace ℝ (Fin m_b)} (hkkt : P.IsKktTriple X yₐ y_b) {tol : ℝ} (htol : 0 < tol) :
    P.meetsStoppingTol X (P.dualSlackProj yₐ y_b) yₐ y_b tol ∧
      P.triggersZCheck X yₐ y_b tol := by
  obtain ⟨hP, hD, _, _⟩ := (P.isKktTriple_iff X yₐ y_b).mp hkkt
  have hX := ((P.isPrimalFeasible_iff X).mp hP).1
  rw [meetsStoppingTol_def, triggersZCheck_def,
    (P.complApprox_eq_compl_of_mem_psdCone hX ((P.isDualFeasible_iff yₐ y_b).mp hD).2).2,
    (P.zero_error_iff_kkt hX ((P.isDualFeasible_iff yₐ y_b).mp hD).1).mpr hkkt]
  exact ⟨htol, htol⟩

end StoppingCriteria

end MixedSdp

/-! ### 3. Block-diagonal symmetric matrix embedding and extraction -/

section BlockDiagonalSymm

lemma blockDiagonal'_reindex_isSymm {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    ((Matrix.blockDiagonal' fun r ↦ (X r).toMatrix).reindex
      finSigmaFinEquiv finSigmaFinEquiv).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_reindex, Matrix.blockDiagonal'_transpose]
  simp only [Matrix.SymmFrobenius.transpose_toMatrix]

/-- Embed `X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))` into
`Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))` via `finSigmaFinEquiv` and
`Matrix.blockDiagonal'`. -/
@[expose]
def blockDiagSymm {q : ℕ} {n : Fin q → ℕ} (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r)) :=
  Matrix.SymmFrobenius.ofIsSymm
    ((Matrix.blockDiagonal' fun r ↦ (X r).toMatrix).reindex finSigmaFinEquiv finSigmaFinEquiv)
    (blockDiagonal'_reindex_isSymm X)
lemma blockDiagSymm_def {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : blockDiagSymm X =
    Matrix.SymmFrobenius.ofIsSymm
      ((Matrix.blockDiagonal' fun r ↦ (X r).toMatrix).reindex finSigmaFinEquiv finSigmaFinEquiv)
      (blockDiagonal'_reindex_isSymm X) := rfl
theorem toMatrix_blockDiagSymm {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : (blockDiagSymm X).toMatrix =
    (Matrix.blockDiagonal' fun r ↦ (X r).toMatrix).reindex finSigmaFinEquiv finSigmaFinEquiv := rfl
@[simp, grind =] lemma toMatrix_blockDiagSymm_apply_eq {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) (r : Fin q) (i j : Fin (n r)) :
    (blockDiagSymm X).toMatrix (finSigmaFinEquiv ⟨r, i⟩) (finSigmaFinEquiv ⟨r, j⟩) =
      (X r).toMatrix i j := by
  rw [toMatrix_blockDiagSymm, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]
lemma toMatrix_blockDiagSymm_apply_ne {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) {r₁ r₂ : Fin q} (hr : r₁ ≠ r₂)
    (i : Fin (n r₁)) (j : Fin (n r₂)) :
    (blockDiagSymm X).toMatrix (finSigmaFinEquiv ⟨r₁, i⟩) (finSigmaFinEquiv ⟨r₂, j⟩) = 0 := by
  rw [toMatrix_blockDiagSymm, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact Matrix.blockDiagonal'_apply_ne (fun r ↦ (X r).toMatrix) i j hr
@[simp] lemma blockDiagSymm_zero {q : ℕ} {n : Fin q → ℕ} :
    blockDiagSymm (0 : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) = 0 := by
  apply Matrix.SymmFrobenius.toMatrix_injective; ext a b
  simp [toMatrix_blockDiagSymm, Matrix.blockDiagonal'_apply]
lemma blockDiagSymm_add {q : ℕ} {n : Fin q → ℕ}
    (X Y : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    blockDiagSymm (X + Y) = blockDiagSymm X + blockDiagSymm Y := by
  apply Matrix.SymmFrobenius.toMatrix_injective; ext a b
  simp only [toMatrix_blockDiagSymm, map_add, Pi.add_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.add_apply, Matrix.blockDiagonal'_apply]; split_ifs <;> simp
lemma blockDiagSymm_neg {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    blockDiagSymm (-X) = -blockDiagSymm X := by
  apply Matrix.SymmFrobenius.toMatrix_injective; ext a b
  simp only [toMatrix_blockDiagSymm, map_neg, Pi.neg_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.neg_apply, Matrix.blockDiagonal'_apply]; split_ifs <;> simp
lemma blockDiagSymm_sub {q : ℕ} {n : Fin q → ℕ}
    (X Y : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    blockDiagSymm (X - Y) = blockDiagSymm X - blockDiagSymm Y := by
  rw [sub_eq_add_neg, blockDiagSymm_add, blockDiagSymm_neg, ← sub_eq_add_neg]
lemma blockDiagSymm_smul {q : ℕ} {n : Fin q → ℕ} (c : ℝ)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    blockDiagSymm (c • X) = c • blockDiagSymm X := by
  apply Matrix.SymmFrobenius.toMatrix_injective; ext a b
  simp only [toMatrix_blockDiagSymm, map_smul, Pi.smul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.blockDiagonal'_apply]
  split_ifs <;> simp
lemma blockDiagSymm_sum {q : ℕ} {n : Fin q → ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    blockDiagSymm (∑ i ∈ s, f i) = ∑ i ∈ s, blockDiagSymm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, blockDiagSymm_add, ih, Finset.sum_insert ha]
theorem continuous_blockDiagSymm {q : ℕ} {n : Fin q → ℕ} : Continuous (blockDiagSymm (n := n)) := by
  have hiso : Isometry (Matrix.SymmFrobenius.toMatrix (n := Fin (∑ r : Fin q, n r))) :=
    isometry_iff_dist_eq.mpr fun _ _ ↦ rfl
  rw [hiso.isEmbedding.continuous_iff]
  exact Continuous.matrix_submatrix (Continuous.matrix_blockDiagonal'
    (continuous_pi fun r ↦ Matrix.SymmFrobenius.continuous_toMatrix.comp (continuous_apply r))) _ _

lemma blockExtractSymm_isSymm {q : ℕ} {n : Fin q → ℕ}
    (X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))) (r : Fin q) :
    (X.toMatrix.submatrix (fun i : Fin (n r) ↦ finSigmaFinEquiv ⟨r, i⟩)
      (fun j : Fin (n r) ↦ finSigmaFinEquiv ⟨r, j⟩)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_submatrix, X.transpose_toMatrix]

/-- Extract the `r`-th diagonal symmetric block from
`X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))`. -/
@[expose] def blockExtractSymm {q : ℕ} {n : Fin q → ℕ}
    (X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))) (r : Fin q) :
    Matrix.SymmFrobenius (Fin (n r)) :=
  Matrix.SymmFrobenius.ofIsSymm _ (blockExtractSymm_isSymm X r)
lemma blockExtractSymm_def {q : ℕ} {n : Fin q → ℕ}
    (X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))) (r : Fin q) : blockExtractSymm X r =
    Matrix.SymmFrobenius.ofIsSymm _ (blockExtractSymm_isSymm X r) := rfl
theorem toMatrix_blockExtractSymm {q : ℕ} {n : Fin q → ℕ}
    (X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))) (r : Fin q) :
    (blockExtractSymm X r).toMatrix = X.toMatrix.submatrix
      (fun i : Fin (n r) ↦ finSigmaFinEquiv ⟨r, i⟩)
      (fun j : Fin (n r) ↦ finSigmaFinEquiv ⟨r, j⟩) := rfl
@[simp, grind =] lemma toMatrix_blockExtractSymm_apply {q : ℕ} {n : Fin q → ℕ}
    (X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))) (r : Fin q) (i j : Fin (n r)) :
    (blockExtractSymm X r).toMatrix i j =
      X.toMatrix (finSigmaFinEquiv ⟨r, i⟩) (finSigmaFinEquiv ⟨r, j⟩) := rfl
@[simp] theorem blockExtractSymm_blockDiagSymm {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) (r : Fin q) :
    blockExtractSymm (blockDiagSymm X) r = X r := by ext i j; simp
@[simp] theorem blockExtractSymm_blockDiagSymm_fun {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    blockExtractSymm (blockDiagSymm X) = X := funext (blockExtractSymm_blockDiagSymm X)
theorem blockDiagSymm_injective {q : ℕ} {n : Fin q → ℕ} :
    Function.Injective (blockDiagSymm (q := q) (n := n)) := fun X Y h ↦ funext fun r ↦ by
  rw [← blockExtractSymm_blockDiagSymm X r, h, blockExtractSymm_blockDiagSymm Y r]
@[simp] lemma blockDiagSymm_inj {q : ℕ} {n : Fin q → ℕ}
    {X Y : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))} :
    blockDiagSymm X = blockDiagSymm Y ↔ X = Y := blockDiagSymm_injective.eq_iff

theorem inner_blockDiagSymm_left {q : ℕ} {n : Fin q → ℕ}
    (A : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))) :
    inner ℝ (blockDiagSymm A) X = ∑ r : Fin q, inner ℝ (A r) (blockExtractSymm X r) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, ← finSigmaFinEquiv.sum_comp]
  simp_rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single r₁ (fun r₂ _ hr₂ ↦ Finset.sum_eq_zero fun i _ ↦
    Finset.sum_eq_zero fun j _ ↦ by rw [toMatrix_blockDiagSymm_apply_ne A hr₂.symm i j, zero_mul])
    (fun h ↦ (h (Finset.mem_univ r₁)).elim), Matrix.SymmFrobenius.inner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [toMatrix_blockDiagSymm_apply_eq, toMatrix_blockExtractSymm_apply]
theorem inner_blockDiagSymm_right {q : ℕ} {n : Fin q → ℕ}
    (X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r)))
    (A : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    inner ℝ X (blockDiagSymm A) = ∑ r : Fin q, inner ℝ (blockExtractSymm X r) (A r) := by
  rw [real_inner_comm, inner_blockDiagSymm_left]
  exact Finset.sum_congr rfl fun r _ ↦ real_inner_comm _ _
@[simp] theorem inner_blockDiagSymm {q : ℕ} {n : Fin q → ℕ}
    (A X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    inner ℝ (blockDiagSymm A) (blockDiagSymm X) = ∑ r : Fin q, inner ℝ (A r) (X r) := by
  rw [inner_blockDiagSymm_left, blockExtractSymm_blockDiagSymm_fun]

private lemma dotProduct_blockDiagonal'_mulVec {q : ℕ} {n : Fin q → ℕ}
    (B : ∀ r : Fin q, Matrix (Fin (n r)) (Fin (n r)) ℝ) (v : (Σ r : Fin q, Fin (n r)) → ℝ) :
    star v ⬝ᵥ (Matrix.blockDiagonal' B *ᵥ v) =
      ∑ r : Fin q, star (fun j ↦ v ⟨r, j⟩) ⬝ᵥ (B r *ᵥ fun j ↦ v ⟨r, j⟩) := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  rw [Finset.sum_eq_single r (fun r' _ hr' ↦ Finset.sum_eq_zero fun k _ ↦ by
    rw [Matrix.blockDiagonal'_apply_ne B j k hr'.symm, zero_mul])
    (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
private lemma posSemidef_blockDiagonal' {q : ℕ} {n : Fin q → ℕ}
    {B : ∀ r : Fin q, Matrix (Fin (n r)) (Fin (n r)) ℝ} (hB : ∀ r : Fin q, (B r).PosSemidef) :
    (Matrix.blockDiagonal' B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_blockDiagonal'_iff.mpr fun r ↦ (hB r).isHermitian) fun v ↦ ?_
  rw [dotProduct_blockDiagonal'_mulVec]
  exact Finset.sum_nonneg fun r _ ↦ by
    simpa only [star_trivial] using (hB r).dotProduct_mulVec_nonneg (fun j ↦ v ⟨r, j⟩)
private lemma posDef_blockDiagonal' {q : ℕ} {n : Fin q → ℕ}
    {B : ∀ r : Fin q, Matrix (Fin (n r)) (Fin (n r)) ℝ} (hB : ∀ r : Fin q, (B r).PosDef) :
    (Matrix.blockDiagonal' B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_blockDiagonal'_iff.mpr fun r ↦ (hB r).isHermitian) fun v hv ↦ ?_
  have hex : ∃ r₀ : Fin q, (fun j : Fin (n r₀) ↦ v ⟨r₀, j⟩) ≠ 0 := by
    by_contra! hall; exact hv (funext fun ⟨r, j⟩ ↦ congrFun (hall r) j)
  obtain ⟨r₀, hr₀⟩ := hex; rw [dotProduct_blockDiagonal'_mulVec]
  exact Finset.sum_pos' (fun r _ ↦ by
      simpa only [star_trivial] using (hB r).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨r₀, Finset.mem_univ r₀, by simpa only [star_trivial] using (hB r₀).dotProduct_mulVec_pos hr₀⟩

theorem blockExtractSymm_mem_psdCone {q : ℕ} {n : Fin q → ℕ}
    {X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))}
    (hX : X ∈ ProperCone.psdCone (Fin (∑ r : Fin q, n r))) (r : Fin q) :
    blockExtractSymm X r ∈ ProperCone.psdCone (Fin (n r)) := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_blockExtractSymm]
  exact (ProperCone.mem_psdCone_iff.mp hX).submatrix _
theorem blockDiagSymm_mem_psdCone_iff {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    blockDiagSymm X ∈ ProperCone.psdCone (Fin (∑ r : Fin q, n r)) ↔
      ∀ r : Fin q, X r ∈ ProperCone.psdCone (Fin (n r)) :=
  ⟨fun h r ↦ by simpa only [blockExtractSymm_blockDiagSymm] using blockExtractSymm_mem_psdCone h r,
   fun h ↦ by
    rw [ProperCone.mem_psdCone_iff, toMatrix_blockDiagSymm, Matrix.reindex_apply,
      Matrix.posSemidef_submatrix_equiv]
    exact posSemidef_blockDiagonal' fun r ↦ ProperCone.mem_psdCone_iff.mp (h r)⟩
theorem blockExtractSymm_mem_interior_psdCone {q : ℕ} {n : Fin q → ℕ}
    {X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))}
    (hX : X ∈ interior (ProperCone.psdCone (Fin (∑ r : Fin q, n r)) : Set _)) (r : Fin q) :
    blockExtractSymm X r ∈ interior (ProperCone.psdCone (Fin (n r)) : Set _) := by
  rw [ProperCone.mem_interior_psdCone_iff, toMatrix_blockExtractSymm]
  exact (ProperCone.mem_interior_psdCone_iff.mp hX).submatrix fun _ _ h ↦ by
    cases finSigmaFinEquiv.injective h; rfl
theorem blockDiagSymm_mem_interior_psdCone_iff {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    blockDiagSymm X ∈ interior (ProperCone.psdCone (Fin (∑ r : Fin q, n r)) : Set _) ↔
      ∀ r : Fin q, X r ∈ interior (ProperCone.psdCone (Fin (n r)) : Set _) :=
  ⟨fun h r ↦ by
    simpa only [blockExtractSymm_blockDiagSymm] using blockExtractSymm_mem_interior_psdCone h r,
   fun h ↦ by
    rw [ProperCone.mem_interior_psdCone_iff, toMatrix_blockDiagSymm, Matrix.reindex_apply]
    exact (posDef_blockDiagonal' fun r ↦ ProperCone.mem_interior_psdCone_iff.mp (h r)).submatrix
      finSigmaFinEquiv.symm.injective⟩
theorem psdCone_proj_blockDiagSymm {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    (ProperCone.psdCone (Fin (∑ r : Fin q, n r))).proj (blockDiagSymm X) =
      blockDiagSymm fun r ↦ (ProperCone.psdCone (Fin (n r))).proj (X r) := by
  symm; rw [ProperCone.eq_proj_iff]
  refine ⟨(blockDiagSymm_mem_psdCone_iff _).mpr fun r ↦ ProperCone.proj_mem _ _,
    by rw [← blockDiagSymm_sub, inner_blockDiagSymm]
       exact Finset.sum_eq_zero fun r _ ↦ ProperCone.inner_sub_proj_self _ _,
    by rw [ProperCone.mem_polar_psdCone_iff, ← blockDiagSymm_sub, ← blockDiagSymm_neg,
         blockDiagSymm_mem_psdCone_iff]
       exact fun r ↦ ProperCone.mem_polar_psdCone_iff.mp (ProperCone.sub_proj_mem_polar _ _)⟩

/-- Blockwise entrywise maximum norm $\max_{r} \lVert X_r \rVert_\infty$, `0` when `q = 0`. -/
@[expose, nolint defsWithUnderscore] noncomputable def blockMatMaxNorm {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : ℝ :=
  if hq : 0 < q then
    Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩ fun r ↦ matMaxNorm (X r).toMatrix
  else 0
lemma blockMatMaxNorm_def {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : blockMatMaxNorm X =
      if hq : 0 < q then Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩ fun r ↦
        matMaxNorm (X r).toMatrix else 0 := rfl
theorem blockMatMaxNorm_nonneg {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : 0 ≤ blockMatMaxNorm X := by
  rw [blockMatMaxNorm_def]; split_ifs with hq
  · exact (matMaxNorm_nonneg _).trans
      (Finset.le_sup' (fun r : Fin q ↦ matMaxNorm (X r).toMatrix) (Finset.mem_univ ⟨0, hq⟩))
  · exact le_rfl
@[simp] theorem matMaxNorm_toMatrix_blockDiagSymm {q : ℕ} {n : Fin q → ℕ}
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    matMaxNorm (blockDiagSymm X).toMatrix = blockMatMaxNorm X := by
  refine le_antisymm ?_ ?_
  · rw [matMaxNorm_le_iff _ (blockMatMaxNorm_nonneg X)]; intro a b
    let pa := finSigmaFinEquiv.symm a; let pb := finSigmaFinEquiv.symm b
    rw [← finSigmaFinEquiv.apply_symm_apply a, ← finSigmaFinEquiv.apply_symm_apply b]
    change |(blockDiagSymm X).toMatrix (finSigmaFinEquiv pa) (finSigmaFinEquiv pb)| ≤
      blockMatMaxNorm X
    rcases eq_or_ne pa.1 pb.1 with hblk | hblk
    · rcases pa with ⟨r₁, i⟩; rcases pb with ⟨r₂, j⟩; dsimp only at hblk; subst hblk
      rw [toMatrix_blockDiagSymm_apply_eq]
      refine (abs_le_matMaxNorm _ i j).trans ?_
      rw [blockMatMaxNorm_def]; split_ifs with hq
      · exact Finset.le_sup' (fun r : Fin q ↦ matMaxNorm (X r).toMatrix) (Finset.mem_univ r₁)
      · exact absurd r₁.pos hq
    · rw [toMatrix_blockDiagSymm_apply_ne _ hblk]
      simpa only [abs_zero] using blockMatMaxNorm_nonneg X
  · rw [blockMatMaxNorm_def]; split_ifs with hq
    · refine Finset.sup'_le _ _ fun r _ ↦ (matMaxNorm_le_iff _ (matMaxNorm_nonneg _)).mpr
        fun i j ↦ ?_
      rw [← toMatrix_blockDiagSymm_apply_eq X r i j]; exact abs_le_matMaxNorm _ _ _
    · exact matMaxNorm_nonneg _
end BlockDiagonalSymm
/-! ### 4. Multi-block SDPs (`sec:multi-block`) and exact reduction to `MixedSdp` -/
/-- Multi-block mixed linear SDP with `q` PSD block variables $X_r \in \mathcal{S}_+^{n_r}$,
`mₐ` equality constraints, and `m_b` inequality constraints. -/
@[ext] structure MultiBlockSdp {q : ℕ} (n : Fin q → ℕ) (mₐ m_b : ℕ) where
  /-- Symmetric block cost matrices $C_r \in \mathcal{S}^{n_r}$. -/
  C : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))
  /-- Symmetric block equality constraint matrices $A_{i,r} \in \mathcal{S}^{n_r}$. -/
  A : Fin mₐ → ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))
  /-- Symmetric block inequality constraint matrices $B_{j,r} \in \mathcal{S}^{n_r}$. -/
  B : Fin m_b → ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))
  /-- Right-hand side vector $a \in \mathbb{R}^{m_a}$ for equality constraints. -/
  a : Fin mₐ → ℝ
  /-- Right-hand side vector $b \in \mathbb{R}^{m_b}$ for inequality constraints. -/
  b : Fin m_b → ℝ
/-- Blockwise Barvinok–Pataki rank parameter
$k_r = \min(n_r, \lceil \sqrt{2(m_a + m_b)} \rceil)$. -/
@[expose] def multiBlockRank {q : ℕ} (n : Fin q → ℕ) (mₐ m_b : ℕ) (r : Fin q) : ℕ :=
  barvinokPatakiRank (n r) mₐ m_b
lemma multiBlockRank_def {q : ℕ} (n : Fin q → ℕ) (mₐ m_b : ℕ) (r : Fin q) :
    multiBlockRank n mₐ m_b r = barvinokPatakiRank (n r) mₐ m_b := rfl
@[simp, grind =] lemma multiBlockRank_apply {q : ℕ} (n : Fin q → ℕ) (mₐ m_b : ℕ) (r : Fin q) :
    multiBlockRank n mₐ m_b r = barvinokPatakiRank (n r) mₐ m_b := rfl
theorem multiBlockRank_le {q : ℕ} (n : Fin q → ℕ) (mₐ m_b : ℕ) (r : Fin q) :
    multiBlockRank n mₐ m_b r ≤ n r := (barvinokPatakiRank_spec (n r) mₐ m_b).1
theorem multiBlockRank_spec {q : ℕ} (n : Fin q → ℕ) (mₐ m_b : ℕ) (r : Fin q) :
    let k0 := if mₐ + m_b = 0 then 0 else Nat.sqrt (2 * (mₐ + m_b) - 1) + 1
    multiBlockRank n mₐ m_b r ≤ n r ∧ mₐ + m_b ≤ k0 * (k0 + 1) / 2 ∧
      (n r ≤ multiBlockRank n mₐ m_b r ∨ mₐ + m_b ≤ multiBlockRank n mₐ m_b r *
        (multiBlockRank n mₐ m_b r + 1) / 2) ∧ (1 ≤ mₐ + m_b → (k0 - 1) ^ 2 < 2 * (mₐ + m_b) ∧
          2 * (mₐ + m_b) ≤ k0 ^ 2 ∧ mₐ + m_b < k0 * (k0 + 1) / 2) :=
  barvinokPatakiRank_spec (n r) mₐ m_b
/-- Multi-block initial penalty parameter $\mu = \sqrt{\max\{n_1, \dots, n_q\}}$. -/
@[expose] noncomputable def multiBlockMuStart {q : ℕ} (n : Fin q → ℕ) : ℝ :=
  Real.sqrt ((Finset.univ.sup fun r : Fin q ↦ n r : ℕ))
lemma multiBlockMuStart_def {q : ℕ} (n : Fin q → ℕ) :
    multiBlockMuStart n = Real.sqrt ((Finset.univ.sup fun r : Fin q ↦ n r : ℕ)) := rfl
theorem multiBlockMuStart_nonneg {q : ℕ} (n : Fin q → ℕ) : 0 ≤ multiBlockMuStart n :=
  Real.sqrt_nonneg _
theorem le_multiBlockMuStart_sq {q : ℕ} (n : Fin q → ℕ) (r : Fin q) :
    (n r : ℝ) ≤ multiBlockMuStart n ^ 2 := by
  rw [multiBlockMuStart_def, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast Finset.le_sup (f := fun s : Fin q ↦ n s) (Finset.mem_univ r)
theorem multiBlockMuStart_pos_of_pos {q : ℕ} (n : Fin q → ℕ) {r : Fin q} (hr : 0 < n r) :
    0 < multiBlockMuStart n :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr
    (hr.trans_le (Finset.le_sup (f := fun s : Fin q ↦ n s) (Finset.mem_univ r))))

namespace MultiBlockSdp

section OperatorsAndEmbedding

variable {q : ℕ} {n : Fin q → ℕ} {mₐ m_b : ℕ}

/-- Multi-block equality operator $\mathcal{A}(X)_i = \sum_r \langle A_{i,r}, X_r \rangle$. -/
@[expose, nolint defsWithUnderscore] noncomputable def eqOp (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : EuclideanSpace ℝ (Fin mₐ) :=
  WithLp.toLp 2 fun i ↦ ∑ r : Fin q, inner ℝ (M.A i r) (X r)
lemma eqOp_def (M : MultiBlockSdp n mₐ m_b) (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    M.eqOp X = WithLp.toLp 2 fun i ↦ ∑ r : Fin q, inner ℝ (M.A i r) (X r) := rfl
@[simp, grind =] lemma eqOp_apply (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) (i : Fin mₐ) :
    (M.eqOp X).ofLp i = ∑ r : Fin q, inner ℝ (M.A i r) (X r) := rfl
/-- Multi-block inequality operator $\mathcal{B}(X)_j = \sum_r \langle B_{j,r}, X_r \rangle$. -/
@[expose, nolint defsWithUnderscore] noncomputable def ineqOp (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : EuclideanSpace ℝ (Fin m_b) :=
  WithLp.toLp 2 fun j ↦ ∑ r : Fin q, inner ℝ (M.B j r) (X r)
lemma ineqOp_def (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    M.ineqOp X = WithLp.toLp 2 fun j ↦ ∑ r : Fin q, inner ℝ (M.B j r) (X r) := rfl
@[simp, grind =] lemma ineqOp_apply (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) (j : Fin m_b) :
    (M.ineqOp X).ofLp j = ∑ r : Fin q, inner ℝ (M.B j r) (X r) := rfl
/-- Formal equality adjoint $\mathcal{A}^\top(y^a)_r = \sum_{i=1}^{m_a} y_i^a A_{i,r}$. -/
@[expose] def eqAdjoint (M : MultiBlockSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (r : Fin q) :
    Matrix.SymmFrobenius (Fin (n r)) := ∑ i : Fin mₐ, yₐ.ofLp i • M.A i r
lemma eqAdjoint_def (M : MultiBlockSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ)) (r : Fin q) :
    M.eqAdjoint yₐ r = ∑ i : Fin mₐ, yₐ.ofLp i • M.A i r := rfl
/-- Formal inequality adjoint $\mathcal{B}^\top(y^b)_r = \sum_{j=1}^{m_b} y_j^b B_{j,r}$. -/
@[expose, nolint defsWithUnderscore]
def ineqAdjoint (M : MultiBlockSdp n mₐ m_b) (y_b : EuclideanSpace ℝ (Fin m_b)) (r : Fin q) :
    Matrix.SymmFrobenius (Fin (n r)) := ∑ j : Fin m_b, y_b.ofLp j • M.B j r
lemma ineqAdjoint_def (M : MultiBlockSdp n mₐ m_b) (y_b : EuclideanSpace ℝ (Fin m_b)) (r : Fin q) :
    M.ineqAdjoint y_b r = ∑ j : Fin m_b, y_b.ofLp j • M.B j r := rfl
/-- Multi-block primal objective $\sum_{r=1}^q \langle C_r, X_r \rangle$. -/
@[expose, nolint defsWithUnderscore] noncomputable def primalObj (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : ℝ := ∑ r : Fin q, inner ℝ (M.C r) (X r)
lemma primalObj_def (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    M.primalObj X = ∑ r : Fin q, inner ℝ (M.C r) (X r) := rfl
@[simp, grind =] lemma primalObj_apply (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    M.primalObj X = ∑ r : Fin q, inner ℝ (M.C r) (X r) := rfl
/-- Multi-block dual objective $\langle a, y^a \rangle + \langle b, y^b \rangle$. -/
@[expose, nolint defsWithUnderscore] noncomputable def dualObj (M : MultiBlockSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  inner ℝ (WithLp.toLp 2 M.a) yₐ + inner ℝ (WithLp.toLp 2 M.b) y_b
lemma dualObj_def (M : MultiBlockSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.dualObj yₐ y_b = inner ℝ (WithLp.toLp 2 M.a) yₐ + inner ℝ (WithLp.toLp 2 M.b) y_b := rfl
@[simp, grind =] lemma dualObj_apply (M : MultiBlockSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.dualObj yₐ y_b = inner ℝ (WithLp.toLp 2 M.a) yₐ + inner ℝ (WithLp.toLp 2 M.b) y_b := rfl
/-- Multi-block dual slack $Z_r = C_r - \mathcal{A}^\top(y^a)_r - \mathcal{B}^\top(y^b)_r$. -/
@[expose] def dualSlack (M : MultiBlockSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (r : Fin q) : Matrix.SymmFrobenius (Fin (n r)) :=
  M.C r - M.eqAdjoint yₐ r - M.ineqAdjoint y_b r
lemma dualSlack_def (M : MultiBlockSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (r : Fin q) :
    M.dualSlack yₐ y_b r = M.C r - M.eqAdjoint yₐ r - M.ineqAdjoint y_b r := rfl
@[simp, grind =] lemma dualSlack_apply (M : MultiBlockSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (r : Fin q) :
    M.dualSlack yₐ y_b r = M.C r - M.eqAdjoint yₐ r - M.ineqAdjoint y_b r := rfl
/-- Primal feasibility predicate for a multi-block SDP. -/
@[expose, nolint defsWithUnderscore] def IsPrimalFeasible (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : Prop :=
  (∀ r : Fin q, X r ∈ ProperCone.psdCone (Fin (n r))) ∧
    M.eqOp X = WithLp.toLp 2 M.a ∧ ∀ j, M.b j ≤ (M.ineqOp X).ofLp j
lemma isPrimalFeasible_def (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : M.IsPrimalFeasible X =
    ((∀ r : Fin q, X r ∈ ProperCone.psdCone (Fin (n r))) ∧
      M.eqOp X = WithLp.toLp 2 M.a ∧ ∀ j, M.b j ≤ (M.ineqOp X).ofLp j) := rfl
@[simp, grind =] lemma isPrimalFeasible_iff (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : M.IsPrimalFeasible X ↔
    (∀ r : Fin q, X r ∈ ProperCone.psdCone (Fin (n r))) ∧
      M.eqOp X = WithLp.toLp 2 M.a ∧ ∀ j, M.b j ≤ (M.ineqOp X).ofLp j := Iff.rfl
/-- Dual feasibility predicate for a multi-block SDP. -/
@[expose, nolint defsWithUnderscore] def IsDualFeasible (M : MultiBlockSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : Prop :=
  (∀ j, 0 ≤ y_b.ofLp j) ∧ ∀ r : Fin q, M.dualSlack yₐ y_b r ∈ ProperCone.psdCone (Fin (n r))
lemma isDualFeasible_def (M : MultiBlockSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) : M.IsDualFeasible yₐ y_b = ((∀ j, 0 ≤ y_b.ofLp j) ∧
      ∀ r : Fin q, M.dualSlack yₐ y_b r ∈ ProperCone.psdCone (Fin (n r))) := rfl
@[simp, grind =] lemma isDualFeasible_iff (M : MultiBlockSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.IsDualFeasible yₐ y_b ↔ (∀ j, 0 ≤ y_b.ofLp j) ∧
      ∀ r : Fin q, M.dualSlack yₐ y_b r ∈ ProperCone.psdCone (Fin (n r)) := Iff.rfl
/-- Primal Slater strict feasibility for a multi-block SDP. -/
@[expose, nolint defsWithUnderscore] def IsPrimalSlater (M : MultiBlockSdp n mₐ m_b) : Prop :=
  ∃ X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)),
    (∀ r : Fin q, X r ∈ interior (ProperCone.psdCone (Fin (n r)) : Set _)) ∧
      M.eqOp X = WithLp.toLp 2 M.a ∧ ∀ j, M.b j < (M.ineqOp X).ofLp j
lemma isPrimalSlater_def (M : MultiBlockSdp n mₐ m_b) : M.IsPrimalSlater =
    (∃ X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)),
      (∀ r : Fin q, X r ∈ interior (ProperCone.psdCone (Fin (n r)) : Set _)) ∧
        M.eqOp X = WithLp.toLp 2 M.a ∧ ∀ j, M.b j < (M.ineqOp X).ofLp j) := rfl
@[simp, grind =] lemma isPrimalSlater_iff (M : MultiBlockSdp n mₐ m_b) : M.IsPrimalSlater ↔
    ∃ X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)),
      (∀ r : Fin q, X r ∈ interior (ProperCone.psdCone (Fin (n r)) : Set _)) ∧
        M.eqOp X = WithLp.toLp 2 M.a ∧ ∀ j, M.b j < (M.ineqOp X).ofLp j := Iff.rfl
/-- Dual Slater strict feasibility for a multi-block SDP. -/
@[expose, nolint defsWithUnderscore] def IsDualSlater (M : MultiBlockSdp n mₐ m_b) : Prop :=
  ∃ yₐ y_b, (∀ j, 0 < y_b.ofLp j) ∧
    ∀ r : Fin q, M.dualSlack yₐ y_b r ∈ interior (ProperCone.psdCone (Fin (n r)) : Set _)
lemma isDualSlater_def (M : MultiBlockSdp n mₐ m_b) : M.IsDualSlater =
    (∃ yₐ y_b, (∀ j, 0 < y_b.ofLp j) ∧
      ∀ r : Fin q, M.dualSlack yₐ y_b r ∈ interior (ProperCone.psdCone (Fin (n r)) : Set _)) := rfl
@[simp, grind =] lemma isDualSlater_iff (M : MultiBlockSdp n mₐ m_b) : M.IsDualSlater ↔
    ∃ yₐ y_b, (∀ j, 0 < y_b.ofLp j) ∧
      ∀ r : Fin q, M.dualSlack yₐ y_b r ∈ interior (ProperCone.psdCone (Fin (n r)) : Set _) :=
  Iff.rfl
/-- KKT optimality triple `(X, yₐ, y_b)` for a multi-block SDP. -/
@[expose, nolint defsWithUnderscore] def IsKktTriple (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : Prop :=
  M.IsPrimalFeasible X ∧ M.IsDualFeasible yₐ y_b ∧
    (∀ r : Fin q, inner ℝ (X r) (M.dualSlack yₐ y_b r) = 0) ∧
    ∀ j, y_b.ofLp j * ((M.ineqOp X).ofLp j - M.b j) = 0
lemma isKktTriple_def (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.IsKktTriple X yₐ y_b = (M.IsPrimalFeasible X ∧ M.IsDualFeasible yₐ y_b ∧
      (∀ r : Fin q, inner ℝ (X r) (M.dualSlack yₐ y_b r) = 0) ∧
      ∀ j, y_b.ofLp j * ((M.ineqOp X).ofLp j - M.b j) = 0) := rfl
@[simp, grind =] lemma isKktTriple_iff (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.IsKktTriple X yₐ y_b ↔ M.IsPrimalFeasible X ∧ M.IsDualFeasible yₐ y_b ∧
      (∀ r : Fin q, inner ℝ (X r) (M.dualSlack yₐ y_b r) = 0) ∧
      ∀ j, y_b.ofLp j * ((M.ineqOp X).ofLp j - M.b j) = 0 := Iff.rfl

/-- Canonical one-block `MixedSdp (∑ r : Fin q, n r) mₐ m_b` associated to `M : MultiBlockSdp`. -/
@[expose] def toMixedSdp (M : MultiBlockSdp n mₐ m_b) : MixedSdp (∑ r : Fin q, n r) mₐ m_b where
  C := blockDiagSymm M.C; A := fun i ↦ blockDiagSymm (M.A i); B := fun j ↦ blockDiagSymm (M.B j)
  a := M.a; b := M.b
@[simp] lemma toMixedSdp_C (M : MultiBlockSdp n mₐ m_b) : M.toMixedSdp.C = blockDiagSymm M.C := rfl
@[simp] lemma toMixedSdp_A (M : MultiBlockSdp n mₐ m_b) (i : Fin mₐ) :
    M.toMixedSdp.A i = blockDiagSymm (M.A i) := rfl
@[simp] lemma toMixedSdp_B (M : MultiBlockSdp n mₐ m_b) (j : Fin m_b) :
    M.toMixedSdp.B j = blockDiagSymm (M.B j) := rfl
@[simp] lemma toMixedSdp_a (M : MultiBlockSdp n mₐ m_b) : M.toMixedSdp.a = M.a := rfl
@[simp] lemma toMixedSdp_b (M : MultiBlockSdp n mₐ m_b) : M.toMixedSdp.b = M.b := rfl

theorem primalObj_toMixedSdp_eq_blockExtractSymm (M : MultiBlockSdp n mₐ m_b)
    (X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))) :
    M.toMixedSdp.primalObj X = M.primalObj (blockExtractSymm X) := by
  rw [MixedSdp.primalObj_apply, toMixedSdp_C, inner_blockDiagSymm_left, primalObj_apply]
theorem primalObj_toMixedSdp_blockDiagSymm (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    M.toMixedSdp.primalObj (blockDiagSymm X) = M.primalObj X := by
  rw [primalObj_toMixedSdp_eq_blockExtractSymm, blockExtractSymm_blockDiagSymm_fun]
@[simp] theorem eqOp_toMixedSdp_eq_blockExtractSymm (M : MultiBlockSdp n mₐ m_b)
    (X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))) :
    M.toMixedSdp.eqOp X = M.eqOp (blockExtractSymm X) := by
  ext i; rw [MixedSdp.eqOp_apply, toMixedSdp_A, inner_blockDiagSymm_left, eqOp_apply]
theorem eqOp_toMixedSdp_blockDiagSymm (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    M.toMixedSdp.eqOp (blockDiagSymm X) = M.eqOp X := by
  rw [eqOp_toMixedSdp_eq_blockExtractSymm, blockExtractSymm_blockDiagSymm_fun]
@[simp] theorem ineqOp_toMixedSdp_eq_blockExtractSymm (M : MultiBlockSdp n mₐ m_b)
    (X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))) :
    M.toMixedSdp.ineqOp X = M.ineqOp (blockExtractSymm X) := by
  ext j; rw [MixedSdp.ineqOp_apply, toMixedSdp_B, inner_blockDiagSymm_left, ineqOp_apply]
theorem ineqOp_toMixedSdp_blockDiagSymm (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    M.toMixedSdp.ineqOp (blockDiagSymm X) = M.ineqOp X := by
  rw [ineqOp_toMixedSdp_eq_blockExtractSymm, blockExtractSymm_blockDiagSymm_fun]
@[simp] theorem dualObj_toMixedSdp_eq (M : MultiBlockSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.toMixedSdp.dualObj yₐ y_b = M.dualObj yₐ y_b := by
  rw [MixedSdp.dualObj_apply, dualObj_apply, toMixedSdp_a, toMixedSdp_b]
theorem dualSlack_toMixedSdp_eq (M : MultiBlockSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.toMixedSdp.dualSlack yₐ y_b = blockDiagSymm (M.dualSlack yₐ y_b) := by
  rw [MixedSdp.dualSlack_apply, MixedSdp.eqAdjoint_def, MixedSdp.ineqAdjoint_def, toMixedSdp_C]
  simp_rw [toMixedSdp_A, toMixedSdp_B, ← blockDiagSymm_smul, ← blockDiagSymm_sum,
    ← blockDiagSymm_sub]
  congr 1; funext r
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, dualSlack_apply, eqAdjoint_def,
    ineqAdjoint_def]
theorem isPrimalFeasible_toMixedSdp_blockDiagSymm (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    M.toMixedSdp.IsPrimalFeasible (blockDiagSymm X) ↔ M.IsPrimalFeasible X := by
  rw [MixedSdp.isPrimalFeasible_iff, isPrimalFeasible_iff, blockDiagSymm_mem_psdCone_iff,
    eqOp_toMixedSdp_blockDiagSymm, ineqOp_toMixedSdp_blockDiagSymm, toMixedSdp_a, toMixedSdp_b]
theorem isClosed_isPrimalFeasible (M : MultiBlockSdp n mₐ m_b) :
    IsClosed {X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)) | M.IsPrimalFeasible X} :=
  (by ext X; exact (M.isPrimalFeasible_toMixedSdp_blockDiagSymm X).symm :
      {X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)) | M.IsPrimalFeasible X} =
        blockDiagSymm ⁻¹' {X | M.toMixedSdp.IsPrimalFeasible X}) ▸
    M.toMixedSdp.isClosed_isPrimalFeasible.preimage continuous_blockDiagSymm
theorem isPrimalFeasible_blockExtractSymm (M : MultiBlockSdp n mₐ m_b)
    {X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))} (hX : M.toMixedSdp.IsPrimalFeasible X) :
    M.IsPrimalFeasible (blockExtractSymm X) := by
  obtain ⟨hX_psd, hX_eq, hX_ineq⟩ := (M.toMixedSdp.isPrimalFeasible_iff X).mp hX
  exact (M.isPrimalFeasible_iff _).mpr ⟨fun r ↦ blockExtractSymm_mem_psdCone hX_psd r,
    by rwa [← eqOp_toMixedSdp_eq_blockExtractSymm, ← toMixedSdp_a],
    fun j ↦ by simpa only [← ineqOp_toMixedSdp_eq_blockExtractSymm, ← toMixedSdp_b] using hX_ineq j⟩
theorem primalObj_image_toMixedSdp_eq (M : MultiBlockSdp n mₐ m_b) :
    M.toMixedSdp.primalObj '' {X | M.toMixedSdp.IsPrimalFeasible X} =
      M.primalObj '' {Xblk | M.IsPrimalFeasible Xblk} :=
  Set.ext fun _ ↦ ⟨fun ⟨X, hX, hv⟩ ↦ ⟨blockExtractSymm X, M.isPrimalFeasible_blockExtractSymm hX,
      (M.primalObj_toMixedSdp_eq_blockExtractSymm X).symm.trans hv⟩,
    fun ⟨Xb, hXb, hv⟩ ↦ ⟨blockDiagSymm Xb, (M.isPrimalFeasible_toMixedSdp_blockDiagSymm Xb).mpr hXb,
      (M.primalObj_toMixedSdp_blockDiagSymm Xb).trans hv⟩⟩
theorem isMinOn_toMixedSdp_blockDiagSymm_iff (M : MultiBlockSdp n mₐ m_b)
    (Xblk : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    IsMinOn M.toMixedSdp.primalObj {X | M.toMixedSdp.IsPrimalFeasible X} (blockDiagSymm Xblk) ↔
      IsMinOn M.primalObj {Xblk' | M.IsPrimalFeasible Xblk'} Xblk :=
  ⟨fun h Xb' hXb' ↦ by
    have hle : M.toMixedSdp.primalObj (blockDiagSymm Xblk) ≤
        M.toMixedSdp.primalObj (blockDiagSymm Xb') :=
      h ((M.isPrimalFeasible_toMixedSdp_blockDiagSymm Xb').mpr hXb')
    rwa [primalObj_toMixedSdp_blockDiagSymm, primalObj_toMixedSdp_blockDiagSymm] at hle,
   fun h X hX ↦ by
    have hle : M.primalObj Xblk ≤ M.primalObj (blockExtractSymm X) :=
      h (M.isPrimalFeasible_blockExtractSymm hX)
    change M.toMixedSdp.primalObj (blockDiagSymm Xblk) ≤ M.toMixedSdp.primalObj X
    rwa [primalObj_toMixedSdp_blockDiagSymm, primalObj_toMixedSdp_eq_blockExtractSymm]⟩
theorem isMinOn_blockExtractSymm_of_isMinOn_toMixedSdp (M : MultiBlockSdp n mₐ m_b)
    {X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))}
    (hmin : IsMinOn M.toMixedSdp.primalObj {X | M.toMixedSdp.IsPrimalFeasible X} X) :
    IsMinOn M.primalObj {Xblk | M.IsPrimalFeasible Xblk} (blockExtractSymm X) := fun Xb hXb ↦ by
  have hle : M.toMixedSdp.primalObj X ≤ M.toMixedSdp.primalObj (blockDiagSymm Xb) :=
    hmin ((M.isPrimalFeasible_toMixedSdp_blockDiagSymm Xb).mpr hXb)
  change M.primalObj (blockExtractSymm X) ≤ M.primalObj Xb
  rwa [← primalObj_toMixedSdp_eq_blockExtractSymm M X, ← primalObj_toMixedSdp_blockDiagSymm M Xb]
theorem isDualFeasible_toMixedSdp_iff (M : MultiBlockSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.toMixedSdp.IsDualFeasible yₐ y_b ↔ M.IsDualFeasible yₐ y_b := by
  rw [MixedSdp.isDualFeasible_iff, isDualFeasible_iff, dualSlack_toMixedSdp_eq,
    blockDiagSymm_mem_psdCone_iff]
theorem isPrimalSlater_toMixedSdp_iff (M : MultiBlockSdp n mₐ m_b) :
    M.toMixedSdp.IsPrimalSlater ↔ M.IsPrimalSlater := by
  rw [MixedSdp.isPrimalSlater_iff, isPrimalSlater_iff]
  exact ⟨fun ⟨X, hXi, hXe, hXin⟩ ↦ ⟨blockExtractSymm X,
      fun r ↦ blockExtractSymm_mem_interior_psdCone hXi r,
      by rwa [← eqOp_toMixedSdp_eq_blockExtractSymm, ← toMixedSdp_a],
      fun j ↦ by simpa only [← ineqOp_toMixedSdp_eq_blockExtractSymm, ← toMixedSdp_b] using hXin j⟩,
    fun ⟨Xb, hXi, hXe, hXin⟩ ↦ ⟨blockDiagSymm Xb,
      (blockDiagSymm_mem_interior_psdCone_iff Xb).mpr hXi,
      by simpa only [eqOp_toMixedSdp_blockDiagSymm, toMixedSdp_a] using hXe,
      by simpa only [ineqOp_toMixedSdp_blockDiagSymm, toMixedSdp_b] using hXin⟩⟩
theorem isDualSlater_toMixedSdp_iff (M : MultiBlockSdp n mₐ m_b) :
    M.toMixedSdp.IsDualSlater ↔ M.IsDualSlater := by
  rw [MixedSdp.isDualSlater_iff, isDualSlater_iff]
  refine exists₂_congr fun yₐ y_b ↦ and_congr_right fun _ ↦ ?_
  rw [dualSlack_toMixedSdp_eq, blockDiagSymm_mem_interior_psdCone_iff]
theorem isKktTriple_toMixedSdp_blockDiagSymm (M : MultiBlockSdp n mₐ m_b)
    (Xblk : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.toMixedSdp.IsKktTriple (blockDiagSymm Xblk) yₐ y_b ↔ M.IsKktTriple Xblk yₐ y_b := by
  rw [MixedSdp.isKktTriple_iff, isKktTriple_iff, isPrimalFeasible_toMixedSdp_blockDiagSymm,
    isDualFeasible_toMixedSdp_iff, dualSlack_toMixedSdp_eq, inner_blockDiagSymm,
    ineqOp_toMixedSdp_blockDiagSymm, toMixedSdp_b]
  refine and_congr_right fun hP ↦ and_congr_right fun hD ↦ and_congr_left fun _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ ProperCone.inner_nonneg_of_mem_psdCone
    (((M.isPrimalFeasible_iff Xblk).mp hP).1 r) (((M.isDualFeasible_iff yₐ y_b).mp hD).2 r))]
  exact ⟨fun h r ↦ h r (Finset.mem_univ r), fun h r _ ↦ h r⟩
theorem isKktTriple_blockExtractSymm (M : MultiBlockSdp n mₐ m_b)
    {X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r))}
    {yₐ : EuclideanSpace ℝ (Fin mₐ)} {y_b : EuclideanSpace ℝ (Fin m_b)}
    (hkkt : M.toMixedSdp.IsKktTriple X yₐ y_b) : M.IsKktTriple (blockExtractSymm X) yₐ y_b := by
  obtain ⟨hP, hD, htr, hsc⟩ := (M.toMixedSdp.isKktTriple_iff X yₐ y_b).mp hkkt
  have hPb := M.isPrimalFeasible_blockExtractSymm hP
  have hDb := (M.isDualFeasible_toMixedSdp_iff yₐ y_b).mp hD
  rw [dualSlack_toMixedSdp_eq, inner_blockDiagSymm_right] at htr
  exact (M.isKktTriple_iff _ yₐ y_b).mpr ⟨hPb, hDb, fun r ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ ProperCone.inner_nonneg_of_mem_psdCone
      (((M.isPrimalFeasible_iff _).mp hPb).1 s) (((M.isDualFeasible_iff yₐ y_b).mp hDb).2 s)).mp
      htr r (Finset.mem_univ r),
    fun j ↦ by simpa only [← ineqOp_toMixedSdp_eq_blockExtractSymm, ← toMixedSdp_b] using hsc j⟩

end OperatorsAndEmbedding

section DualityAndStopping

variable {q : ℕ} {n : Fin q → ℕ} {mₐ m_b : ℕ}

theorem dualityGap_eq (M : MultiBlockSdp n mₐ m_b)
    {X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))}
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b))
    (hX : M.IsPrimalFeasible X) : M.primalObj X - M.dualObj yₐ y_b =
    (∑ r : Fin q, inner ℝ (X r) (M.dualSlack yₐ y_b r)) +
      ∑ j : Fin m_b, y_b.ofLp j * ((M.ineqOp X).ofLp j - M.b j) := by
  simpa only [primalObj_toMixedSdp_blockDiagSymm, dualObj_toMixedSdp_eq, dualSlack_toMixedSdp_eq,
    inner_blockDiagSymm, ineqOp_toMixedSdp_blockDiagSymm, toMixedSdp_b] using
    M.toMixedSdp.dualityGap_eq yₐ y_b ((M.isPrimalFeasible_toMixedSdp_blockDiagSymm X).mpr hX)
theorem weak_duality (M : MultiBlockSdp n mₐ m_b)
    {X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))} {yₐ : EuclideanSpace ℝ (Fin mₐ)}
    {y_b : EuclideanSpace ℝ (Fin m_b)} (hX : M.IsPrimalFeasible X) (hY : M.IsDualFeasible yₐ y_b) :
    M.dualObj yₐ y_b ≤ M.primalObj X := by
  simpa only [dualObj_toMixedSdp_eq, primalObj_toMixedSdp_blockDiagSymm] using
    M.toMixedSdp.weak_duality ((M.isPrimalFeasible_toMixedSdp_blockDiagSymm X).mpr hX)
      ((M.isDualFeasible_toMixedSdp_iff yₐ y_b).mpr hY)
theorem zero_gap_iff_kkt (M : MultiBlockSdp n mₐ m_b)
    {X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))} {yₐ : EuclideanSpace ℝ (Fin mₐ)}
    {y_b : EuclideanSpace ℝ (Fin m_b)} (hX : M.IsPrimalFeasible X) (hY : M.IsDualFeasible yₐ y_b) :
    M.primalObj X = M.dualObj yₐ y_b ↔ M.IsKktTriple X yₐ y_b := by
  simpa only [primalObj_toMixedSdp_blockDiagSymm, dualObj_toMixedSdp_eq,
    isKktTriple_toMixedSdp_blockDiagSymm] using M.toMixedSdp.zero_gap_iff_kkt
    ((M.isPrimalFeasible_toMixedSdp_blockDiagSymm X).mpr hX)
    ((M.isDualFeasible_toMixedSdp_iff yₐ y_b).mpr hY)
theorem optimal_of_zero_gap (M : MultiBlockSdp n mₐ m_b)
    {X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))} {yₐ : EuclideanSpace ℝ (Fin mₐ)}
    {y_b : EuclideanSpace ℝ (Fin m_b)} (hX : M.IsPrimalFeasible X) (hY : M.IsDualFeasible yₐ y_b)
    (hgap : M.primalObj X = M.dualObj yₐ y_b) :
    M.IsKktTriple X yₐ y_b ∧ (∀ X', M.IsPrimalFeasible X' → M.primalObj X ≤ M.primalObj X') ∧
      (∀ yₐ' y_b', M.IsDualFeasible yₐ' y_b' → M.dualObj yₐ' y_b' ≤ M.dualObj yₐ y_b) :=
  ⟨(M.zero_gap_iff_kkt hX hY).mp hgap, fun _ hX' ↦ hgap ▸ M.weak_duality hX' hY,
    fun _ _ hY' ↦ hgap.symm ▸ M.weak_duality hX hY'⟩

/-- **Multi-block Slater strong duality and KKT attainment**. -/
theorem slater_strong_duality_kkt (M : MultiBlockSdp n mₐ m_b)
    (hP : M.IsPrimalSlater) (hD : M.IsDualSlater) :
    ∃ (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
      (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)),
      M.IsKktTriple X yₐ y_b ∧ M.primalObj X = M.dualObj yₐ y_b ∧
      (∀ X', M.IsPrimalFeasible X' → M.primalObj X ≤ M.primalObj X') ∧
      (∀ yₐ' y_b', M.IsDualFeasible yₐ' y_b' → M.dualObj yₐ' y_b' ≤ M.dualObj yₐ y_b) := by
  obtain ⟨Xtot, yₐ, y_b, hkkt, hgap, _, _⟩ := M.toMixedSdp.slater_strong_duality_kkt
    (M.isPrimalSlater_toMixedSdp_iff.mpr hP) (M.isDualSlater_toMixedSdp_iff.mpr hD)
  obtain ⟨hXb, hYb, _, _⟩ := (M.isKktTriple_iff _ yₐ y_b).mp (M.isKktTriple_blockExtractSymm hkkt)
  have hgb : M.primalObj (blockExtractSymm Xtot) = M.dualObj yₐ y_b := by
    simpa only [primalObj_toMixedSdp_eq_blockExtractSymm, dualObj_toMixedSdp_eq] using hgap
  obtain ⟨hk_o, hminP, hmaxD⟩ := M.optimal_of_zero_gap hXb hYb hgb
  exact ⟨blockExtractSymm Xtot, yₐ, y_b, hk_o, hgb, hminP, hmaxD⟩

/-- Blockwise projected dual slack $Z_r = [C_r - \mathcal{A}^\top(y^a)_r -
\mathcal{B}^\top(y^b)_r]_+$. -/
@[expose, nolint defsWithUnderscore] noncomputable def dualSlackProj (M : MultiBlockSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (r : Fin q) :
    Matrix.SymmFrobenius (Fin (n r)) := (ProperCone.psdCone (Fin (n r))).proj (M.dualSlack yₐ y_b r)
lemma dualSlackProj_def (M : MultiBlockSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (r : Fin q) :
    M.dualSlackProj yₐ y_b r = (ProperCone.psdCone (Fin (n r))).proj (M.dualSlack yₐ y_b r) := rfl
theorem blockDiagSymm_dualSlackProj (M : MultiBlockSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    blockDiagSymm (M.dualSlackProj yₐ y_b) = M.toMixedSdp.dualSlackProj yₐ y_b := by
  rw [MixedSdp.dualSlackProj_def, M.dualSlack_toMixedSdp_eq, psdCone_proj_blockDiagSymm]; rfl

/-- Multi-block relative primal infeasibility error `pinf`. -/
@[expose, nolint defsWithUnderscore] noncomputable def pinf (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : ℝ :=
  max (vecMaxNorm fun i ↦ M.a i - (M.eqOp X).ofLp i)
    (vecMaxNorm fun j ↦ max (M.b j - (M.ineqOp X).ofLp j) 0) /
    (1 + max (vecMaxNorm M.a) (vecMaxNorm M.b))
/-- Multi-block relative duality gap error `gap`. -/
@[expose, nolint defsWithUnderscore] noncomputable def gap (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  |M.primalObj X - M.dualObj yₐ y_b| / (1 + |M.primalObj X| + |M.dualObj yₐ y_b|)
/-- Multi-block relative dual infeasibility error `dinf`. -/
@[expose] noncomputable def dinf (M : MultiBlockSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (Z : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) : ℝ :=
  blockMatMaxNorm (fun r ↦ M.dualSlack yₐ y_b r - Z r) / (1 + blockMatMaxNorm M.C)
/-- Multi-block relative complementarity error `compl`. -/
@[expose, nolint defsWithUnderscore] noncomputable def compl (M : MultiBlockSdp n mₐ m_b)
    (X Z : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  (∑ r : Fin q, inner ℝ (X r) (Z r)) / (1 + |M.primalObj X| + |M.dualObj yₐ y_b|)
/-- Multi-block approximate complementarity error `compl*` prior to PSD projection. -/
@[expose, nolint defsWithUnderscore] noncomputable def complApprox (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  |∑ r : Fin q, inner ℝ (X r) (M.dualSlack yₐ y_b r)| / (1 + |M.primalObj X| + |M.dualObj yₐ y_b|)
@[simp] theorem pinf_toMixedSdp_eq (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    M.toMixedSdp.pinf (blockDiagSymm X) = M.pinf X := by simp [MixedSdp.pinf_def, pinf]
@[simp] theorem gap_toMixedSdp_eq (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.toMixedSdp.gap (blockDiagSymm X) yₐ y_b = M.gap X yₐ y_b := by simp [MixedSdp.gap_def, gap]
@[simp] theorem dinf_toMixedSdp_eq (M : MultiBlockSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (Z : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))) :
    M.toMixedSdp.dinf yₐ y_b (blockDiagSymm Z) = M.dinf yₐ y_b Z := by
  rw [MixedSdp.dinf_def, M.dualSlack_toMixedSdp_eq, ← blockDiagSymm_sub, toMixedSdp_C,
    matMaxNorm_toMatrix_blockDiagSymm, matMaxNorm_toMatrix_blockDiagSymm]; rfl
@[simp] theorem compl_toMixedSdp_eq (M : MultiBlockSdp n mₐ m_b)
    (X Z : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.toMixedSdp.compl (blockDiagSymm X) (blockDiagSymm Z) yₐ y_b = M.compl X Z yₐ y_b := by
  simp [MixedSdp.compl_def, compl, inner_blockDiagSymm]
@[simp] theorem complApprox_toMixedSdp_eq (M : MultiBlockSdp n mₐ m_b)
    (X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.toMixedSdp.complApprox (blockDiagSymm X) yₐ y_b = M.complApprox X yₐ y_b := by
  rw [MixedSdp.complApprox_def, complApprox, dualSlack_toMixedSdp_eq, inner_blockDiagSymm,
    primalObj_toMixedSdp_blockDiagSymm, dualObj_toMixedSdp_eq]

/-- Maximum multi-block relative KKT error
$\max\{\texttt{pinf}, \texttt{gap}, \texttt{dinf}, \texttt{compl}\}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def maxError (M : MultiBlockSdp n mₐ m_b)
    (X Z : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  max (max (M.pinf X) (M.gap X yₐ y_b)) (max (M.dinf yₐ y_b Z) (M.compl X Z yₐ y_b))
lemma maxError_def (M : MultiBlockSdp n mₐ m_b)
    (X Z : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) : M.maxError X Z yₐ y_b =
    max (max (M.pinf X) (M.gap X yₐ y_b)) (max (M.dinf yₐ y_b Z) (M.compl X Z yₐ y_b)) := rfl
@[simp] theorem maxError_toMixedSdp_eq (M : MultiBlockSdp n mₐ m_b)
    (X Z : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    M.toMixedSdp.maxError (blockDiagSymm X) (blockDiagSymm Z) yₐ y_b = M.maxError X Z yₐ y_b := by
  rw [MixedSdp.maxError_def, maxError_def, pinf_toMixedSdp_eq, gap_toMixedSdp_eq,
    dinf_toMixedSdp_eq, compl_toMixedSdp_eq]

/-- Exact zero-error KKT equivalence for multi-block SDPs. -/
theorem zero_error_iff_kkt (M : MultiBlockSdp n mₐ m_b)
    {X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r))}
    (hX : ∀ r : Fin q, X r ∈ ProperCone.psdCone (Fin (n r))) {yₐ : EuclideanSpace ℝ (Fin mₐ)}
    {y_b : EuclideanSpace ℝ (Fin m_b)} (hy_b : ∀ j, 0 ≤ y_b.ofLp j) :
    M.maxError X (M.dualSlackProj yₐ y_b) yₐ y_b = 0 ↔ M.IsKktTriple X yₐ y_b := by
  rw [← maxError_toMixedSdp_eq, M.blockDiagSymm_dualSlackProj,
    M.toMixedSdp.zero_error_iff_kkt ((blockDiagSymm_mem_psdCone_iff X).mpr hX) hy_b,
    M.isKktTriple_toMixedSdp_blockDiagSymm]

end DualityAndStopping

section BurerMonteiroMultiBlock

variable {q : ℕ} {n : Fin q → ℕ} {mₐ m_b : ℕ}

/-- Primal feasibility of blockwise Burer–Monteiro factors $V_r \in \mathbb{R}^{k_r \times n_r}$. -/
@[expose] def IsBmPrimalFeasible {k : Fin q → ℕ} (M : MultiBlockSdp n mₐ m_b)
    (V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ) : Prop :=
  M.eqOp (fun r ↦ bmFactor (V r)) = WithLp.toLp 2 M.a ∧
    ∀ j, M.b j ≤ (M.ineqOp (fun r ↦ bmFactor (V r))).ofLp j
lemma isBmPrimalFeasible_def {k : Fin q → ℕ} (M : MultiBlockSdp n mₐ m_b)
    (V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ) : M.IsBmPrimalFeasible V =
      (M.eqOp (fun r ↦ bmFactor (V r)) = WithLp.toLp 2 M.a ∧
        ∀ j, M.b j ≤ (M.ineqOp (fun r ↦ bmFactor (V r))).ofLp j) := rfl
@[simp, grind =] lemma isBmPrimalFeasible_iff {k : Fin q → ℕ} (M : MultiBlockSdp n mₐ m_b)
    (V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ) : M.IsBmPrimalFeasible V ↔
      M.eqOp (fun r ↦ bmFactor (V r)) = WithLp.toLp 2 M.a ∧
        ∀ j, M.b j ≤ (M.ineqOp (fun r ↦ bmFactor (V r))).ofLp j := Iff.rfl
theorem bmFactor_mem_primalFeasible_iff {k : Fin q → ℕ} (M : MultiBlockSdp n mₐ m_b)
    (V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ) :
    M.IsPrimalFeasible (fun r ↦ bmFactor (V r)) ↔ M.IsBmPrimalFeasible V :=
  (isPrimalFeasible_iff _ _).trans (and_iff_right fun r ↦ bmFactor_mem_psdCone (V r))
/-- Multi-block Burer–Monteiro objective $\sum_r \langle C_r, V_r^\top V_r \rangle$. -/
@[expose] noncomputable def bmObj {k : Fin q → ℕ} (M : MultiBlockSdp n mₐ m_b)
    (V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ) : ℝ :=
  M.primalObj fun r ↦ bmFactor (V r)
lemma bmObj_def {k : Fin q → ℕ} (M : MultiBlockSdp n mₐ m_b)
    (V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ) :
    M.bmObj V = M.primalObj fun r ↦ bmFactor (V r) := rfl
@[simp, grind =] lemma bmObj_apply {k : Fin q → ℕ} (M : MultiBlockSdp n mₐ m_b)
    (V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ) :
    M.bmObj V = M.primalObj fun r ↦ bmFactor (V r) := rfl

private lemma norm_le_trace_of_mem_psdCone {N : ℕ} (X : Matrix.SymmFrobenius (Fin N))
    (hX : X ∈ ProperCone.psdCone (Fin N)) : ‖X‖ ≤ X.toMatrix.trace := by
  obtain ⟨V, rfl⟩ := exists_bmFactor_of_mem_psdCone hX
    (by simpa only [Fintype.card_fin] using X.toMatrix.rank_le_card_width)
  have hnorm : ‖bmFactor V‖ = ‖(Vᵀ * V : Matrix (Fin N) (Fin N) ℝ)‖ := by
    rw [← dist_zero_right, ← dist_zero_right]; rfl
  rw [hnorm, trace_toMatrix_bmFactor_eq_norm_sq]
  exact (Matrix.frobenius_norm_mul Vᵀ V).trans_eq (by rw [Matrix.frobenius_norm_transpose, sq])
private lemma continuous_trSum {q : ℕ} {n : Fin q → ℕ} : Continuous
    (fun Xblk : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)) ↦ ∑ r, (Xblk r).toMatrix.trace) := by
  suffices h : ∀ s : Finset (Fin q), Continuous (fun Xblk : ∀ r : Fin q,
      Matrix.SymmFrobenius (Fin (n r)) ↦ ∑ r ∈ s, (Xblk r).toMatrix.trace) from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous fun _ ↦ (0 : ℝ))
  | @insert r s hrs ih =>
      simp_rw [Finset.sum_insert hrs]
      exact Continuous.add ((Continuous.matrix_trace Matrix.SymmFrobenius.continuous_toMatrix).comp
        (continuous_apply r)) ih

/-- Compactness of the multi-block primal feasible set implies compactness of the embedded
one-block primal feasible set of `M.toMixedSdp`. -/
theorem isCompact_toMixedSdp_of_isCompact (M : MultiBlockSdp n mₐ m_b)
    (hcomp : IsCompact
      {X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)) | M.IsPrimalFeasible X}) : IsCompact
      {X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r)) | M.toMixedSdp.IsPrimalFeasible X} := by
  rcases ({X : Matrix.SymmFrobenius (Fin (∑ r : Fin q, n r)) |
      M.toMixedSdp.IsPrimalFeasible X}).eq_empty_or_nonempty with hemp | _
  · rw [hemp]; exact isCompact_empty
  · obtain ⟨R, hR⟩ := (hcomp.image continuous_trSum).bddAbove
    refine Metric.isCompact_of_isClosed_isBounded M.toMixedSdp.isClosed_isPrimalFeasible
      (isBounded_iff_forall_norm_le.mpr ⟨R, fun X hX ↦ ?_⟩)
    have htr_eq : X.toMatrix.trace = ∑ r : Fin q, (blockExtractSymm X r).toMatrix.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, toMatrix_blockExtractSymm_apply]
      rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
    exact (norm_le_trace_of_mem_psdCone X ((M.toMixedSdp.isPrimalFeasible_iff X).mp hX).1).trans
      (htr_eq.symm ▸ hR ⟨blockExtractSymm X, M.isPrimalFeasible_blockExtractSymm hX, rfl⟩)
private lemma continuous_bmFactor_block {k n : ℕ} :
    Continuous (bmFactor : Matrix (Fin k) (Fin n) ℝ → Matrix.SymmFrobenius (Fin n)) := by
  have hiso : Isometry (Matrix.SymmFrobenius.toMatrix (n := Fin n)) :=
    isometry_iff_dist_eq.mpr fun _ _ ↦ rfl
  rw [hiso.isEmbedding.continuous_iff]
  exact continuous_id.matrix_transpose.matrix_mul continuous_id

/-- **Multi-block Burer–Monteiro global equivalence at `multiBlockRank`**. -/
theorem bm_multiBlock_equiv_barvinokPatakiRank (M : MultiBlockSdp n mₐ m_b)
    (hcomp : IsCompact
      {X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)) | M.IsPrimalFeasible X})
    (hne :
      {X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)) | M.IsPrimalFeasible X}.Nonempty) :
    let k := multiBlockRank n mₐ m_b
    IsCompact {V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ | M.IsBmPrimalFeasible V} ∧
      ∃ Vstar : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ, M.IsBmPrimalFeasible Vstar ∧
        IsMinOn M.primalObj {X : ∀ r : Fin q, Matrix.SymmFrobenius (Fin (n r)) |
          M.IsPrimalFeasible X} (fun r ↦ bmFactor (Vstar r)) ∧
        IsMinOn M.bmObj {V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ |
          M.IsBmPrimalFeasible V} Vstar ∧
        M.bmObj Vstar = M.primalObj fun r ↦ bmFactor (Vstar r) := by
  dsimp only; set k := multiBlockRank n mₐ m_b; obtain ⟨X₀, hX₀⟩ := hne
  obtain ⟨_, Vtot, hVtot_feas, hVtot_min, _, _⟩ := M.toMixedSdp.bm_mixedSdp_equiv_barvinokPatakiRank
    (M.isCompact_toMixedSdp_of_isCompact hcomp)
    ⟨blockDiagSymm X₀, (M.isPrimalFeasible_toMixedSdp_blockDiagSymm X₀).mpr hX₀⟩
  let Xtot := bmFactor Vtot; let Xblk := blockExtractSymm Xtot
  have hXblk_feas := M.isPrimalFeasible_blockExtractSymm
    ((M.toMixedSdp.bmFactor_mem_primalFeasible_iff Vtot).mpr hVtot_feas)
  have hXblk_min := M.isMinOn_blockExtractSymm_of_isMinOn_toMixedSdp hVtot_min
  have hrk : ∀ r : Fin q, (Xblk r).toMatrix.rank ≤ k r := fun r ↦ le_min
    (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width (Xblk r).toMatrix)
    ((Matrix.rank_submatrix_le _ (fun i : Fin (n r) ↦ finSigmaFinEquiv ⟨r, i⟩) _).trans
      ((rank_bmFactor_le Vtot).trans (by rw [barvinokPatakiRank_def]; exact min_le_right _ _)))
  choose Vstar hVstar_eq using fun r ↦
    exists_bmFactor_of_mem_psdCone (((M.isPrimalFeasible_iff Xblk).mp hXblk_feas).1 r) (hrk r)
  have hXeq : (fun r ↦ bmFactor (Vstar r)) = Xblk := funext hVstar_eq
  have hcomp_bm : IsCompact {V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ |
      M.IsBmPrimalFeasible V} := by
    have hclosed : IsClosed {V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ |
        M.IsBmPrimalFeasible V} :=
      (by ext V; exact (M.bmFactor_mem_primalFeasible_iff V).symm :
          {V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ | M.IsBmPrimalFeasible V} =
            (fun V r ↦ bmFactor (V r)) ⁻¹' {X | M.IsPrimalFeasible X}) ▸
        M.isClosed_isPrimalFeasible.preimage
          (continuous_pi fun r ↦ continuous_bmFactor_block.comp (continuous_apply r))
    rcases ({V : ∀ r : Fin q, Matrix (Fin (k r)) (Fin (n r)) ℝ |
        M.IsBmPrimalFeasible V}).eq_empty_or_nonempty with hemp | _
    · rw [hemp]; exact isCompact_empty
    · obtain ⟨R, hR⟩ := (hcomp.image continuous_trSum).bddAbove
      refine Metric.isCompact_of_isClosed_isBounded hclosed
        (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt R, fun V hV ↦
          (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)).mpr fun r ↦ Real.le_sqrt_of_sq_le ?_⟩)
      rw [← trace_toMatrix_bmFactor_eq_norm_sq (V r)]
      exact (Finset.single_le_sum (fun s _ ↦
        (ProperCone.mem_psdCone_iff.mp (bmFactor_mem_psdCone (V s))).trace_nonneg)
        (Finset.mem_univ r)).trans (hR ⟨_, (M.bmFactor_mem_primalFeasible_iff V).mpr hV, rfl⟩)
  refine ⟨hcomp_bm, Vstar, (M.bmFactor_mem_primalFeasible_iff Vstar).mp (hXeq.symm ▸ hXblk_feas),
    hXeq.symm ▸ hXblk_min, fun V hV ↦ ?_, rfl⟩
  change M.bmObj Vstar ≤ M.bmObj V; rw [bmObj_apply, bmObj_apply, hXeq]
  exact hXblk_min ((M.bmFactor_mem_primalFeasible_iff V).mpr hV)

end BurerMonteiroMultiBlock

end MultiBlockSdp

/-! ### 5. Concrete non-degenerate `q = 2` (`Fin 2` and `Fin 1`) witness -/

section MultiBlockWitness

/-- Concrete non-degenerate two-block witness (`q = 2`, block sizes `n = ![2, 1]`, `mₐ = 1`,
`m_b = 1`) minimizing $2 (X_0)_{00} + 5 (X_0)_{11} + 3 (X_1)_{00}$ subject to
$\mathrm{tr}(X_0) + (X_1)_{00} = 6$ and $2(X_0)_{01} + (X_1)_{00} \ge 5$, verifying
`MultiBlockSdp.toMixedSdp` equivalence, Slater strict feasibility, BM optimal attainment at
`multiBlockRank`, `zero_error_iff_kkt`, and positive dual error on an infeasible dual point. -/
theorem multiBlockSdp_witness_fin2_fin1 :
    let n : Fin 2 → ℕ := ![2, 1]
    let C0 := Matrix.SymmFrobenius.ofIsSymm
      (Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => (2 : ℝ) | 1, 1 => 5 | _, _ => 0)
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let C1 := Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℝ)) (by ext; rfl)
    let A0 := Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one
    let A1 := Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.isSymm_one
    let B0 := Matrix.SymmFrobenius.ofIsSymm
      (Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 1 => (1 : ℝ) | 1, 0 => 1 | _, _ => 0)
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let B1 := Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.isSymm_one
    let C : ∀ r : Fin 2, Matrix.SymmFrobenius (Fin (n r)) :=
      fun r ↦ match r with | 0 => C0 | 1 => C1
    let A : Fin 1 → ∀ r : Fin 2, Matrix.SymmFrobenius (Fin (n r)) :=
      fun _ r ↦ match r with | 0 => A0 | 1 => A1
    let B : Fin 1 → ∀ r : Fin 2, Matrix.SymmFrobenius (Fin (n r)) :=
      fun _ r ↦ match r with | 0 => B0 | 1 => B1
    let M : MultiBlockSdp n 1 1 := { C := C, A := A, B := B, a := fun _ ↦ 6, b := fun _ ↦ 5 }
    let Vstar : ∀ r : Fin 2, Matrix (Fin (multiBlockRank n 1 1 r)) (Fin (n r)) ℝ := fun r ↦
      Matrix.of fun q i ↦
        if r = 0 then (if q.1 = 0 ∧ i.1 = 0 then 2 else if q.1 = 0 ∧ i.1 = 1 then 1 else 0)
        else 1
    let Xstar : ∀ r : Fin 2, Matrix.SymmFrobenius (Fin (n r)) := fun r ↦ bmFactor (Vstar r)
    let yₐstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let y_bstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 2
    let yₐbad : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 3
    M.IsPrimalSlater ∧ M.IsDualSlater ∧ M.toMixedSdp.IsPrimalSlater ∧
      M.toMixedSdp.IsDualSlater ∧ multiBlockRank n 1 1 0 = 2 ∧ multiBlockRank n 1 1 1 = 1 ∧
      multiBlockMuStart n = Real.sqrt 2 ∧ M.IsBmPrimalFeasible Vstar ∧
      M.IsKktTriple Xstar yₐstar y_bstar ∧
      M.toMixedSdp.IsKktTriple (blockDiagSymm Xstar) yₐstar y_bstar ∧
      M.primalObj Xstar = 16 ∧ M.dualObj yₐstar y_bstar = 16 ∧
      IsMinOn M.primalObj {X | M.IsPrimalFeasible X} Xstar ∧
      IsMinOn M.bmObj {V | M.IsBmPrimalFeasible V} Vstar ∧
      M.maxError Xstar (M.dualSlackProj yₐstar y_bstar) yₐstar y_bstar = 0 ∧
      M.toMixedSdp.maxError (blockDiagSymm Xstar)
        (M.toMixedSdp.dualSlackProj yₐstar y_bstar) yₐstar y_bstar = 0 ∧
      M.toMixedSdp.complApprox (blockDiagSymm Xstar) yₐstar y_bstar = 0 ∧
      M.toMixedSdp.meetsStoppingTol (blockDiagSymm Xstar)
        (M.toMixedSdp.dualSlackProj yₐstar y_bstar) yₐstar y_bstar MixedSdp.defaultStoppingTol ∧
      ¬ M.IsPrimalFeasible 0 ∧ ¬ M.IsDualFeasible yₐbad 0 ∧
      0 < M.toMixedSdp.dinf yₐbad 0 (M.toMixedSdp.dualSlackProj yₐbad 0) ∧
      0 < M.toMixedSdp.maxError (blockDiagSymm Xstar)
        (M.toMixedSdp.dualSlackProj yₐbad 0) yₐbad 0 := by
  intro n C0 C1 A0 A1 B0 B1 C A B M Vstar Xstar yₐstar y_bstar yₐbad
  have hC0m : C0.toMatrix = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => (2 : ℝ) | 1, 1 => 5 | _, _ => 0 := rfl
  have hC1m : C1.toMatrix = Matrix.of fun _ _ : Fin 1 ↦ (3 : ℝ) := rfl
  have hA0m : A0.toMatrix = 1 := rfl; have hA1m : A1.toMatrix = 1 := rfl
  have hB0m : B0.toMatrix = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 1 => (1 : ℝ) | 1, 0 => 1 | _, _ => 0 := rfl
  have hB1m : B1.toMatrix = 1 := rfl
  have hsq2_pos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x 0 ^ 2 + x 1 ^ 2 := fun x hx ↦ by
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0; exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    rcases hne with h0 | h1 <;>
      [nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)];
       nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]]
  have hsq1_pos : ∀ x : Fin 1 → ℝ, x ≠ 0 → 0 < x 0 ^ 2 := fun x hx ↦
    sq_pos_of_ne_zero fun h0 ↦ hx (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h0)
  have hP_slater : M.IsPrimalSlater := by
    let Xs0 := Matrix.SymmFrobenius.ofIsSymm
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (5 / 2 : ℝ) else (9 / 4 : ℝ))
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    let Xs1 := Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.isSymm_one
    have hXs0m : Xs0.toMatrix =
        Matrix.of fun i j : Fin 2 ↦ if i = j then (5 / 2 : ℝ) else (9 / 4 : ℝ) := rfl
    have hXs1m : Xs1.toMatrix = 1 := rfl
    have hXs0_pd : Xs0.toMatrix.PosDef :=
      Matrix.PosDef.of_dotProduct_mulVec_pos Xs0.isHermitian_toMatrix fun x hx ↦ by
        rw [show star x ⬝ᵥ Xs0.toMatrix *ᵥ x = (9 / 4 : ℝ) * (x 0 + x 1) ^ 2 +
            (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) by
          simp [hXs0m, dotProduct, mulVec, Fin.sum_univ_two]; ring]
        nlinarith [hsq2_pos x hx, sq_nonneg (x 0 + x 1)]
    refine ⟨fun r ↦ match r with | 0 => Xs0 | 1 => Xs1, Fin.forall_fin_two.mpr
      ⟨ProperCone.mem_interior_psdCone_iff.mpr hXs0_pd,
       ProperCone.mem_interior_psdCone_iff.mpr Matrix.PosDef.one⟩, ?_, fun j ↦ ?_⟩
    · ext i; fin_cases i; rw [MultiBlockSdp.eqOp_apply, Fin.sum_univ_two]
      change inner ℝ A0 Xs0 + inner ℝ A1 Xs1 = 6
      simp [Matrix.SymmFrobenius.inner_eq_sum, hA0m, hA1m, hXs0m, hXs1m, Fin.sum_univ_two]; norm_num
    · fin_cases j; rw [MultiBlockSdp.ineqOp_apply, Fin.sum_univ_two]
      change 5 < inner ℝ B0 Xs0 + inner ℝ B1 Xs1
      simp [Matrix.SymmFrobenius.inner_eq_sum, hB0m, hB1m, hXs0m, hXs1m, Fin.sum_univ_two]; norm_num
  have hD_slater : M.IsDualSlater := by
    have hZd0 : (C0 - (0 : ℝ) • A0 - (1 : ℝ) • B0).toMatrix.PosDef :=
      Matrix.PosDef.of_dotProduct_mulVec_pos
        (C0 - (0 : ℝ) • A0 - (1 : ℝ) • B0).isHermitian_toMatrix fun x hx ↦ by
        rw [show star x ⬝ᵥ (C0 - (0 : ℝ) • A0 - (1 : ℝ) • B0).toMatrix *ᵥ x =
          (x 0 - x 1) ^ 2 + x 0 ^ 2 + 4 * x 1 ^ 2 by
            simp [hC0m, hB0m, dotProduct, mulVec, Fin.sum_univ_two]; ring]
        nlinarith [hsq2_pos x hx, sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
    have hZd1 : (C1 - (0 : ℝ) • A1 - (1 : ℝ) • B1).toMatrix.PosDef :=
      Matrix.PosDef.of_dotProduct_mulVec_pos
        (C1 - (0 : ℝ) • A1 - (1 : ℝ) • B1).isHermitian_toMatrix fun x hx ↦ by
        rw [show star x ⬝ᵥ (C1 - (0 : ℝ) • A1 - (1 : ℝ) • B1).toMatrix *ᵥ x = 2 * x 0 ^ 2 by
          simp [hC1m, hB1m, dotProduct, mulVec]; ring]
        nlinarith [hsq1_pos x hx]
    refine ⟨0, WithLp.toLp 2 fun _ ↦ 1, fun j ↦ by fin_cases j; simp, Fin.forall_fin_two.mpr
      ⟨by rw [ProperCone.mem_interior_psdCone_iff, M.dualSlack_apply, M.eqAdjoint_def,
          M.ineqAdjoint_def, Fin.sum_univ_one, Fin.sum_univ_one]; exact hZd0,
       by rw [ProperCone.mem_interior_psdCone_iff, M.dualSlack_apply, M.eqAdjoint_def,
          M.ineqAdjoint_def, Fin.sum_univ_one, Fin.sum_univ_one]; exact hZd1⟩⟩
  have hsq3 : Nat.sqrt (2 * (1 + 1) - 1) = 1 := le_antisymm
    (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  have hrank0 : multiBlockRank n 1 1 0 = 2 := by
    rw [multiBlockRank_def, barvinokPatakiRank_def]; norm_num [n, hsq3]
  have hrank1 : multiBlockRank n 1 1 1 = 1 := by
    rw [multiBlockRank_def, barvinokPatakiRank_def]; norm_num [n, hsq3]
  have hmu : multiBlockMuStart n = Real.sqrt 2 := by
    have hsup : (Finset.univ.sup fun r : Fin 2 ↦ n r) = 2 := le_antisymm
      (Finset.sup_le fun r _ ↦ by fin_cases r <;> simp [n])
      (Finset.le_sup (f := fun r : Fin 2 ↦ n r) (Finset.mem_univ 0))
    rw [multiBlockMuStart_def, hsup]; norm_num
  have hV0_ent : ∀ i j : Fin (n 0), (bmFactor (Vstar 0)).toMatrix i j =
      if i.1 = 0 ∧ j.1 = 0 then 4 else if i.1 = 1 ∧ j.1 = 1 then 1 else 2 := fun i j ↦ by
    rw [toMatrix_bmFactor_apply, ← (finCongr hrank0.symm).sum_comp, Fin.sum_univ_two]
    simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, Vstar, Matrix.of_apply,
      ↓reduceIte]
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; have : i < 2 := hi; have : j < 2 := hj
    interval_cases i <;> interval_cases j <;> norm_num
  have hV1_ent : ∀ i j : Fin (n 1), (bmFactor (Vstar 1)).toMatrix i j = 1 := fun i j ↦ by
    rw [toMatrix_bmFactor_apply, ← (finCongr hrank1.symm).sum_comp, Fin.sum_univ_one]
    simp only [Vstar, Matrix.of_apply]; norm_num
  let e0 : Fin 2 ≃ Fin (n 0) := finCongr rfl; let e1 : Fin 1 ≃ Fin (n 1) := finCongr rfl
  have hinner0 : ∀ (K : Matrix.SymmFrobenius (Fin (n 0))) (Kmat : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j : Fin 2, K.toMatrix (e0 i) (e0 j) = Kmat i j) → inner ℝ K (bmFactor (Vstar 0)) =
        4 * Kmat 0 0 + 2 * Kmat 0 1 + 2 * Kmat 1 0 + Kmat 1 1 := fun K Kmat hK ↦ by
    rw [Matrix.SymmFrobenius.inner_eq_sum, ← e0.sum_comp, Fin.sum_univ_two]
    simp_rw [← e0.sum_comp, Fin.sum_univ_two, hK, hV0_ent, show (e0 0).1 = 0 from rfl,
      show (e0 1).1 = 1 from rfl]; norm_num; ring
  have hinner1 : ∀ (K : Matrix.SymmFrobenius (Fin (n 1))) (r : ℝ),
      K.toMatrix (e1 0) (e1 0) = r → inner ℝ K (bmFactor (Vstar 1)) = r := fun K r hK ↦ by
    rw [Matrix.SymmFrobenius.inner_eq_sum, ← e1.sum_comp, Fin.sum_univ_one, ← e1.sum_comp,
      Fin.sum_univ_one, hK, hV1_ent, mul_one]
  have hVs_feas : M.IsBmPrimalFeasible Vstar := ⟨by
      ext i; fin_cases i; rw [MultiBlockSdp.eqOp_apply, Fin.sum_univ_two,
        hinner0 _ A0.toMatrix (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl),
        hinner1 _ 1 rfl, hA0m]; norm_num, fun j ↦ by
      fin_cases j; rw [MultiBlockSdp.ineqOp_apply, Fin.sum_univ_two,
        hinner0 _ B0.toMatrix (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl),
        hinner1 _ 1 rfl, hB0m]; norm_num⟩
  have hX_feas : M.IsPrimalFeasible Xstar := (M.bmFactor_mem_primalFeasible_iff Vstar).mpr hVs_feas
  have hY_feas : M.IsDualFeasible yₐstar y_bstar := by
    have hZ0_psd : (C0 - (1 : ℝ) • A0 - (2 : ℝ) • B0).toMatrix.PosSemidef := by
      rw [show (C0 - (1 : ℝ) • A0 - (2 : ℝ) • B0).toMatrix = Matrix.vecMulVec
        (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -2)
        (star (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -2)) by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [hC0m, hA0m, hB0m, Matrix.vecMulVec_apply] <;> norm_num]
      exact Matrix.posSemidef_vecMulVec_self_star _
    have hZ1_psd : (C1 - (1 : ℝ) • A1 - (2 : ℝ) • B1).toMatrix.PosSemidef := by
      rw [show (C1 - (1 : ℝ) • A1 - (2 : ℝ) • B1).toMatrix = 0 by
        ext i j; fin_cases i; fin_cases j; simp [hC1m, hA1m, hB1m]; norm_num]
      exact Matrix.PosSemidef.zero
    exact ⟨fun j ↦ by fin_cases j; simp [y_bstar], Fin.forall_fin_two.mpr
      ⟨by rw [ProperCone.mem_psdCone_iff, M.dualSlack_apply, M.eqAdjoint_def, M.ineqAdjoint_def,
          Fin.sum_univ_one, Fin.sum_univ_one]; exact hZ0_psd,
       by rw [ProperCone.mem_psdCone_iff, M.dualSlack_apply, M.eqAdjoint_def, M.ineqAdjoint_def,
          Fin.sum_univ_one, Fin.sum_univ_one]; exact hZ1_psd⟩⟩
  have hp_val : M.primalObj Xstar = 16 := by
    rw [MultiBlockSdp.primalObj_apply, Fin.sum_univ_two]
    change inner ℝ (M.C 0) (bmFactor (Vstar 0)) + inner ℝ (M.C 1) (bmFactor (Vstar 1)) = 16
    rw [hinner0 _ C0.toMatrix (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl),
      hinner1 _ 3 rfl, hC0m]; norm_num
  have hd_val : M.dualObj yₐstar y_bstar = 16 := by
    simp [M, yₐstar, y_bstar, PiLp.inner_apply]; norm_num
  obtain ⟨hkkt, hX_min, _⟩ := M.optimal_of_zero_gap hX_feas hY_feas (hp_val.trans hd_val.symm)
  have hkkt_mix := (M.isKktTriple_toMixedSdp_blockDiagSymm Xstar yₐstar y_bstar).mpr hkkt
  have herr_blk : M.maxError Xstar (M.dualSlackProj yₐstar y_bstar) yₐstar y_bstar = 0 :=
    (M.zero_error_iff_kkt ((M.isPrimalFeasible_iff Xstar).mp hX_feas).1
      ((M.isDualFeasible_iff yₐstar y_bstar).mp hY_feas).1).mpr hkkt
  have herr_mix : M.toMixedSdp.maxError (blockDiagSymm Xstar)
      (M.toMixedSdp.dualSlackProj yₐstar y_bstar) yₐstar y_bstar = 0 := by
    rw [← M.blockDiagSymm_dualSlackProj, M.maxError_toMixedSdp_eq, herr_blk]
  have happ_mix : M.toMixedSdp.complApprox (blockDiagSymm Xstar) yₐstar y_bstar = 0 := by
    have hXp := ((M.toMixedSdp.isPrimalFeasible_iff _).mp
      ((M.isPrimalFeasible_toMixedSdp_blockDiagSymm Xstar).mpr hX_feas)).1
    have hZp := ((M.toMixedSdp.isDualFeasible_iff yₐstar y_bstar).mp
      ((M.isDualFeasible_toMixedSdp_iff yₐstar y_bstar).mpr hY_feas)).2
    exact (M.toMixedSdp.complApprox_eq_compl_of_mem_psdCone hXp hZp).1.trans
      (le_antisymm ((M.toMixedSdp.compl_le_maxError _ _ _ _).trans_eq herr_mix)
        (M.toMixedSdp.compl_nonneg hXp (M.toMixedSdp.dualSlackProj_mem_psdCone _ _) _ _))
  have htol_mix := (M.toMixedSdp.meetsStoppingTol_of_isKktTriple hkkt_mix
    (tol := MixedSdp.defaultStoppingTol) (by norm_num [MixedSdp.defaultStoppingTol])).1
  have hnotP0 : ¬ M.IsPrimalFeasible 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h.2.1) 0; simp [M] at h0
  have hnotD : ¬ M.IsDualFeasible yₐbad 0 := fun h ↦ by
    have h00 := (ProperCone.mem_psdCone_iff.mp (h.2 0)).dotProduct_mulVec_nonneg
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    rw [M.dualSlack_apply, M.eqAdjoint_def, M.ineqAdjoint_def, Fin.sum_univ_one,
      Fin.sum_univ_one] at h00
    change 0 ≤ star (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ⬝ᵥ
      (C0 - (3 : ℝ) • A0 - (0 : ℝ) • B0).toMatrix *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) at h00
    simp [hC0m, hA0m, dotProduct, mulVec] at h00; norm_num at h00
  have hdinf_pos : 0 < M.toMixedSdp.dinf yₐbad 0 (M.toMixedSdp.dualSlackProj yₐbad 0) :=
    lt_of_le_of_ne (M.toMixedSdp.dinf_nonneg yₐbad 0 _) fun h0 ↦ hnotD <|
      (M.isDualFeasible_toMixedSdp_iff yₐbad 0).mp ((M.toMixedSdp.isDualFeasible_iff yₐbad 0).mpr
        ⟨fun _ ↦ le_rfl, (M.toMixedSdp.dinf_eq_zero_iff yₐbad 0 _).mp h0.symm ▸
          M.toMixedSdp.dualSlackProj_mem_psdCone yₐbad 0⟩)
  exact ⟨hP_slater, hD_slater, M.isPrimalSlater_toMixedSdp_iff.mpr hP_slater,
    M.isDualSlater_toMixedSdp_iff.mpr hD_slater, hrank0, hrank1, hmu, hVs_feas, hkkt, hkkt_mix,
    hp_val, hd_val, hX_min, fun V hV ↦ hX_min _ ((M.bmFactor_mem_primalFeasible_iff V).mpr hV),
    herr_blk, herr_mix, happ_mix, htol_mix, hnotP0, hnotD, hdinf_pos,
    lt_of_lt_of_le hdinf_pos (M.toMixedSdp.dinf_le_maxError (blockDiagSymm Xstar)
      (M.toMixedSdp.dualSlackProj yₐbad 0) yₐbad 0)⟩

end MultiBlockWitness
attribute [nolint defsWithUnderscore] matMaxNorm MixedSdp.pinf MixedSdp.gap MixedSdp.dinf
  MixedSdp.compl MixedSdp.complApprox MixedSdp.maxError MixedSdp.meetsStoppingTol
  MixedSdp.maxApproxError MixedSdp.triggersZCheck blockDiagSymm blockExtractSymm
  MultiBlockSdp.C MultiBlockSdp.A MultiBlockSdp.B MultiBlockSdp.a MultiBlockSdp.b multiBlockRank
  MultiBlockSdp.eqAdjoint MultiBlockSdp.dualSlack MultiBlockSdp.toMixedSdp MultiBlockSdp.dinf
  MultiBlockSdp.IsBmPrimalFeasible MultiBlockSdp.bmObj multiBlockMuStart
end Papers.arxiv_2507_20386
