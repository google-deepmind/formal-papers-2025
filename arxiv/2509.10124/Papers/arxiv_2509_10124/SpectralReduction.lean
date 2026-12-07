module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Dorchain, S. Nirmala Jenifer, Timoteo
   Carletti, "Turing patterns on adaptive networks", arXiv:2509.10124 (v2),
   https://arxiv.org/abs/2509.10124v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10124.Linearization
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Spectral Reduction and Stability for Adaptive Reaction-Diffusion Networks

This module formalizes the spectral reduction and stability analysis in Subsection 2.2 and
Appendix C of
*Turing patterns on adaptive networks* (`arXiv:2509.10124v2`):

1. **Unweighted Laplacian spectrum**: Hermitian symmetry, non-positivity `Λ^(α) ≤ 0`, existence
   of the zero mode `Λ^(1) = 0`, and simplicity of `0` (`Λ^(α) < 0` for `α ≠ α₀`) on connected
   graphs.
2. **Kronecker orthogonal block-diagonalization**: conjugation of `reactionDiffBlock` by
   `P = U ⊗ I₂` into `blockDiagonal (fun α ↦ modeMatrix J₀ w₁Star D_u D_v (Λ^(α)))` and full
   characteristic polynomial factorization with eigenvalue multiplicities
   `2 |E(G)|` and `n² - 2 |E(G)|`.
3. **Active-edge Hurwitz stability and eigenvector lifting**: Hurwitz equivalence on the
   `(2n + 2E)`-dimensional active-edge subspace and lifting of unstable modes to Lyapunov
   instability of the coupled linearized ODE.

## Main declarations

- `unweightedLaplacian_isHermitian`, `unweightedLaplacian_eigenvalue_nonpos`,
  `exists_unweightedLaplacian_eigenvalue_eq_zero`,
  `card_unweightedLaplacian_eigenvalue_eq_zero_of_connected`,
  `unweightedLaplacian_eigenvalue_neg_of_connected_of_ne`
- `reactionDiffBlock_conj_eq_blockDiagonal`, `charpoly_reactionDiffBlock`,
  `charpoly_adjDiagBlock`, `charpoly_linearizedBlockLowerMatrix`, `charpoly_activeEdgeMatrix`
- `isHurwitzStable_reactionDiffBlock_iff`, `isHurwitzStable_activeEdgeMatrix_iff`,
  `exists_ball_localExpDecay_activeEdge`
- `exists_pos_eigenvalue_linearizedSystemMatrix_of_modeMatrix`,
  `exists_pos_eigenvalue_linearizedBlockLowerMatrix_of_modeMatrix`,
  `not_lyapunov_stable_linearizedSystem`, `not_isUniformlyStable_linearizedSystem`

## Source correspondence

- `MainDocument.tex` Subsection 2.2, Eq. (11), Eq. (12), Eq. (13), lines 216–242.
- `MainDocument.tex` Appendix C, Eq. (S-9), lines 577–603.

## Formalization Notes

See `ErrataCounterexamples.lean` and `README.md#formalization-notes` for the `2E` vs `E`
weight-eigenvalue multiplicity note (`MainDocument.tex:216, 235, 577`).
-/

namespace Papers.arxiv_2509_10124

open scoped BigOperators Kronecker
open Matrix

public section

section SpectralReduction

variable {V : Type*}

/-- The real unweighted network Laplacian `unweightedLaplacian G` is Hermitian. -/
theorem unweightedLaplacian_isHermitian [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (unweightedLaplacian G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact unweightedLaplacian_isSymm G

/-- Every eigenvalue `Λ^(α)` of `unweightedLaplacian G` is non-positive. -/
theorem unweightedLaplacian_eigenvalue_nonpos [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (α : V) : (unweightedLaplacian_isHermitian G).eigenvalues α ≤ 0 := by
  let hL := unweightedLaplacian_isHermitian G
  rw [hL.eigenvalues_eq α]
  simp only [RCLike.re_to_real, star_trivial]
  have hpsd : 0 ≤ (star ⇑(hL.eigenvectorBasis α)) ⬝ᵥ
      ((-unweightedLaplacian G) *ᵥ ⇑(hL.eigenvectorBasis α)) :=
    (neg_unweightedLaplacian_posSemidef G).dotProduct_mulVec_nonneg _
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Left.nonneg_neg_iff] at hpsd
  exact hpsd

/-- On any nonempty vertex set, `0` is an eigenvalue of `unweightedLaplacian G`. -/
theorem exists_unweightedLaplacian_eigenvalue_eq_zero [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ α : V, (unweightedLaplacian_isHermitian G).eigenvalues α = 0 := by
  let hL := unweightedLaplacian_isHermitian G
  have hmem : (0 : ℝ) ∈ Set.range hL.eigenvalues := by
    rw [← hL.spectrum_real_eq_range_eigenvalues, spectrum.mem_iff]
    simp only [Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub]
    intro hu
    have hu' : IsUnit (unweightedLaplacian G) := by simpa using hu.neg
    obtain ⟨M, hM⟩ := hu'.exists_left_inv
    have hmul : (M * unweightedLaplacian G) *ᵥ (fun _ : V ↦ (1 : ℝ)) =
        (1 : Matrix V V ℝ) *ᵥ (fun _ : V ↦ (1 : ℝ)) := by rw [hM]
    have hzero : unweightedLaplacian G *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
      ext i
      have h1 : unweightedLaplacian G = weightedLaplacian G (fun _ _ ↦ 1) := by
        rw [weightedLaplacian_const, one_smul]
      rw [h1, weightedLaplacian_mulVec_const, Pi.zero_apply]
    rw [← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero, Matrix.one_mulVec] at hmul
    exact one_ne_zero (congrFun hmul (Classical.arbitrary V)).symm
  exact hmem

/-- For a connected finite graph `G`, `0` is a simple eigenvalue of `unweightedLaplacian G`, so all
other `n - 1` eigenvalues are strictly negative. -/
theorem card_unweightedLaplacian_eigenvalue_eq_zero_of_connected [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    (Finset.univ.filter fun α : V ↦ (unweightedLaplacian_isHermitian G).eigenvalues α = 0).card =
      1 := by
  classical
  have : Nonempty V := hconn.nonempty
  let hL := unweightedLaplacian_isHermitian G
  have hcc : Fintype.card G.ConnectedComponent = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk (Classical.arbitrary V), fun c ↦ ?_⟩
    refine SimpleGraph.ConnectedComponent.ind (fun v ↦ ?_) c
    exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v (Classical.arbitrary V))
  have hker_lap : Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).toLin') = 1 := by
    rw [← SimpleGraph.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix, hcc]
  have hker_eq : LinearMap.ker (unweightedLaplacian G).toLin' =
      LinearMap.ker (G.lapMatrix ℝ).toLin' := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply, unweightedLaplacian_eq_neg_lapMatrix,
      Matrix.neg_mulVec, neg_eq_zero]
  have hker : Module.finrank ℝ (LinearMap.ker (unweightedLaplacian G).toLin') = 1 := by
    rw [hker_eq, hker_lap]
  have hrk_null : Module.finrank ℝ (LinearMap.range (unweightedLaplacian G).toLin') +
      Module.finrank ℝ (LinearMap.ker (unweightedLaplacian G).toLin') = Fintype.card V := by
    simpa [Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker
      (unweightedLaplacian G).toLin'
  have hrk : (unweightedLaplacian G).rank + 1 = Fintype.card V := by
    change Module.finrank ℝ (LinearMap.range (unweightedLaplacian G).toLin') + 1 = Fintype.card V
    omega
  have hnonz : (unweightedLaplacian G).rank =
      (Finset.univ.filter fun α : V ↦ hL.eigenvalues α ≠ 0).card := by
    rw [hL.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hsplit : (Finset.univ.filter fun α : V ↦ hL.eigenvalues α = 0).card +
      (Finset.univ.filter fun α : V ↦ hL.eigenvalues α ≠ 0).card = Fintype.card V := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ α : V,
        (if hL.eigenvalues α = 0 then 1 else 0) +
          (if hL.eigenvalues α ≠ 0 then 1 else 0) = 1 := fun α ↦ by
      by_cases h : hL.eigenvalues α = 0 <;> simp [h]
    simp_rw [h1]
    simp
  omega

/-- On a connected graph, any Laplacian mode `α ≠ α₀` distinct from the zero mode `α₀` satisfies
`Λ^(α) < 0`. -/
theorem unweightedLaplacian_eigenvalue_neg_of_connected_of_ne [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) {α₀ α : V}
    (hα₀ : (unweightedLaplacian_isHermitian G).eigenvalues α₀ = 0) (hne : α ≠ α₀) :
    (unweightedLaplacian_isHermitian G).eigenvalues α < 0 := by
  let hL := unweightedLaplacian_isHermitian G
  have hle := unweightedLaplacian_eigenvalue_nonpos G α
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hcard := card_unweightedLaplacian_eigenvalue_eq_zero_of_connected G hconn
  have h2 : 1 < (Finset.univ.filter fun β : V ↦ hL.eigenvalues β = 0).card :=
    Finset.one_lt_card.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩,
      α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα₀⟩, hne⟩
  omega

/-- **Kronecker orthogonal block-diagonalization**: conjugating
`reactionDiffBlock` by `P = U ⊗ I₂` (where `U = eigenvectorUnitary` diagonalizes
`unweightedLaplacian G`) and swapping `V × Fin 2` to `Fin 2 × V` yields the block-diagonal
matrix `blockDiagonal (fun α ↦ modeMatrix J₀ w₁Star D_u D_v (Λ^(α)))`. -/
theorem reactionDiffBlock_conj_eq_blockDiagonal [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ) :
    let hL := unweightedLaplacian_isHermitian G
    let U : Matrix V V ℝ := hL.eigenvectorUnitary
    let P : Matrix (V × Fin 2) (V × Fin 2) ℝ := U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧ P.det ≠ 0 ∧
      Matrix.reindex (Equiv.prodComm V (Fin 2)) (Equiv.prodComm V (Fin 2))
        (Pᵀ * reactionDiffBlock G J₀ w₁Star D_u D_v * P) =
        Matrix.blockDiagonal (fun α : V ↦
          modeMatrix J₀ w₁Star D_u D_v (hL.eigenvalues α)) := by
  intro hL U P
  have hU_star : star U = Uᵀ :=
    (Matrix.star_eq_conjTranspose U).trans (Matrix.conjTranspose_eq_transpose_of_trivial U)
  have hUtU : Uᵀ * U = 1 := by
    rw [← hU_star]
    exact Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    rw [← hU_star]
    exact Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have hPt : Pᵀ = Uᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hab : a = b <;> simp [P, Matrix.transpose_apply, hab, eq_comm]
  have hPtP : Pᵀ * P = 1 := by
    rw [hPt]
    simp only [P, ← Matrix.mul_kronecker_mul, hUtU, Matrix.mul_one, Matrix.one_kronecker_one]
  have hPPt : P * Pᵀ = 1 := by
    rw [hPt]
    simp only [P, ← Matrix.mul_kronecker_mul, hUUt, Matrix.mul_one, Matrix.one_kronecker_one]
  have hPdet : P.det ≠ 0 := by
    intro h0
    have hdet1 : (Pᵀ * P).det = (1 : Matrix (V × Fin 2) (V × Fin 2) ℝ).det := by rw [hPtP]
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hdet1
    exact zero_ne_one hdet1
  have hdiagL : Uᵀ * unweightedLaplacian G * U = Matrix.diagonal hL.eigenvalues := by
    have hconj := hL.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hconj
    change star U * unweightedLaplacian G * U = Matrix.diagonal (RCLike.ofReal ∘ hL.eigenvalues)
      at hconj
    rw [hU_star] at hconj
    simpa [Function.comp_def] using hconj
  have hconjS : Pᵀ * reactionDiffBlock G J₀ w₁Star D_u D_v * P =
      (1 : Matrix V V ℝ) ⊗ₖ J₀ +
        (w₁Star • Matrix.diagonal hL.eigenvalues) ⊗ₖ Matrix.diagonal ![D_u, D_v] := by
    rw [reactionDiffBlock_def, Matrix.mul_add, Matrix.add_mul, hPt]
    simp only [P, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hUtU,
      Matrix.smul_mul, Matrix.mul_smul, hdiagL]
  refine ⟨hPtP, hPPt, hPdet, ?_⟩
  ext ⟨a, α⟩ ⟨b, β⟩
  have h1 := congrFun (congrFun hconjS (α, a)) (β, b)
  rw [Matrix.reindex_apply]
  dsimp
  rw [h1]
  simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul, Matrix.blockDiagonal_apply, modeMatrix_apply]
  by_cases hαβ : α = β
  · subst hαβ
    simp
  · simp [hαβ]

private lemma charpoly_blockDiagonal_finTwo [Fintype V] [DecidableEq V]
    (M : V → Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.blockDiagonal M).charpoly = ∏ α : V, (M α).charpoly := by
  have hcm : (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal (fun α : V ↦ (M α).charmatrix) := by
    apply Matrix.ext
    rintro ⟨a, α⟩ ⟨b, β⟩
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.blockDiagonal_apply, Prod.mk.injEq]
    by_cases hαβ : α = β
    · subst hαβ
      simp
    · simp [Matrix.blockDiagonal_apply, hαβ]
  rw [Matrix.charpoly, hcm, Matrix.det_blockDiagonal]
  rfl

/-- **Characteristic polynomial of `reactionDiffBlock`**:
`det(S - λ I) = ∏_{α} det(J₀ + w₁* Λ^(α) diag(D_u, D_v) - λ I₂)`. -/
theorem charpoly_reactionDiffBlock [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ) :
    (reactionDiffBlock G J₀ w₁Star D_u D_v).charpoly =
      ∏ α : V, (modeMatrix J₀ w₁Star D_u D_v
        ((unweightedLaplacian_isHermitian G).eigenvalues α)).charpoly := by
  let hL := unweightedLaplacian_isHermitian G
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  let P : Matrix (V × Fin 2) (V × Fin 2) ℝ := U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨hPtP, _, hPdet, hbd⟩ := reactionDiffBlock_conj_eq_blockDiagonal G J₀ w₁Star D_u D_v
  have hPinv : P⁻¹ = Pᵀ := Matrix.inv_eq_left_inv hPtP
  have hsim : (Pᵀ * reactionDiffBlock G J₀ w₁Star D_u D_v * P).charpoly =
      (reactionDiffBlock G J₀ w₁Star D_u D_v).charpoly := by
    rw [← hPinv, Matrix.charpoly_mul_comm (P⁻¹ * reactionDiffBlock G J₀ w₁Star D_u D_v) P,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet),
      Matrix.one_mul]
  rw [← hsim, ← Matrix.charpoly_reindex (Equiv.prodComm V (Fin 2)), hbd,
    charpoly_blockDiagonal_finTwo]

/-- The number of ordered adjacent vertex pairs `(i, j)` in a finite simple graph `G` equals
`2 |E(G)|`. -/
theorem card_adjPairs_eq_two_mul_edges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card = 2 * G.edgeFinset.card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hdeg : ∀ i : V, (∑ j : V, if G.Adj i j then (1 : ℕ) else 0) = G.degree i := fun i ↦ by
    simpa using (G.degree_eq_sum_if_adj (R := ℕ) i).symm
  simp_rw [hdeg]
  exact G.sum_degrees_eq_twice_card_edges

/-- The number of non-adjacent ordered pairs `(i, j)` equals `n² - 2 |E(G)|`. -/
theorem card_not_adjPairs_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Finset.univ.filter fun p : V × V ↦ ¬ G.Adj p.1 p.2).card =
      Fintype.card V ^ 2 - 2 * G.edgeFinset.card := by
  have hsplit : (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card +
      (Finset.univ.filter fun p : V × V ↦ ¬ G.Adj p.1 p.2).card = Fintype.card V ^ 2 := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ p : V × V, (if G.Adj p.1 p.2 then 1 else 0) +
        (if ¬ G.Adj p.1 p.2 then 1 else 0) = 1 := fun p ↦ by
      by_cases hp : G.Adj p.1 p.2 <;> simp [hp]
    simp_rw [h1]
    simp [Fintype.card_prod, sq]
  rw [card_adjPairs_eq_two_mul_edges] at hsplit
  omega

/-- Characteristic polynomial of the scaled unrolled adjacency diagonal `c_w A'`:
`(X - c_w)^{2E} X^{n² - 2E}`. -/
theorem charpoly_adjDiagBlock [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c_w : ℝ) :
    (c_w • adjDiagMatrix G).charpoly =
      (Polynomial.X - Polynomial.C c_w) ^ (2 * G.edgeFinset.card) *
        Polynomial.X ^ (Fintype.card V ^ 2 - 2 * G.edgeFinset.card) := by
  have hdiag : c_w • adjDiagMatrix G =
      Matrix.diagonal fun p : V × V ↦ if G.Adj p.1 p.2 then c_w else 0 := by
    rw [adjDiagMatrix_def, ← Matrix.diagonal_smul]
    congr 1
    ext p
    by_cases hp : G.Adj p.1 p.2 <;> simp [hp]
  rw [hdiag, Matrix.charpoly_diagonal,
    ← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (V × V)))
      (p := fun p : V × V ↦ G.Adj p.1 p.2)]
  have h1 : (∏ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
      (Polynomial.X - Polynomial.C (if G.Adj p.1 p.2 then c_w else 0))) =
      (Polynomial.X - Polynomial.C c_w) ^ (2 * G.edgeFinset.card) := by
    have hcongr : (∏ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
        (Polynomial.X - Polynomial.C (if G.Adj p.1 p.2 then c_w else 0))) =
        ∏ _p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
          (Polynomial.X - Polynomial.C c_w) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_filter.mp hp).2 hnot]
    rw [hcongr, Finset.prod_const, card_adjPairs_eq_two_mul_edges]
  have h2 : (∏ p ∈ Finset.univ.filter (fun p : V × V ↦ ¬ G.Adj p.1 p.2),
      (Polynomial.X - Polynomial.C (if G.Adj p.1 p.2 then c_w else 0))) =
      Polynomial.X ^ (Fintype.card V ^ 2 - 2 * G.edgeFinset.card) := by
    have hcongr : (∏ p ∈ Finset.univ.filter (fun p : V × V ↦ ¬ G.Adj p.1 p.2),
        (Polynomial.X - Polynomial.C (if G.Adj p.1 p.2 then c_w else 0))) =
        ∏ _p ∈ Finset.univ.filter (fun p : V × V ↦ ¬ G.Adj p.1 p.2), Polynomial.X := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [ite_eq_right_iff.mpr fun hadj ↦ absurd hadj (Finset.mem_filter.mp hp).2, map_zero,
        sub_zero]
    rw [hcongr, Finset.prod_const, card_not_adjPairs_eq]
  rw [h1, h2]

/-- **Full block-lower-triangular characteristic polynomial factorization**:
`det(M - λ I) = (∏_α det(modeMatrix(Λ^(α)) - λ I₂)) (λ - c_w)^{2E} λ^{n² - 2E}`. -/
theorem charpoly_linearizedBlockLowerMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C : Matrix (V × V) (V × Fin 2) ℝ) (c_w : ℝ) :
    (linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v C c_w).charpoly =
      (∏ α : V, (modeMatrix J₀ w₁Star D_u D_v
        ((unweightedLaplacian_isHermitian G).eigenvalues α)).charpoly) *
      (Polynomial.X - Polynomial.C c_w) ^ (2 * G.edgeFinset.card) *
      Polynomial.X ^ (Fintype.card V ^ 2 - 2 * G.edgeFinset.card) := by
  have hcm : (linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v C c_w).charmatrix =
      Matrix.fromBlocks (reactionDiffBlock G J₀ w₁Star D_u D_v).charmatrix 0
        (-(C.map Polynomial.C)) (c_w • adjDiagMatrix G).charmatrix := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [linearizedBlockLowerMatrix_def, Matrix.charmatrix, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.fromBlocks]
  rw [Matrix.charpoly, hcm, Matrix.det_fromBlocks_zero₁₂]
  change (reactionDiffBlock G J₀ w₁Star D_u D_v).charpoly *
    (c_w • adjDiagMatrix G).charpoly = _
  rw [charpoly_reactionDiffBlock, charpoly_adjDiagBlock, mul_assoc]

/-- `reactionDiffBlock` is Hurwitz stable if and only if every `2 × 2` mode matrix
`modeMatrix J₀ w₁Star D_u D_v (Λ^(α))` is Hurwitz stable. -/
theorem isHurwitzStable_reactionDiffBlock_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ) :
    (reactionDiffBlock G J₀ w₁Star D_u D_v).IsHurwitzStable ↔
      ∀ α : V, (modeMatrix J₀ w₁Star D_u D_v
        ((unweightedLaplacian_isHermitian G).eigenvalues α)).IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_iff, charpoly_reactionDiffBlock, map_prod,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, forall_exists_index]
  exact ⟨fun h α z hz ↦ h z α hz, fun h z α hz ↦ h α z hz⟩

/-- Characteristic polynomial of the active-edge restriction `activeEdgeMatrix`. -/
theorem charpoly_activeEdgeMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C_act : Matrix {p : V × V // G.Adj p.1 p.2} (V × Fin 2) ℝ) (c_w : ℝ) :
    (activeEdgeMatrix G J₀ w₁Star D_u D_v C_act c_w).charpoly =
      (∏ α : V, (modeMatrix J₀ w₁Star D_u D_v
        ((unweightedLaplacian_isHermitian G).eigenvalues α)).charpoly) *
      (Polynomial.X - Polynomial.C c_w) ^ (2 * G.edgeFinset.card) := by
  have hcm : (activeEdgeMatrix G J₀ w₁Star D_u D_v C_act c_w).charmatrix =
      Matrix.fromBlocks (reactionDiffBlock G J₀ w₁Star D_u D_v).charmatrix 0
        (-(C_act.map Polynomial.C))
        (c_w • (1 : Matrix {p : V × V // G.Adj p.1 p.2}
          {p : V × V // G.Adj p.1 p.2} ℝ)).charmatrix := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [activeEdgeMatrix_def, Matrix.charmatrix, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.fromBlocks]
  rw [Matrix.charpoly, hcm, Matrix.det_fromBlocks_zero₁₂]
  change (reactionDiffBlock G J₀ w₁Star D_u D_v).charpoly *
    (c_w • (1 : Matrix {p : V × V // G.Adj p.1 p.2} {p : V × V // G.Adj p.1 p.2} ℝ)).charpoly = _
  have hdiag : (c_w • (1 : Matrix {p : V × V // G.Adj p.1 p.2} {p : V × V // G.Adj p.1 p.2} ℝ)) =
      Matrix.diagonal (fun _ : {p : V × V // G.Adj p.1 p.2} ↦ c_w) := by
    ext p q
    simp [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  rw [charpoly_reactionDiffBlock, hdiag, Matrix.charpoly_diagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_subtype, card_adjPairs_eq_two_mul_edges]

/-- On a graph with at least one edge, `activeEdgeMatrix` is Hurwitz stable if and only if
`c_w < 0` and every `2 × 2` mode matrix is Hurwitz stable. -/
theorem isHurwitzStable_activeEdgeMatrix_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hedge : G.edgeFinset.Nonempty)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C_act : Matrix {p : V × V // G.Adj p.1 p.2} (V × Fin 2) ℝ) (c_w : ℝ) :
    (activeEdgeMatrix G J₀ w₁Star D_u D_v C_act c_w).IsHurwitzStable ↔
      c_w < 0 ∧ ∀ α : V, (modeMatrix J₀ w₁Star D_u D_v
        ((unweightedLaplacian_isHermitian G).eigenvalues α)).IsHurwitzStable := by
  have h2E : 2 * G.edgeFinset.card ≠ 0 := by
    have := hedge.card_pos
    omega
  simp only [Matrix.isHurwitzStable_iff, charpoly_activeEdgeMatrix, map_mul, map_prod, map_pow,
    map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, pow_eq_zero_iff h2E, sub_eq_zero]
  constructor
  · intro h
    refine ⟨?_, fun α z hz ↦ h z (Or.inl ⟨α, hz⟩)⟩
    have hc := h (c_w : ℂ) (Or.inr rfl)
    simpa using hc
  · rintro ⟨hcw, hmodes⟩ z (⟨α, hz⟩ | rfl)
    · exact hmodes α z hz
    · simpa using hcw

/-- **Local exponential stability on the active-edge phase space**: whenever `c_w < 0` and every
Laplacian mode matrix is Hurwitz stable, any smooth vector field on
`((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ` with Jacobian `activeEdgeMatrix` at an
equilibrium `x₀` is locally exponentially stable. -/
theorem exists_ball_localExpDecay_activeEdge [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hedge : G.edgeFinset.Nonempty)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C_act : Matrix {p : V × V // G.Adj p.1 p.2} (V × Fin 2) ℝ) (c_w : ℝ)
    (hcw : c_w < 0)
    (hmodes : ∀ α : V, (modeMatrix J₀ w₁Star D_u D_v
      ((unweightedLaplacian_isHermitian G).eigenvalues α)).IsHurwitzStable)
    {F : (((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) →
      (((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ)}
    {x₀ : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ}
    {r : ℝ} (hr : 0 < r) (hF0 : F x₀ = 0)
    (hFderiv : HasFDerivAt F
      (LinearMap.toContinuousLinearMap
        (activeEdgeMatrix G J₀ w₁Star D_u D_v C_act c_w).mulVecLin) x₀) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ,
        ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F (x t)) (Set.Ici 0) t) →
        ‖x 0 - x₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < r ∧ ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hF0 hFderiv
    ((isHurwitzStable_activeEdgeMatrix_iff G hedge J₀ w₁Star D_u D_v C_act c_w).mpr
      ⟨hcw, hmodes⟩)

/-- **Local exponential stability of the nonlinear adaptive reaction-diffusion system
`adaptiveSystemActiveRHS`**: directly instantiates `exists_ball_localExpDecay_activeEdge` on the
`(2n + 2E)`-dimensional active-edge restriction of `adaptiveSystemRHS` around
`homogEquilibriumActiveState G uStar vStar w₁Star`. -/
theorem exists_ball_localExpDecay_adaptiveSystem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hedge : G.edgeFinset.Nonempty)
    (f g : ℝ → ℝ → ℝ) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v uStar vStar AStar w₁Star dwk : ℝ) (k : ℝ → ℝ)
    (hf : f uStar vStar = 0) (hg : g uStar vStar = 0) (hk : k w₁Star = 0)
    (hfderiv : HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![f (p 0) (p 1), g (p 0) (p 1)])
      (LinearMap.toContinuousLinearMap J₀.mulVecLin) ![uStar, vStar])
    (hkderiv : HasDerivAt k dwk w₁Star)
    (hcw : AStar * dwk < 0)
    (hmodes : ∀ α : V, (modeMatrix J₀ w₁Star D_u D_v
      ((unweightedLaplacian_isHermitian G).eigenvalues α)).IsHurwitzStable)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ,
        ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y
            (adaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k (y t))
            (Set.Ici 0) t) →
        ‖y 0 - homogEquilibriumActiveState G uStar vStar w₁Star‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖y t - homogEquilibriumActiveState G uStar vStar w₁Star‖ < r ∧
          ‖y t - homogEquilibriumActiveState G uStar vStar w₁Star‖ ≤
            K * Real.exp (-α * t) *
              ‖y 0 - homogEquilibriumActiveState G uStar vStar w₁Star‖ :=
  exists_ball_localExpDecay_activeEdge G hedge J₀ w₁Star D_u D_v 0 (AStar * dwk) hcw hmodes hr
    (adaptiveSystemActiveRHS_homogEquilibriumActiveState_eq_zero G f g D_u D_v uStar vStar AStar
      w₁Star k hf hg hk)
    (hasFDerivAt_adaptiveSystemActive G f g J₀ D_u D_v uStar vStar AStar w₁Star dwk k hfderiv
      hkderiv)

/-- **Local exponential stability of the global-amplitude nonlinear adaptive system
(`Appendix B`)**: directly instantiates `exists_ball_localExpDecay_activeEdge` on
`globalAdaptiveSystemActiveRHS` around `homogEquilibriumActiveState G uStar vStar w₁Star`. -/
theorem exists_ball_localExpDecay_globalAdaptiveSystem [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hedge : G.edgeFinset.Nonempty)
    (f g : ℝ → ℝ → ℝ) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v uStar vStar AStar w₁Star dwk : ℝ) (k : ℝ → ℝ)
    (hf : f uStar vStar = 0) (hg : g uStar vStar = 0) (hk : k w₁Star = 0)
    (hfderiv : HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![f (p 0) (p 1), g (p 0) (p 1)])
      (LinearMap.toContinuousLinearMap J₀.mulVecLin) ![uStar, vStar])
    (hkderiv : HasDerivAt k dwk w₁Star)
    (hcw : AStar * dwk < 0)
    (hmodes : ∀ α : V, (modeMatrix J₀ w₁Star D_u D_v
      ((unweightedLaplacian_isHermitian G).eigenvalues α)).IsHurwitzStable)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ,
        ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y
            (globalAdaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k (y t))
            (Set.Ici 0) t) →
        ‖y 0 - homogEquilibriumActiveState G uStar vStar w₁Star‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖y t - homogEquilibriumActiveState G uStar vStar w₁Star‖ < r ∧
          ‖y t - homogEquilibriumActiveState G uStar vStar w₁Star‖ ≤
            K * Real.exp (-α * t) *
              ‖y 0 - homogEquilibriumActiveState G uStar vStar w₁Star‖ :=
  exists_ball_localExpDecay_activeEdge G hedge J₀ w₁Star D_u D_v 0 (AStar * dwk) hcw hmodes hr
    (globalAdaptiveSystemActiveRHS_homogEquilibriumActiveState_eq_zero G f g D_u D_v uStar vStar
      AStar w₁Star k hf hg hk)
    (hasFDerivAt_globalAdaptiveSystemActive G f g J₀ D_u D_v uStar vStar AStar w₁Star dwk k
      hfderiv hkderiv)

/-- **Full-space local exponential stability of `adaptiveSystemRHS` on the invariant active-edge
subspace**: any forward-time trajectory of the full `(2n + n²)`-dimensional `adaptiveSystemRHS`
whose non-edge weights start at `w₁*` remains invariant on non-edges and decays exponentially to
`homogEquilibriumState uStar vStar w₁Star`. -/
theorem exists_ball_localExpDecay_adaptiveSystem_of_nonedge_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hedge : G.edgeFinset.Nonempty)
    (f g : ℝ → ℝ → ℝ) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v uStar vStar AStar w₁Star dwk : ℝ) (k : ℝ → ℝ)
    (hf : f uStar vStar = 0) (hg : g uStar vStar = 0) (hk : k w₁Star = 0)
    (hfderiv : HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![f (p 0) (p 1), g (p 0) (p 1)])
      (LinearMap.toContinuousLinearMap J₀.mulVecLin) ![uStar, vStar])
    (hkderiv : HasDerivAt k dwk w₁Star)
    (hcw : AStar * dwk < 0)
    (hmodes : ∀ α : V, (modeMatrix J₀ w₁Star D_u D_v
      ((unweightedLaplacian_isHermitian G).eigenvalues α)).IsHurwitzStable)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ z : ℝ → ((V × Fin 2) ⊕ (V × V)) → ℝ,
        ContinuousOn z (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt z
            (adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (z t))
            (Set.Ici 0) t) →
        (∀ i j, ¬ G.Adj i j → z 0 (Sum.inr (i, j)) = w₁Star) →
        ‖z 0 - homogEquilibriumState uStar vStar w₁Star‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖z t - homogEquilibriumState uStar vStar w₁Star‖ < r ∧
          ‖z t - homogEquilibriumState uStar vStar w₁Star‖ ≤
            K * Real.exp (-α * t) *
              ‖z 0 - homogEquilibriumState uStar vStar w₁Star‖ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdecay⟩ := exists_ball_localExpDecay_adaptiveSystem G hedge f g J₀
    D_u D_v uStar vStar AStar w₁Star dwk k hf hg hk hfderiv hkderiv hcw hmodes hr
  refine ⟨δ, hδ, K, hK, α, hα, fun z hz_cont hz_deriv hnonedge hz0 t ht ↦ ?_⟩
  let y : ℝ → ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ :=
    fun s ↦ activeEdgeProjCLM G (z s)
  have hy_cont : ContinuousOn y (Set.Ici 0) :=
    (activeEdgeProjCLM G).continuous.comp_continuousOn hz_cont
  have hy_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt y
        (adaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k (y s)) (Set.Ici 0) s := by
    intro s hs
    have hcomp := (activeEdgeProjCLM G).hasFDerivAt.comp_hasDerivWithinAt s (hz_deriv s hs)
    change HasDerivWithinAt y
      (activeEdgeProjCLM G (adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (z s)))
      (Set.Ici 0) s at hcomp
    rwa [activeEdgeProjCLM_apply, activeEdgeProj_adaptiveSystemRHS,
      ← activeEdgeProjCLM_apply] at hcomp
  have hdiff0 : ∀ i j, ¬ G.Adj i j →
      (z 0 - (homogEquilibriumState uStar vStar w₁Star : ((V × Fin 2) ⊕ (V × V)) → ℝ))
        (Sum.inr (i, j)) = 0 := by
    intro i j hnadj
    simp [hnonedge i j hnadj]
  have hproj0 : y 0 - homogEquilibriumActiveState G uStar vStar w₁Star =
      activeEdgeProj G (z 0 - homogEquilibriumState uStar vStar w₁Star) := by
    ext idx
    rcases idx with p | p <;> simp [y, homogEquilibriumActiveState_def]
  have hnorm0 : ‖y 0 - homogEquilibriumActiveState G uStar vStar w₁Star‖ =
      ‖z 0 - homogEquilibriumState uStar vStar w₁Star‖ := by
    rw [hproj0, ← norm_eq_norm_activeEdgeProj G hdiff0]
  have hy0 : ‖y 0 - homogEquilibriumActiveState G uStar vStar w₁Star‖ < δ := by
    rw [hnorm0]
    exact hz0
  have hnonedge_t : ∀ i j, ¬ G.Adj i j → z t (Sum.inr (i, j)) = w₁Star := by
    intro i j hnadj
    let coord : (((V × Fin 2) ⊕ (V × V)) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V × Fin 2) ⊕ (V × V) ↦ ℝ)
        (Sum.inr (i, j))
    let g_ij : ℝ → ℝ := fun s ↦ coord (z s)
    have hg_cont : ContinuousOn g_ij (Set.Icc 0 t) :=
      (coord.continuous.comp_continuousOn hz_cont).mono Set.Icc_subset_Ici_self
    have hg_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt g_ij 0 (Set.Ici s) s := by
      intro s hs
      have hzero : coord (adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (z s)) = 0 := by
        simp [coord, adaptiveSystemRHS_inr, adaptiveWeightRHS_def, hnadj]
      have hc := (coord.hasFDerivAt.comp_hasDerivWithinAt s (hz_deriv s hs.1)).mono
        (Set.Ici_subset_Ici.mpr hs.1)
      change HasDerivWithinAt g_ij
        (coord (adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (z s))) (Set.Ici s) s at hc
      rwa [hzero] at hc
    have hc_deriv : ∀ s ∈ Set.Ico (0 : ℝ) t,
        HasDerivWithinAt (fun _ : ℝ ↦ g_ij 0) 0 (Set.Ici s) s :=
      fun _ _ ↦ hasDerivWithinAt_const _ _ _
    have hle : g_ij t ≤ g_ij 0 :=
      image_le_of_deriv_right_le_deriv_boundary hg_cont hg_deriv (B := fun _ ↦ g_ij 0)
        (B' := fun _ ↦ 0) le_rfl continuousOn_const hc_deriv (fun _ _ ↦ le_rfl)
        (Set.right_mem_Icc.mpr ht)
    have hge : g_ij 0 ≤ g_ij t :=
      image_le_of_deriv_right_le_deriv_boundary (f := fun _ ↦ g_ij 0) (f' := fun _ ↦ 0)
        continuousOn_const hc_deriv le_rfl hg_cont hg_deriv (fun _ _ ↦ le_rfl)
        (Set.right_mem_Icc.mpr ht)
    have heq : g_ij t = g_ij 0 := le_antisymm hle hge
    simpa [g_ij, coord, hnonedge i j hnadj] using heq
  have hdifft : ∀ i j, ¬ G.Adj i j →
      (z t - (homogEquilibriumState uStar vStar w₁Star : ((V × Fin 2) ⊕ (V × V)) → ℝ))
        (Sum.inr (i, j)) = 0 := by
    intro i j hnadj
    simp [hnonedge_t i j hnadj]
  have hprojt : y t - homogEquilibriumActiveState G uStar vStar w₁Star =
      activeEdgeProj G (z t - homogEquilibriumState uStar vStar w₁Star) := by
    ext idx
    rcases idx with p | p <;> simp [y, homogEquilibriumActiveState_def]
  have hnormt : ‖y t - homogEquilibriumActiveState G uStar vStar w₁Star‖ =
      ‖z t - homogEquilibriumState uStar vStar w₁Star‖ := by
    rw [hprojt, ← norm_eq_norm_activeEdgeProj G hdifft]
  obtain ⟨hr_y, hle_y⟩ := hdecay y hy_cont hy_deriv hy0 t ht
  rw [hnormt] at hr_y hle_y
  rw [hnorm0] at hle_y
  exact ⟨hr_y, hle_y⟩

/-- **Mode eigenvector lifting to `reactionDiffBlock`**: if `modeMatrix J₀ w₁Star D_u D_v (Λ^(α))`
has eigenvalue `lam` with eigenvector `v ≠ 0`, then `φ^(α) ⊗ v` is a nonzero eigenvector of
`reactionDiffBlock` with the same eigenvalue `lam`. -/
theorem exists_eigenvalue_reactionDiffBlock_of_modeMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (α : V) {lam : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hmv : modeMatrix J₀ w₁Star D_u D_v
      ((unweightedLaplacian_isHermitian G).eigenvalues α) *ᵥ v = lam • v) :
    ∃ x : V × Fin 2 → ℝ, x ≠ 0 ∧ reactionDiffBlock G J₀ w₁Star D_u D_v *ᵥ x = lam • x := by
  let hL := unweightedLaplacian_isHermitian G
  let φ : V → ℝ := ⇑(hL.eigenvectorBasis α)
  have hφ_ne : φ ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hL.eigenvectorBasis.orthonormal.ne_zero α)
  have hLφ : unweightedLaplacian G *ᵥ φ = hL.eigenvalues α • φ :=
    hL.mulVec_eigenvectorBasis α
  let x : V × Fin 2 → ℝ := fun p ↦ φ p.1 * v p.2
  have hx_ne : x ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hφ_ne
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hv
    intro hx0
    exact mul_ne_zero hi₀ ha₀ (congrFun hx0 (i₀, a₀))
  refine ⟨x, hx_ne, ?_⟩
  ext ⟨i, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    reactionDiffBlock_apply, x, Pi.smul_apply, smul_eq_mul, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hLφ_i : ∑ j : V, unweightedLaplacian G i j * φ j = hL.eigenvalues α * φ i := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hLφ i
  have hmv_a : J₀ a 0 * v 0 + J₀ a 1 * v 1 +
      w₁Star * hL.eigenvalues α * (if a = 0 then ![D_u, D_v] a else 0) * v 0 +
      w₁Star * hL.eigenvalues α * (if a = 1 then ![D_u, D_v] a else 0) * v 1 =
      lam * v a := by
    have ha := congrFun hmv a
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeMatrix_apply, Pi.smul_apply,
      smul_eq_mul] at ha
    linarith
  have hs0 : (∑ j : V, w₁Star * unweightedLaplacian G i j *
      (if a = 0 then ![D_u, D_v] a else 0) * (φ j * v 0)) =
      w₁Star * (if a = 0 then ![D_u, D_v] a else 0) * v 0 *
        ∑ j : V, unweightedLaplacian G i j * φ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hs1 : (∑ j : V, w₁Star * unweightedLaplacian G i j *
      (if a = 1 then ![D_u, D_v] a else 0) * (φ j * v 1)) =
      w₁Star * (if a = 1 then ![D_u, D_v] a else 0) * v 1 *
        ∑ j : V, unweightedLaplacian G i j * φ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hs0, hs1, hLφ_i]
  linear_combination φ i * hmv_a

/-- **Full-system eigenvector lifting for `linearizedSystemMatrix`**:
any positive-eigenvalue mode of `modeMatrix` lifts directly to a positive-eigenvalue eigenvector
of `linearizedSystemMatrix` (for arbitrary `AStar * dwk`). -/
theorem exists_pos_eigenvalue_linearizedSystemMatrix_of_modeMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v AStar dwk : ℝ)
    (α : V) {lam : ℝ} (hlam : 0 < lam) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hmv : modeMatrix J₀ w₁Star D_u D_v
      ((unweightedLaplacian_isHermitian G).eigenvalues α) *ᵥ v = lam • v) :
    ∃ (lam' : ℝ) (z : (V × Fin 2) ⊕ (V × V) → ℝ),
      0 < lam' ∧ z ≠ 0 ∧
      linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk *ᵥ z = lam' • z := by
  obtain ⟨x, hx, hSx⟩ :=
    exists_eigenvalue_reactionDiffBlock_of_modeMatrix G J₀ w₁Star D_u D_v α hv hmv
  refine ⟨lam, Sum.elim x 0, hlam, ?_, ?_⟩
  · intro hz0
    apply hx
    ext p
    exact congrFun hz0 (Sum.inl p)
  · ext idx
    rcases idx with p | p
    · simp [linearizedSystemMatrix_def, linearizedBlockLowerMatrix_def,
        Matrix.fromBlocks_mulVec, hSx]
    · simp [linearizedSystemMatrix_def, linearizedBlockLowerMatrix_def,
        Matrix.fromBlocks_mulVec]

/-- **Block-lower-triangular eigenvector lifting (`Appendix C`)**:
for any lower-left coupling `C` and any `c_w ≤ 0` (such as `c_w = -b w* < 0`), a strictly positive
eigenvalue `lam > 0` of `modeMatrix` lifts to a nonzero eigenvector of
`linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v C c_w` with eigenvalue `lam > 0`. -/
theorem exists_pos_eigenvalue_linearizedBlockLowerMatrix_of_modeMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C : Matrix (V × V) (V × Fin 2) ℝ) {c_w : ℝ} (hcw : c_w ≤ 0)
    (α : V) {lam : ℝ} (hlam : 0 < lam) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hmv : modeMatrix J₀ w₁Star D_u D_v
      ((unweightedLaplacian_isHermitian G).eigenvalues α) *ᵥ v = lam • v) :
    ∃ (lam' : ℝ) (z : (V × Fin 2) ⊕ (V × V) → ℝ),
      0 < lam' ∧ z ≠ 0 ∧
      linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v C c_w *ᵥ z = lam' • z := by
  classical
  obtain ⟨x, hx, hSx⟩ :=
    exists_eigenvalue_reactionDiffBlock_of_modeMatrix G J₀ w₁Star D_u D_v α hv hmv
  let y : V × V → ℝ := fun p ↦
    if G.Adj p.1 p.2 then (C *ᵥ x) p / (lam - c_w) else (C *ᵥ x) p / lam
  refine ⟨lam, Sum.elim x y, hlam, ?_, ?_⟩
  · intro hz0
    apply hx
    ext p
    exact congrFun hz0 (Sum.inl p)
  · ext idx
    rcases idx with p | p
    · simp [linearizedBlockLowerMatrix_def, Matrix.fromBlocks_mulVec, hSx]
    · simp only [linearizedBlockLowerMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply,
        adjDiagMatrix_mulVec, smul_eq_mul]
      by_cases hadj : G.Adj p.1 p.2
      · have hne : lam - c_w ≠ 0 := by linarith
        simp only [y, hadj, ↓reduceIte]
        field_simp [hne]
        ring
      · simp only [y, hadj, ↓reduceIte, mul_zero, add_zero]
        field_simp [hlam.ne']

/-- **Lyapunov instability of the full coupled linearized ODE**: if
some Laplacian mode `α` has a strictly positive real eigenvalue `lam > 0`, then at every initial
time `t₀` and radius `δ > 0` there exist arbitrarily small perturbations of any global linearized
trajectory that grow to norm `≥ 1`. -/
theorem not_lyapunov_stable_linearizedSystem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v AStar dwk : ℝ)
    (α : V) {lam : ℝ} (hlam : 0 < lam) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hmv : modeMatrix J₀ w₁Star D_u D_v
      ((unweightedLaplacian_isHermitian G).eigenvalues α) *ᵥ v = lam • v)
    {g x : ℝ → ((V × Fin 2) ⊕ (V × V)) → ℝ}
    (hx : ODE.IsLinearSol
      (LinearMap.toContinuousLinearMap
        (linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk).mulVecLin) g x)
    (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℝ → ((V × Fin 2) ⊕ (V × V)) → ℝ,
      ODE.IsLinearSol
        (LinearMap.toContinuousLinearMap
          (linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk).mulVecLin) g y ∧
      ‖y t₀ - x t₀‖ < δ ∧ ∃ t ≥ t₀, 1 ≤ ‖y t - x t‖ := by
  obtain ⟨lam', z, hlam', hz, hMz⟩ :=
    exists_pos_eigenvalue_linearizedSystemMatrix_of_modeMatrix G J₀ w₁Star D_u D_v AStar dwk
      α hlam hv hmv
  exact ODE.not_lyapunov_stable_at_of_exists_pos_eigenvalue hx
    ⟨lam', z, hlam', hz, by simpa using hMz⟩ t₀ hδ

/-- **Failure of uniform stability for the full coupled linearized ODE**: when some Laplacian
mode has a strictly positive real eigenvalue,
no global solution of the coupled linearized system is uniformly stable. -/
theorem not_isUniformlyStable_linearizedSystem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v AStar dwk : ℝ)
    (α : V) {lam : ℝ} (hlam : 0 < lam) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hmv : modeMatrix J₀ w₁Star D_u D_v
      ((unweightedLaplacian_isHermitian G).eigenvalues α) *ᵥ v = lam • v)
    (g x : ℝ → ((V × Fin 2) ⊕ (V × V)) → ℝ) :
    ¬ ODE.IsUniformlyStable
      (LinearMap.toContinuousLinearMap
        (linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk).mulVecLin) g x := by
  obtain ⟨lam', z, hlam', hz, hMz⟩ :=
    exists_pos_eigenvalue_linearizedSystemMatrix_of_modeMatrix G J₀ w₁Star D_u D_v AStar dwk
      α hlam hv hmv
  exact ODE.not_isUniformlyStable_of_exists_pos_eigenvalue
    ⟨lam', z, hlam', hz, by simpa using hMz⟩ g x

end SpectralReduction

end

end Papers.arxiv_2509_10124
