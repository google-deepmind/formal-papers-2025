module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, Xinyi Chen, Hao Liu, "Hexagonal and
   k-hexagonal graph's normalized Laplacian spectrum and applications", arXiv:2504.12781,
   https://arxiv.org/abs/2504.12781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2504_12781.Defs
public import Papers.arxiv_2504_12781.OrderSize
public import Papers.arxiv_2504_12781.SpectrumPoly

import PaperLib.Analysis.Matrix.PseudoInverseTrace
import PaperLib.Combinatorics.SpectralGraph.IncidenceRank
import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Laplacian Spectrum of Iterated Hexagonal and $k$-Hexagonal Graphs

Complete spectral factorization and multiplicity characterization (under standard Lean axioms) for
the normalized Laplacian matrices of $H^k(G)$, $H(G)$, $H_n(G)$, and $H^k_n(G)$:

1. **Normalized Laplacian spectrum and multiplicity API**: `normLapSpectrum`, `normLapMult`,
   bounds `[0, 2]`, characteristic-polynomial root identification, isomorphism invariance, and
   connected multiplicities of `0` and `2`.
2. **Schur complement characteristic polynomial**: explicit `4 × 4` block inversion (`D₀`, `adjD₀`,
   `invD₀`), block reindexing `hexVertEquiv`, Schur complement reduction of
   `x • 1 - (hexGraph G k).normLapMatrix`, spectral diagonalization of `G.normLapMatrix`, and the
   exact polynomial identity `charpoly_hexGraph_mul`.
3. **Exact factorizations and multiset spectra**: cancellation of `(q5Poly * q3Poly) ^ |V|` in both
   bipartite and non-bipartite connected cases (`charpoly_hexGraph_of_isBipartite`,
   `charpoly_hexGraph_of_not_isBipartite`), and multiset decompositions `normLapSpectrum_hexGraph`,
   `normLapSpectrum_iterHexGraph_succ`, and `normLapSpectrum_iterHexagonalGraph_succ`.
4. **Iterated spectral theorems and $k = 1$ correspondence**: individual and unified multiplicity
   characterizations `theo1_normLapSpectrum` (for `H_n(G)`) and `theo2_normLapSpectrum` (for
   `H^k_n(G)`, `2 ≤ k`), together with the `k = 1` specialization lemmas `roots_fiberPoly_one`,
   `roots_r0Poly_one`, `roots_r2Poly_one`, `normLapSpectrum_iterHexGraph_one_eq`, and
   `normLapSpectrum_iterHexGraph_one_succ_eq_theo1`.

## Main declarations

- `Papers.«arxiv-2504.12781».normLapSpectrum`, `normLapMult`, `normLapMult_zero_of_connected`,
  `normLapMult_two_of_connected`.
- `Papers.«arxiv-2504.12781».D₀`, `adjD₀`, `invD₀`, `hexVertEquiv`, `charpoly_hexGraph_mul`.
- `Papers.«arxiv-2504.12781».charpoly_hexGraph_of_isBipartite`,
  `charpoly_hexGraph_of_not_isBipartite`, `normLapSpectrum_hexGraph`,
  `normLapSpectrum_iterHexGraph_succ`, `normLapSpectrum_iterHexagonalGraph_succ`.
- `Papers.«arxiv-2504.12781».theo1_normLapSpectrum`, `theo2_normLapSpectrum`,
  `normLapSpectrum_iterHexGraph_one_eq`, `normLapSpectrum_iterHexGraph_one_succ_eq_theo1`.

## Source correspondence

Corresponds to Theorems `theo1` and `theo2` (Section 2) and Section 3.3 (`k = 1` spectral
correspondence via `eq60`) in Hao Li, Xinyi Chen, and Hao Liu, *"Hexagonal and $k$-hexagonal
graph's normalized Laplacian spectrum and applications"* (`arXiv:2504.12781`). Note that at `n = 1`
in the hexagonal case (`k = 1`), the multiplicities `E_0 - N_0 + 1` (for trees) and `E_0 - N_0`
(for unicyclic non-bipartite graphs) vanish, while the multiplicity formulas hold unconditionally
for every connected nontrivial graph and `1 ≤ n`.
-/

@[expose] public section

namespace Papers.arxiv_2504_12781

open Matrix Polynomial
open scoped BigOperators

/-! ### 1. Normalized Laplacian Spectrum and Multiplicity API -/

section SpectrumAPI

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The normalized Laplacian spectrum of a finite simple graph `G` as a `Multiset ℝ`. -/
noncomputable def normLapSpectrum : Multiset ℝ :=
  Multiset.map G.isHermitian_normLapMatrix.eigenvalues₀ Finset.univ.val

/-- Definitional expansion of `normLapSpectrum`. -/
theorem normLapSpectrum_def :
    normLapSpectrum G = Multiset.map G.isHermitian_normLapMatrix.eigenvalues₀ Finset.univ.val := rfl

/-- The cardinality of `normLapSpectrum G` equals `Fintype.card V`. -/
@[simp]
theorem card_normLapSpectrum : (normLapSpectrum G).card = Fintype.card V :=
  (Multiset.card_map _ _).trans (Finset.card_univ.trans (Fintype.card_fin _))

/-- Every normalized Laplacian eigenvalue is nonnegative. -/
theorem mem_normLapSpectrum_nonneg {μ : ℝ} (hμ : μ ∈ normLapSpectrum G) : 0 ≤ μ :=
  let ⟨i, _, hi⟩ := Multiset.mem_map.mp hμ; hi ▸ G.eigenvalues₀_normLapMatrix_nonneg i

/-- Every normalized Laplacian eigenvalue is at most `2`. -/
theorem mem_normLapSpectrum_le_two {μ : ℝ} (hμ : μ ∈ normLapSpectrum G) : μ ≤ 2 :=
  let ⟨i, _, hi⟩ := Multiset.mem_map.mp hμ; hi ▸ G.eigenvalues₀_normLapMatrix_le_two i

/-- `normLapSpectrum G` equals the multiset of real roots of `G.normLapMatrix.charpoly`. -/
theorem normLapSpectrum_eq_charpoly_roots : normLapSpectrum G = G.normLapMatrix.charpoly.roots := by
  rw [G.isHermitian_normLapMatrix.roots_charpoly_eq_eigenvalues₀, normLapSpectrum_def]; simp

/-- Graph isomorphisms preserve the normalized Laplacian spectrum. -/
theorem Iso.normLapSpectrum_eq {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) : normLapSpectrum H = normLapSpectrum G :=
  (normLapSpectrum_eq_charpoly_roots H).trans
    ((congrArg Polynomial.roots e.charpoly_normLapMatrix_eq.symm).trans
      (normLapSpectrum_eq_charpoly_roots G).symm)

/-- Multiplicity of `μ : ℝ` in the normalized Laplacian spectrum of `G`. -/
noncomputable def normLapMult (μ : ℝ) : ℕ := (normLapSpectrum G).count μ

/-- Definitional expansion of `normLapMult`. -/
theorem normLapMult_def (μ : ℝ) : normLapMult G μ = (normLapSpectrum G).count μ := rfl

/-- `normLapMult G μ` equals the number of sorted eigenvalues equal to `μ`. -/
theorem normLapMult_eq_card_filter (μ : ℝ) :
    normLapMult G μ = (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i = μ).card := by
  classical
  rw [normLapMult_def, normLapSpectrum_def, Multiset.count_eq_card_filter_eq,
    Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
  congr 1; ext i; simp [eq_comm]

/-- `0 < normLapMult G μ` if and only if `μ ∈ normLapSpectrum G`. -/
theorem normLapMult_pos_iff_mem (μ : ℝ) : 0 < normLapMult G μ ↔ μ ∈ normLapSpectrum G :=
  Multiset.count_pos

/-- `normLapMult G μ` equals the multiplicity of `μ` as a root of `G.normLapMatrix.charpoly`. -/
theorem normLapMult_eq_roots_count (μ : ℝ) :
    normLapMult G μ = G.normLapMatrix.charpoly.roots.count μ :=
  normLapSpectrum_eq_charpoly_roots G ▸ rfl

/-- Graph isomorphisms preserve normalized Laplacian eigenvalue multiplicities. -/
theorem Iso.normLapMult_eq {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) (μ : ℝ) : normLapMult H μ = normLapMult G μ :=
  congrArg (Multiset.count μ) (Iso.normLapSpectrum_eq G e)

/-- On any connected finite simple graph `G`, `0` has normalized Laplacian multiplicity `1`. -/
theorem normLapMult_zero_of_connected (hconn : G.Connected) : normLapMult G 0 = 1 := by
  rw [normLapMult_eq_card_filter, G.card_filter_eigenvalues₀_normLapMatrix_eq_zero,
    ← Nat.card_eq_fintype_card, G.card_connectedComponent_eq_one_iff.mpr hconn]

/-- On a connected bipartite graph with `2 ≤ Fintype.card V`, `2` has multiplicity `1`. -/
theorem normLapMult_two_of_connected_of_isBipartite (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (hbip : G.IsBipartite) : normLapMult G 2 = 1 :=
  (normLapMult_eq_card_filter G 2).trans
    (hconn.card_filter_eigenvalues₀_normLapMatrix_eq_two_of_isBipartite hcard hbip)

/-- On a connected non-bipartite graph with `2 ≤ Fintype.card V`, `2` has multiplicity `0`. -/
theorem normLapMult_two_of_connected_of_not_isBipartite (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (hnb : ¬ G.IsBipartite) : normLapMult G 2 = 0 :=
  (normLapMult_eq_card_filter G 2).trans
    (hconn.card_filter_eigenvalues₀_normLapMatrix_eq_two_of_not_isBipartite hcard hnb)

/-- On a connected graph with `2 ≤ Fintype.card V`, the normalized Laplacian multiplicity of `2` is
`1` if `G` is bipartite and `0` otherwise. -/
theorem normLapMult_two_of_connected [Decidable G.IsBipartite] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : normLapMult G 2 = if G.IsBipartite then 1 else 0 :=
  (normLapMult_eq_card_filter G 2).trans
    (SimpleGraph.Connected.card_filter_eigenvalues₀_normLapMatrix_eq_two_eq G hconn hcard)

end SpectrumAPI

/-! ### 2. Schur Complement Characteristic Polynomial of $H^k(G)$ -/

section SchurComplement

/-- The `4 × 4` tridiagonal path block `D₀(x)` arising from the four internal subdivision vertices
along each parallel path of length `5` in `x • 1 - ℒ(H^k(G))`. -/
noncomputable def D₀ (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j then x - 1 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / 2 else 0

private lemma D₀_def (x : ℝ) : D₀ x = Matrix.of fun i j ↦
    if i = j then x - 1 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / 2 else 0 := rfl

/-- Explicit classical adjugate matrix of `D₀(x)` parameterized by `a = x - 1`. -/
noncomputable def adjD₀ (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
  ![a ^ 3 - a / 2, -(a ^ 2) / 2 + 1 / 8, a / 4, -(1 / 8 : ℝ)],
  ![-(a ^ 2) / 2 + 1 / 8, a ^ 3 - a / 4, -(a ^ 2) / 2, a / 4],
  ![a / 4, -(a ^ 2) / 2, a ^ 3 - a / 4, -(a ^ 2) / 2 + 1 / 8],
  ![-(1 / 8 : ℝ), a / 4, -(a ^ 2) / 2 + 1 / 8, a ^ 3 - a / 2]]

private lemma adjD₀_def (a : ℝ) : adjD₀ a = Matrix.of ![
  ![a ^ 3 - a / 2, -(a ^ 2) / 2 + 1 / 8, a / 4, -(1 / 8 : ℝ)],
  ![-(a ^ 2) / 2 + 1 / 8, a ^ 3 - a / 4, -(a ^ 2) / 2, a / 4],
  ![a / 4, -(a ^ 2) / 2, a ^ 3 - a / 4, -(a ^ 2) / 2 + 1 / 8],
  ![-(1 / 8 : ℝ), a / 4, -(a ^ 2) / 2 + 1 / 8, a ^ 3 - a / 2]] := rfl

/-- Adjugate identity `D₀ x * adjD₀ (x - 1) = (detPoly.eval x / 16) • 1`. -/
theorem D₀_mul_adjD₀ (x : ℝ) :
    D₀ x * adjD₀ (x - 1) = (detPoly.eval x / 16) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, D₀_def, adjD₀_def, detPoly_eval] <;> ring

/-- Explicit inverse `(detPoly.eval x / 16)⁻¹ • adjD₀ (x - 1)` of `D₀ x` when `detPoly.eval x ≠ 0`.
-/
noncomputable def invD₀ (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := (16 / detPoly.eval x) • adjD₀ (x - 1)

/-- Definitional expansion of `invD₀`. -/
theorem invD₀_def (x : ℝ) : invD₀ x = (16 / detPoly.eval x) • adjD₀ (x - 1) := rfl

/-- Right-inverse identity `D₀ x * invD₀ x = 1` whenever `detPoly.eval x ≠ 0`. -/
theorem D₀_mul_invD₀ {x : ℝ} (hdet : detPoly.eval x ≠ 0) : D₀ x * invD₀ x = 1 := by
  rw [invD₀_def, Matrix.mul_smul, D₀_mul_adjD₀, smul_smul,
    show (16 / detPoly.eval x) * (detPoly.eval x / 16) = 1 by field_simp [hdet], one_smul]

/-- Determinant of the `4 × 4` block `D₀ x`: `(D₀ x).det = detPoly.eval x / 16`. -/
theorem det_D₀ (x : ℝ) : (D₀ x).det = detPoly.eval x / 16 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [D₀_def, Matrix.of_apply, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  norm_num [detPoly_eval]; ring

/-- Reindexing equivalence separating old vertices `V` from grouped `Fin 4` path blocks
`(Fin 4 × (G.edgeSet × Fin k))`. -/
def hexVertEquiv {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HexVert G k ≃ V ⊕ (Fin 4 × (G.edgeSet × Fin k)) where
  toFun | .inl v => .inl v | .inr (e, l, t) => .inr (t, (e, l))
  invFun | .inl v => .inl v | .inr (t, (e, l)) => .inr (e, l, t)
  left_inv x := by rcases x with v | ⟨e, l, t⟩ <;> rfl
  right_inv x := by rcases x with v | ⟨t, ⟨e, l⟩⟩ <;> rfl

private lemma hexVertEquiv_symm_inl {V : Type*} (G : SimpleGraph V) (k : ℕ) (v : V) :
    (hexVertEquiv G k).symm (.inl v) = .inl v := rfl

private lemma hexVertEquiv_symm_inr {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (t : Fin 4) (e : G.edgeSet) (l : Fin k) :
    (hexVertEquiv G k).symm (.inr (t, (e, l))) = .inr (e, l, t) := rfl

private noncomputable def hexBlockA {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (x : ℝ) : Matrix V V ℝ :=
  (x - 1 + ((k : ℝ) + 1)⁻¹) • 1 - ((k : ℝ) + 1)⁻¹ • G.normLapMatrix

private noncomputable def hexBlockB {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Matrix V (Fin 4 × (G.edgeSet × Fin k)) ℝ :=
  Matrix.of fun u p ↦
    if (p.1 = 0 ∧ u = edgeSrc G p.2.1) ∨ (p.1 = 3 ∧ u = edgeTgt G p.2.1) then
      (Real.sqrt (2 * ((k : ℝ) + 1) * (G.degree u : ℝ)))⁻¹
    else 0

private lemma scalar_sub_normLap_reindex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    (k : ℕ) (x : ℝ) :
    Matrix.scalar (V ⊕ (Fin 4 × (G.edgeSet × Fin k))) x -
        (hexGraph G k).normLapMatrix.reindex (hexVertEquiv G k) (hexVertEquiv G k) =
      Matrix.fromBlocks (hexBlockA G k x) (hexBlockB G k) (hexBlockB G k)ᵀ
        (Matrix.blockDiagonal fun _ : G.edgeSet × Fin k ↦ D₀ x) := by
  have hdeg_hex := degree_pos_hexGraph_of_forall_pos G k hdeg
  have hsqrt_k : ∀ u v : V,
      Real.sqrt ((((k + 1) * G.degree u : ℕ) : ℝ) * (((k + 1) * G.degree v : ℕ) : ℝ)) =
        ((k : ℝ) + 1) * Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) := fun u v ↦ by
    rw [show (((k + 1) * G.degree u : ℕ) : ℝ) * (((k + 1) * G.degree v : ℕ) : ℝ) =
      ((k : ℝ) + 1) ^ 2 * ((G.degree u : ℝ) * (G.degree v : ℝ)) by push_cast; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsqrt_2 : ∀ u : V, Real.sqrt ((((k + 1) * G.degree u : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) =
      Real.sqrt (2 * ((k : ℝ) + 1) * (G.degree u : ℝ)) := fun u ↦ by push_cast; ring_nf
  ext (u | ⟨t₁, ⟨e₁, l₁⟩⟩) (v | ⟨t₂, ⟨e₂, l₂⟩⟩) <;>
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      hexVertEquiv_symm_inl, hexVertEquiv_symm_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, hexBlockA,
      hexBlockB, Matrix.transpose_apply, Matrix.blockDiagonal_apply, D₀_def, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
  · by_cases huv : u = v
    · subst huv; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one,
        (hexGraph G k).normLapMatrix_apply_self_of_degree_pos (hdeg_hex (.inl u)),
        G.normLapMatrix_apply_self_of_degree_pos (hdeg u)]; ring
    · rw [Matrix.diagonal_apply_ne _ (by simp [huv]), Matrix.one_apply_ne huv, mul_zero, zero_sub]
      by_cases hadj : G.Adj u v
      · rw [(hexGraph G k).normLapMatrix_apply_of_adj ((hexGraph_adj_inl_inl G k u v).mpr hadj),
          G.normLapMatrix_apply_of_adj hadj, degree_hexGraph_inl, degree_hexGraph_inl, hsqrt_k,
          mul_inv]; ring
      · rw [(hexGraph G k).normLapMatrix_apply_of_ne_not_adj (by simp [huv]) (by simpa using hadj),
          G.normLapMatrix_apply_of_ne_not_adj huv hadj]; ring
  · rw [Matrix.diagonal_apply_ne _ (by simp), zero_sub]
    by_cases hcond : (t₂ = 0 ∧ u = edgeSrc G e₂) ∨ (t₂ = 3 ∧ u = edgeTgt G e₂)
    · rw [(hexGraph G k).normLapMatrix_apply_of_adj
        ((hexGraph_adj_inl_inr G k u e₂ l₂ t₂).mpr hcond), degree_hexGraph_inl,
        degree_hexGraph_inr, hsqrt_2, neg_neg, ite_eq_left hcond]
    · rw [(hexGraph G k).normLapMatrix_apply_of_ne_not_adj (by simp) (by simpa using hcond),
        neg_zero, ite_eq_right hcond]
  · rw [Matrix.diagonal_apply_ne _ (by simp), zero_sub]
    by_cases hcond : (t₁ = 0 ∧ v = edgeSrc G e₁) ∨ (t₁ = 3 ∧ v = edgeTgt G e₁)
    · rw [(hexGraph G k).normLapMatrix_apply_of_adj
        ((hexGraph_adj_inr_inl G k e₁ l₁ t₁ v).mpr hcond), degree_hexGraph_inr,
        degree_hexGraph_inl, mul_comm, hsqrt_2, neg_neg, ite_eq_left hcond]
    · rw [(hexGraph G k).normLapMatrix_apply_of_ne_not_adj (by simp) (by simpa using hcond),
        neg_zero, ite_eq_right hcond]
  · by_cases hp : (e₁, l₁) = (e₂, l₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; rw [ite_eq_left rfl]
      by_cases ht : t₁ = t₂
      · subst ht; rw [Matrix.diagonal_apply_eq,
          (hexGraph G k).normLapMatrix_apply_self_of_degree_pos (hdeg_hex _), ite_eq_left rfl]
      · rw [Matrix.diagonal_apply_ne _ (by simp [ht]), zero_sub, ite_eq_right ht]
        by_cases hadjt : t₁.1 + 1 = t₂.1 ∨ t₂.1 + 1 = t₁.1
        · rw [(hexGraph G k).normLapMatrix_apply_of_adj
            ((hexGraph_adj_inr_inr G k e₁ e₁ l₁ l₁ t₁ t₂).mpr ⟨rfl, rfl, hadjt⟩),
            degree_hexGraph_inr, degree_hexGraph_inr, ite_eq_left hadjt,
            show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num
        · rw [(hexGraph G k).normLapMatrix_apply_of_ne_not_adj (by simp [ht])
            (mt (hexGraph_adj_inr_inr G k e₁ e₁ l₁ l₁ t₁ t₂).mp (by simp [hadjt])),
            neg_zero, ite_eq_right hadjt]
    · rw [Matrix.diagonal_apply_ne _ (fun h ↦ by
          have h2 := Sum.inr.inj h
          exact hp (Prod.ext (congrArg (·.2.1) h2) (congrArg (·.2.2) h2))),
        zero_sub, (hexGraph G k).normLapMatrix_apply_of_ne_not_adj (fun h ↦ by
          simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact hp (Prod.ext h.1 h.2.1))
          (mt (hexGraph_adj_inr_inr G k e₁ e₂ l₁ l₂ t₁ t₂).mp fun h ↦ hp (Prod.ext h.1 h.2.1)),
        neg_zero, ite_eq_right hp]

private lemma invD₀_diag_val {x : ℝ} (hdet : detPoly.eval x ≠ 0) :
    invD₀ x 0 0 = 2 * (8 * x ^ 3 - 24 * x ^ 2 + 20 * x - 4) / detPoly.eval x ∧
      invD₀ x 3 3 = 2 * (8 * x ^ 3 - 24 * x ^ 2 + 20 * x - 4) / detPoly.eval x ∧
      invD₀ x 0 3 = -2 / detPoly.eval x ∧ invD₀ x 3 0 = -2 / detPoly.eval x := by
  have h00 : adjD₀ (x - 1) 0 0 = (x - 1) ^ 3 - (x - 1) / 2 := rfl
  have h33 : adjD₀ (x - 1) 3 3 = (x - 1) ^ 3 - (x - 1) / 2 := rfl
  have h03 : adjD₀ (x - 1) 0 3 = -(1 / 8 : ℝ) := rfl
  have h30 : adjD₀ (x - 1) 3 0 = -(1 / 8 : ℝ) := rfl
  simp only [invD₀_def, Matrix.smul_apply, smul_eq_mul, h00, h33, h03, h30]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hdet] <;> ring

private lemma count_inc_edges_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∑ e : G.edgeSet, (if u = edgeSrc G e ∨ u = edgeTgt G e then (1 : ℝ) else 0) =
      (G.degree u : ℝ) := by
  classical
  let A := Finset.univ.filter fun e : G.edgeSet ↦ edgeSrc G e = u
  let B := Finset.univ.filter fun e : G.edgeSet ↦ edgeTgt G e = u
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun e heA heB ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at heA heB
    exact edgeSrc_ne_edgeTgt G e (heA.trans heB.symm)
  rw [show (∑ e : G.edgeSet, if u = edgeSrc G e ∨ u = edgeTgt G e then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun e : G.edgeSet ↦ u = edgeSrc G e ∨ u = edgeTgt G e).card : ℝ) by
      rw [Finset.card_filter, Nat.cast_sum]; simp,
    show (Finset.univ.filter fun e : G.edgeSet ↦ u = edgeSrc G e ∨ u = edgeTgt G e) = A ∪ B by
      ext e; simp [A, B, eq_comm], Finset.card_union_of_disjoint hdisj]
  norm_cast
  rw [show A.card = Fintype.card {e : G.edgeSet // edgeSrc G e = u} from
      (Fintype.card_subtype _).symm,
    show B.card = Fintype.card {e : G.edgeSet // edgeTgt G e = u} from
      (Fintype.card_subtype _).symm,
    ← Fintype.card_sum, Fintype.card_congr (srcOrTgtEdgeEquivNeighbor G u),
    SimpleGraph.card_neighborSet_eq_degree]

private noncomputable def hexBEntry {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (u : V) (t : Fin 4) (e : G.edgeSet) : ℝ :=
  if (t = 0 ∧ u = edgeSrc G e) ∨ (t = 3 ∧ u = edgeTgt G e) then
    (Real.sqrt (2 * ((k : ℝ) + 1) * (G.degree u : ℝ)))⁻¹
  else 0

private lemma hexB_invD_Bt_entry {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (x : ℝ) (u v : V) :
    (hexBlockB G k * Matrix.blockDiagonal (fun _ : G.edgeSet × Fin k ↦ invD₀ x) *
        (hexBlockB G k)ᵀ) u v =
      (k : ℝ) * ∑ e : G.edgeSet, ∑ t₁ : Fin 4, ∑ t₂ : Fin 4,
        hexBEntry G k u t₁ e * invD₀ x t₁ t₂ * hexBEntry G k v t₂ e := by
  let invD := Matrix.blockDiagonal (fun _ : G.edgeSet × Fin k ↦ invD₀ x)
  have hleft : ∀ w (t₂ : Fin 4) (e : G.edgeSet) (l : Fin k), (hexBlockB G k * invD) w (t₂, (e, l)) =
      ∑ t₁ : Fin 4, hexBEntry G k w t₁ e * invD₀ x t₁ t₂ := fun w t₂ e l ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Fintype.sum_eq_single (e, l) (fun _ h ↦ by
      simp [invD, Matrix.blockDiagonal_apply_ne _ _ _ h])]
    simp [invD, hexBlockB, hexBEntry]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, show
    (∑ p : G.edgeSet × Fin k, ∑ t₂ : Fin 4,
      (hexBlockB G k * invD) u (t₂, p) * (hexBlockB G k)ᵀ (t₂, p) v) =
    ∑ p : G.edgeSet × Fin k, ∑ t₁ : Fin 4, ∑ t₂ : Fin 4,
      hexBEntry G k u t₁ p.1 * invD₀ x t₁ t₂ * hexBEntry G k v t₂ p.1 from
    Finset.sum_congr rfl fun ⟨e, l⟩ _ ↦ by
      simp_rw [hleft, Matrix.transpose_apply, hexBlockB, hexBEntry, Finset.sum_mul]
      exact Finset.sum_comm,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

private lemma hexB_invD_Bt_self {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (k : ℕ) {x : ℝ}
    (hdet : detPoly.eval x ≠ 0) (u : V) :
    (hexBlockB G k * Matrix.blockDiagonal (fun _ : G.edgeSet × Fin k ↦ invD₀ x) *
        (hexBlockB G k)ᵀ) u u =
      (k : ℝ) * (8 * x ^ 3 - 24 * x ^ 2 + 20 * x - 4) / (((k : ℝ) + 1) * detPoly.eval x) := by
  rw [hexB_invD_Bt_entry]; obtain ⟨h00, h33, _, _⟩ := invD₀_diag_val hdet
  have hdu : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg u).ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hsq : (Real.sqrt (2 * ((k : ℝ) + 1) * (G.degree u : ℝ)))⁻¹ *
      (Real.sqrt (2 * ((k : ℝ) + 1) * (G.degree u : ℝ)))⁻¹ =
      (2 * ((k : ℝ) + 1) * (G.degree u : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hterm : ∀ e : G.edgeSet, (∑ t₁ : Fin 4, ∑ t₂ : Fin 4,
        hexBEntry G k u t₁ e * invD₀ x t₁ t₂ * hexBEntry G k u t₂ e) =
        (if u = edgeSrc G e ∨ u = edgeTgt G e then (1 : ℝ) else 0) *
          ((8 * x ^ 3 - 24 * x ^ 2 + 20 * x - 4) /
            (((k : ℝ) + 1) * (G.degree u : ℝ) * detPoly.eval x)) := fun e ↦ by
    have hne := edgeSrc_ne_edgeTgt G e
    by_cases hs : u = edgeSrc G e <;> by_cases ht : u = edgeTgt G e
    · exact absurd (hs.symm.trans ht) hne
    · rw [ite_eq_left (Or.inl hs), one_mul]; simp only [Fin.sum_univ_four, hexBEntry, hs, hne,
        true_and, false_and, or_false, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_mul,
        add_zero, h00]; rw [mul_right_comm, hsq]; field_simp [hk1, hdu, hdet]
    · rw [ite_eq_left (Or.inr ht), one_mul]; simp only [Fin.sum_univ_four, hexBEntry, ht,
        hne.symm, true_and, false_and, false_or, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero,
        zero_mul, add_zero, zero_add, h33]; rw [mul_right_comm, hsq]; field_simp [hk1, hdu, hdet]
    · simp [hexBEntry, hs, ht]
  simp_rw [hterm, ← Finset.sum_mul, count_inc_edges_eq_degree]; field_simp [hk1, hdu, hdet]

private lemma hexBEntry_mul_ne {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) {u v : V} (huv : u ≠ v) (e : G.edgeSet) (x : ℝ)
    (he : ¬ ((edgeSrc G e = u ∧ edgeTgt G e = v) ∨ (edgeSrc G e = v ∧ edgeTgt G e = u))) :
    (∑ t₁ : Fin 4, ∑ t₂ : Fin 4,
      hexBEntry G k u t₁ e * invD₀ x t₁ t₂ * hexBEntry G k v t₂ e) = 0 :=
  Finset.sum_eq_zero fun t₁ _ ↦ Finset.sum_eq_zero fun t₂ _ ↦ by
    by_cases hu : (t₁ = 0 ∧ u = edgeSrc G e) ∨ (t₁ = 3 ∧ u = edgeTgt G e)
    · by_cases hv : (t₂ = 0 ∧ v = edgeSrc G e) ∨ (t₂ = 3 ∧ v = edgeTgt G e)
      · exfalso; apply he
        rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          first | exact absurd rfl huv | simp
      · simp [hexBEntry, hv]
    · simp [hexBEntry, hu]

private lemma hexB_invD_Bt_ne {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (k : ℕ) {x : ℝ}
    (hdet : detPoly.eval x ≠ 0) {u v : V} (huv : u ≠ v) :
    (hexBlockB G k * Matrix.blockDiagonal (fun _ : G.edgeSet × Fin k ↦ invD₀ x) *
        (hexBlockB G k)ᵀ) u v =
      ((k : ℝ) / (((k : ℝ) + 1) * detPoly.eval x)) * G.normLapMatrix u v := by
  rw [hexB_invD_Bt_entry]; obtain ⟨_, _, h03, h30⟩ := invD₀_diag_val hdet
  by_cases hadj : G.Adj u v
  · let e₀ : G.edgeSet := edgeOfAdj G hadj
    rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ hexBEntry_mul_ne G k huv e x fun h ↦ hne <|
      Subtype.ext (by rw [val_edgeOfAdj, ← mk_edgeSrc_edgeTgt G e, Sym2.eq_iff]; exact h))
      (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
    have hsqrt : Real.sqrt (2 * ((k : ℝ) + 1) * (G.degree u : ℝ)) *
        Real.sqrt (2 * ((k : ℝ) + 1) * (G.degree v : ℝ)) =
        2 * ((k : ℝ) + 1) * Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity),
        show (2 * ((k : ℝ) + 1) * (G.degree u : ℝ)) * (2 * ((k : ℝ) + 1) * (G.degree v : ℝ)) =
          (2 * ((k : ℝ) + 1)) ^ 2 * ((G.degree u : ℝ) * (G.degree v : ℝ)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq : Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) ≠ 0 := by
      have := hdeg u; have := hdeg v; positivity
    have hedge : ∀ (e : G.edgeSet), edgeSrc G e ≠ edgeTgt G e →
        ((edgeSrc G e = u ∧ edgeTgt G e = v) ∨ (edgeSrc G e = v ∧ edgeTgt G e = u)) →
        (∑ t₁ : Fin 4, ∑ t₂ : Fin 4, hexBEntry G k u t₁ e * invD₀ x t₁ t₂ * hexBEntry G k v t₂ e) =
          -(Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)))⁻¹ /
            (((k : ℝ) + 1) * detPoly.eval x) := fun e hne_e he_st ↦ by
      rcases he_st with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
        [have hu := hs.symm; have hu := ht.symm] <;> [have hv := ht.symm; have hv := hs.symm] <;>
      · simp only [Fin.sum_univ_four, hexBEntry, hu, hv, hne_e, hne_e.symm, Fin.isValue,
          Fin.reduceEq, true_and, false_and, and_true, or_self, or_false, false_or, ↓reduceIte,
          mul_zero, zero_mul, add_zero, h03, h30]
        rw [mul_right_comm, ← mul_inv, hsqrt]
        field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), hdet, hsq]; ring
    rw [hedge e₀ (edgeSrc_ne_edgeTgt G e₀) (edgeSrc_tgt_of_adj G hadj),
      G.normLapMatrix_apply_of_adj hadj]; ring
  · rw [G.normLapMatrix_apply_of_ne_not_adj huv hadj, mul_zero]
    simp_rw [fun e ↦ hexBEntry_mul_ne G k huv e x fun h ↦ hadj <| by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact adj_edgeSrc_edgeTgt G e
      · exact (adj_edgeSrc_edgeTgt G e).symm, Finset.sum_const_zero, mul_zero]

private lemma schur_complement_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (k : ℕ) {x : ℝ}
    (hdet : detPoly.eval x ≠ 0) :
    hexBlockA G k x - hexBlockB G k * Matrix.blockDiagonal (fun _ : G.edgeSet × Fin k ↦ invD₀ x) *
          (hexBlockB G k)ᵀ =
      ((phiPoly k).eval x / (((k : ℝ) + 1) * detPoly.eval x)) • (1 : Matrix V V ℝ) -
        ((detPoly.eval x + (k : ℝ)) / (((k : ℝ) + 1) * detPoly.eval x)) • G.normLapMatrix := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hdiag := congrArg (Polynomial.eval x) (schur_diag_poly_eq k)
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at hdiag
  ext u v; simp only [hexBlockA, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; rw [hexB_invD_Bt_self G hdeg k hdet u, Matrix.one_apply_eq, mul_one,
      G.normLapMatrix_apply_self_of_degree_pos (hdeg u)]; field_simp [hk1, hdet]; linarith [hdiag]
  · rw [hexB_invD_Bt_ne G hdeg k hdet huv, Matrix.one_apply_ne huv, mul_zero, zero_sub]
    field_simp [hk1, hdet]; ring

private lemma det_linear_normLap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c₁ c₂ : ℝ) :
    (c₁ • (1 : Matrix V V ℝ) - c₂ • G.normLapMatrix).det =
      ∏ i : Fin (Fintype.card V), (c₁ - c₂ * G.isHermitian_normLapMatrix.eigenvalues₀ i) := by
  let hH := G.isHermitian_normLapMatrix; let U : Matrix V V ℝ := hH.eigenvectorUnitary
  have hspec : G.normLapMatrix = U * Matrix.diagonal hH.eigenvalues * star U := by
    simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def, U] using
      hH.spectral_theorem
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  rw [show c₁ • (1 : Matrix V V ℝ) - c₂ • G.normLapMatrix =
        U * Matrix.diagonal (fun v ↦ c₁ - c₂ * hH.eigenvalues v) * star U by
      rw [show c₁ • (1 : Matrix V V ℝ) = U * Matrix.diagonal (fun _ ↦ c₁) * star U from by
          rw [show Matrix.diagonal (fun _ : V ↦ c₁) = c₁ • (1 : Matrix V V ℝ) from by
              ext i j; by_cases h : i = j <;> simp [h],
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1],
        show c₂ • G.normLapMatrix =
            U * Matrix.diagonal (fun v ↦ c₂ * hH.eigenvalues v) * star U from by
          nth_rw 1 [hspec]; rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl,
        ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub],
    Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    show U.det * (star U).det = 1 by rw [← Matrix.det_mul, hU1, Matrix.det_one],
    one_mul, Matrix.det_diagonal]
  exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
    (fun i ↦ c₁ - c₂ * hH.eigenvalues₀ i) (fun v ↦ c₁ - c₂ * hH.eigenvalues v)
    fun i ↦ by rw [hH.eigenvalues_apply_equivOfCardEq]).symm

/-- Exact polynomial identity linking `(hexGraph G k).normLapMatrix.charpoly` with the fiber
product over the eigenvalues of `G.normLapMatrix`:
`(q5Poly * q3Poly) ^ |V| * (hexGraph G k).normLapMatrix.charpoly =
  (q5Poly * q3Poly) ^ (k * |E(G)|) * ∏ i, fiberPoly k (eigenvalues₀ i)`. -/
theorem charpoly_hexGraph_mul {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (k : ℕ) :
    (q5Poly * q3Poly) ^ Fintype.card V * (hexGraph G k).normLapMatrix.charpoly =
      (q5Poly * q3Poly) ^ (k * G.edgeFinset.card) *
        ∏ i : Fin (Fintype.card V), fiberPoly k (G.isHermitian_normLapMatrix.eigenvalues₀ i) := by
  classical
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_univ.sdiff
    (Polynomial.finite_setOfPred_isRoot (mul_ne_zero q5Poly_ne_zero q3Poly_ne_zero))).mono
      fun x hx ↦ ?_)
  have hq_prod : q5Poly.eval x * q3Poly.eval x ≠ 0 := by simpa [Polynomial.eval_mul] using hx.2
  have hdet : detPoly.eval x ≠ 0 := by
    rw [detPoly_eq]; simp only [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hq_prod))
      (right_ne_zero_of_mul hq_prod)
  have hq_eq : q5Poly.eval x * q3Poly.eval x = detPoly.eval x / 16 := by
    rw [detPoly_eq]; simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
  let D := Matrix.blockDiagonal fun _ : G.edgeSet × Fin k ↦ D₀ x
  let invD := Matrix.blockDiagonal fun _ : G.edgeSet × Fin k ↦ invD₀ x
  have hDinv : D * invD = 1 := by
    rw [← Matrix.blockDiagonal_mul]; simp only [D₀_mul_invD₀ hdet]; exact Matrix.blockDiagonal_one
  let _ : Invertible D := invertibleOfRightInverse D invD hDinv
  have hchar : (hexGraph G k).normLapMatrix.charpoly.eval x =
      D.det * (hexBlockA G k x - hexBlockB G k * invD * (hexBlockB G k)ᵀ).det := by
    rw [← Matrix.charpoly_reindex (hexVertEquiv G k), Matrix.eval_charpoly,
      scalar_sub_normLap_reindex G hdeg k x, Matrix.det_fromBlocks₂₂,
      show ⅟D = invD by
        rw [← Matrix.mul_one (⅟D), ← hDinv, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]]
  have hD_det : D.det = (q5Poly.eval x * q3Poly.eval x) ^ (k * G.edgeFinset.card) := by
    rw [Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, G.card_edgeSet, det_D₀, ← hq_eq, mul_comm G.edgeFinset.card k]
  have hS_det := congrArg Matrix.det (schur_complement_eq G hdeg k hdet)
  rw [det_linear_normLap] at hS_det
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod,
    hchar, hD_det]
  rw [mul_left_comm]; congr 1
  rw [show (q5Poly.eval x * q3Poly.eval x) ^ Fintype.card V =
        ∏ _i : Fin (Fintype.card V), (q5Poly.eval x * q3Poly.eval x) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
    show (invD : Matrix (Fin 4 × G.edgeSet × Fin k) _ ℝ) =
      Matrix.blockDiagonal fun _ ↦ invD₀ x from rfl,
    hS_det, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hq_eq, fiberPoly_eval]; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), hdet]

end SchurComplement

/-! ### 3. Exact Characteristic-Polynomial Factorizations and Multiset Spectra -/

section FactorizationsAndMultisets

private lemma r0Poly_ne_zero (k : ℕ) : r0Poly k ≠ 0 :=
  r0Poly_eq_prod k ▸ mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)

private lemma r2Poly_ne_zero (k : ℕ) : r2Poly k ≠ 0 :=
  r2Poly_eq_prod k ▸ mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)

private lemma prod_fiberPoly_split {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    (∏ i : Fin (Fintype.card V), fiberPoly k (G.isHermitian_normLapMatrix.eigenvalues₀ i)) =
      fiberPoly k 0 ^ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
          G.isHermitian_normLapMatrix.eigenvalues₀ i = 0).card *
        fiberPoly k 2 ^ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
          G.isHermitian_normLapMatrix.eigenvalues₀ i = 2).card *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
            G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0 ∧
            G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 2),
          fiberPoly k (G.isHermitian_normLapMatrix.eigenvalues₀ i) := by
  classical
  let s := G.isHermitian_normLapMatrix.eigenvalues₀
  have h02 : (Finset.univ.filter fun i ↦ s i ≠ 0).filter (fun i ↦ s i = 2) =
      Finset.univ.filter fun i ↦ s i = 2 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨by linarith, h⟩⟩
  have hpow : ∀ c (F : Finset (Fin (Fintype.card V))),
      (∀ i ∈ F, s i = c) → ∏ i ∈ F, fiberPoly k (s i) = fiberPoly k c ^ F.card := fun c F hF ↦ by
    rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun i hi ↦ by rw [hF i hi]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ s i = 0),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun i ↦ ¬ s i = 0)
      (fun i ↦ s i = 2),
    h02, Finset.filter_filter, hpow 0 _ (fun i hi ↦ (Finset.mem_filter.mp hi).2),
    hpow 2 _ (fun i hi ↦ (Finset.mem_filter.mp hi).2), mul_assoc]

private lemma card_filter_zero_normLap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      G.isHermitian_normLapMatrix.eigenvalues₀ i = 0).card = 1 := by
  rw [← normLapMult_eq_card_filter, normLapMult_zero_of_connected G hconn]

/-- Exact characteristic-polynomial factorization of `(hexGraph G k).normLapMatrix` for a
connected nontrivial bipartite graph `G` and `1 ≤ k`. -/
theorem charpoly_hexGraph_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hbip : G.IsBipartite) {k : ℕ} (hk : 1 ≤ k) :
    (hexGraph G k).normLapMatrix.charpoly =
      X * (X - C 2) * r0Poly k * r2Poly k *
        (q5Poly * q3Poly) ^ (k * G.edgeFinset.card + 1 - Fintype.card V) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
            G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0 ∧
            G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 2),
          fiberPoly k (G.isHermitian_normLapMatrix.eigenvalues₀ i) := by
  have h2 : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      G.isHermitian_normLapMatrix.eigenvalues₀ i = 2).card = 1 :=
    (normLapMult_eq_card_filter G 2).symm.trans
      (normLapMult_two_of_connected_of_isBipartite G hconn Fintype.one_lt_card hbip)
  have hexp : Fintype.card V + (k * G.edgeFinset.card + 1 - Fintype.card V) =
      k * G.edgeFinset.card + 1 := by
    have := hconn.card_sub_one_le_card_edgeFinset; have := Fintype.card_pos (α := V)
    have := Nat.le_mul_of_pos_left G.edgeFinset.card hk; omega
  have hmul := charpoly_hexGraph_mul G (fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v) k
  rw [prod_fiberPoly_split G k, card_filter_zero_normLap G hconn, h2, pow_one, pow_one,
    fiberPoly_zero, fiberPoly_two] at hmul
  refine mul_left_cancel₀
    (pow_ne_zero (Fintype.card V) (mul_ne_zero q5Poly_ne_zero q3Poly_ne_zero)) ?_
  calc (q5Poly * q3Poly) ^ Fintype.card V * (hexGraph G k).normLapMatrix.charpoly
      = (q5Poly * q3Poly) ^ (k * G.edgeFinset.card + 1) *
          (X * (X - C 2) * r0Poly k * r2Poly k * ∏ i ∈ _, _) := by rw [hmul, pow_succ]; ring
    _ = _ := by nth_rw 1 [← hexp]; rw [pow_add]; ring

/-- Exact characteristic-polynomial factorization of `(hexGraph G k).normLapMatrix` for a
connected nontrivial non-bipartite graph `G` and `1 ≤ k`. -/
theorem charpoly_hexGraph_of_not_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hnb : ¬ G.IsBipartite) {k : ℕ} (hk : 1 ≤ k) :
    (hexGraph G k).normLapMatrix.charpoly =
      X * r0Poly k * q5Poly ^ (k * G.edgeFinset.card + 1 - Fintype.card V) *
        q3Poly ^ (k * G.edgeFinset.card - Fintype.card V) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
            G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0 ∧
            G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 2),
          fiberPoly k (G.isHermitian_normLapMatrix.eigenvalues₀ i) := by
  have h2 : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      G.isHermitian_normLapMatrix.eigenvalues₀ i = 2).card = 0 :=
    (normLapMult_eq_card_filter G 2).symm.trans
      (normLapMult_two_of_connected_of_not_isBipartite G hconn Fintype.one_lt_card hnb)
  have hexp : Fintype.card V + (k * G.edgeFinset.card - Fintype.card V) =
      k * G.edgeFinset.card := by
    have := hconn.card_le_card_edgeFinset_of_not_isBipartite hnb
    have := Nat.le_mul_of_pos_left G.edgeFinset.card hk; omega
  have hmul := charpoly_hexGraph_mul G (fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v) k
  rw [prod_fiberPoly_split G k, card_filter_zero_normLap G hconn, h2, pow_one, pow_zero, mul_one,
    fiberPoly_zero] at hmul
  refine mul_left_cancel₀
    (pow_ne_zero (Fintype.card V) (mul_ne_zero q5Poly_ne_zero q3Poly_ne_zero)) ?_
  calc (q5Poly * q3Poly) ^ Fintype.card V * (hexGraph G k).normLapMatrix.charpoly
      = (q5Poly * q3Poly) ^ (Fintype.card V + (k * G.edgeFinset.card - Fintype.card V)) *
          (X * r0Poly k * q5Poly * ∏ i ∈ _, _) := by rw [hmul, hexp]
    _ = _ := by rw [← show k * G.edgeFinset.card - Fintype.card V + 1 =
        k * G.edgeFinset.card + 1 - Fintype.card V by omega,
        pow_succ q5Poly (k * G.edgeFinset.card - Fintype.card V), pow_add, mul_pow]; ring

private lemma roots_sub_mul_sub (a b : ℝ) : ((X - C a) * (X - C b)).roots = {a, b} := by
  rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

/-- Root multiset of `q5Poly`. -/
theorem roots_q5Poly : q5Poly.roots = {(5 - Real.sqrt 5) / 4, (5 + Real.sqrt 5) / 4} := by
  rw [q5Poly_eq_prod, roots_sub_mul_sub]

/-- Root multiset of `q3Poly`. -/
theorem roots_q3Poly : q3Poly.roots = {(3 - Real.sqrt 5) / 4, (3 + Real.sqrt 5) / 4} := by
  rw [q3Poly_eq_prod, roots_sub_mul_sub]

/-- Root multiset of `r0Poly k`. -/
theorem roots_r0Poly (k : ℕ) :
    (r0Poly k).roots =
      {(5 * (k : ℝ) + 3 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4),
        (5 * (k : ℝ) + 3 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)} := by
  rw [r0Poly_eq_prod, roots_sub_mul_sub]

/-- Root multiset of `r2Poly k`. -/
theorem roots_r2Poly (k : ℕ) :
    (r2Poly k).roots =
      {(3 * (k : ℝ) + 5 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4),
        (3 * (k : ℝ) + 5 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)} := by
  rw [r2Poly_eq_prod, roots_sub_mul_sub]

/-- Root multiset of `r0Poly 1` (`{1 / 2, 3 / 2}`). -/
theorem roots_r0Poly_one : (r0Poly 1).roots = {1 / 2, 3 / 2} := by
  rw [r0Poly_one_eq, roots_sub_mul_sub]

/-- Root multiset of `r2Poly 1` (`{1 / 2, 3 / 2}`). -/
theorem roots_r2Poly_one : (r2Poly 1).roots = {1 / 2, 3 / 2} := by
  rw [r2Poly_one_eq, roots_sub_mul_sub]

/-- Root multiset decomposition of `fiberPoly 1 σ`. -/
theorem roots_fiberPoly_one (σ : ℝ) :
    (fiberPoly 1 σ).roots = {1 / 2, 3 / 2} + (fiberCubic σ).roots := by
  rw [fiberPoly_one_eq, Polynomial.roots_mul
    (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
      (monic_fiberCubic σ).ne_zero), roots_sub_mul_sub]

private lemma bind_filter_eigenvalues_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → Multiset ℝ) :
    ((Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0 ∧
        G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 2).val.bind
          fun i ↦ f (G.isHermitian_normLapMatrix.eigenvalues₀ i)) =
      ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind f := by
  classical
  rw [normLapSpectrum_def, Multiset.filter_map, Multiset.bind_map, ← Finset.filter_val]; rfl

private lemma bind_add_const {α β : Type*} (m : Multiset α) (c : Multiset β) (g : α → Multiset β) :
    m.bind (fun a ↦ c + g a) = m.card • c + m.bind g := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.cons_bind, Multiset.card_cons, add_nsmul, one_nsmul, ih]; abel

private lemma prod_filter_fiberPoly_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
      G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0 ∧
      G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 2),
      fiberPoly k (G.isHermitian_normLapMatrix.eigenvalues₀ i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (monic_fiberPoly k _).ne_zero

/-- Normalized Laplacian multiset spectrum of `hexGraph G k` for a connected nontrivial bipartite
graph `G` (`1 ≤ k`). -/
theorem normLapSpectrum_hexGraph_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hbip : G.IsBipartite) {k : ℕ} (hk : 1 ≤ k) :
    normLapSpectrum (hexGraph G k) =
      {0, 2} + (r0Poly k).roots + (r2Poly k).roots +
        (k * G.edgeFinset.card + 1 - Fintype.card V) • q5Poly.roots +
        (k * G.edgeFinset.card + 1 - Fintype.card V) • q3Poly.roots +
        ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
          fun σ ↦ (fiberPoly k σ).roots := by
  classical
  have hP0 := prod_filter_fiberPoly_ne_zero G k
  have hX0 := Polynomial.X_ne_zero (R := ℝ); have hX2 := Polynomial.X_sub_C_ne_zero (2 : ℝ)
  have hq53 := pow_ne_zero (k * G.edgeFinset.card + 1 - Fintype.card V)
    (mul_ne_zero q5Poly_ne_zero q3Poly_ne_zero)
  have hr0 := r0Poly_ne_zero k; have hr2 := r2Poly_ne_zero k
  rw [normLapSpectrum_eq_charpoly_roots, charpoly_hexGraph_of_isBipartite G hconn hbip hk,
    Polynomial.roots_mul (by positivity), Polynomial.roots_mul (by positivity),
    Polynomial.roots_mul (by positivity), Polynomial.roots_mul (by positivity),
    Polynomial.roots_mul (mul_ne_zero hX0 hX2), Polynomial.roots_X, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_mul (mul_ne_zero q5Poly_ne_zero q3Poly_ne_zero),
    smul_add, Polynomial.roots_prod _ _ hP0,
    bind_filter_eigenvalues_eq G (fun σ ↦ (fiberPoly k σ).roots),
    show ({0} : Multiset ℝ) + {2} = {0, 2} from rfl]; abel

/-- Normalized Laplacian multiset spectrum of `hexGraph G k` for a connected nontrivial
non-bipartite graph `G` (`1 ≤ k`). -/
theorem normLapSpectrum_hexGraph_of_not_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hnb : ¬ G.IsBipartite) {k : ℕ} (hk : 1 ≤ k) :
    normLapSpectrum (hexGraph G k) =
      {0} + (r0Poly k).roots +
        (k * G.edgeFinset.card + 1 - Fintype.card V) • q5Poly.roots +
        (k * G.edgeFinset.card - Fintype.card V) • q3Poly.roots +
        ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
          fun σ ↦ (fiberPoly k σ).roots := by
  classical
  have hP0 := prod_filter_fiberPoly_ne_zero G k; have hX0 := Polynomial.X_ne_zero (R := ℝ)
  have hr0 := r0Poly_ne_zero k
  have hq5p := pow_ne_zero (k * G.edgeFinset.card + 1 - Fintype.card V) q5Poly_ne_zero
  have hq3p := pow_ne_zero (k * G.edgeFinset.card - Fintype.card V) q3Poly_ne_zero
  rw [normLapSpectrum_eq_charpoly_roots, charpoly_hexGraph_of_not_isBipartite G hconn hnb hk,
    Polynomial.roots_mul (by positivity), Polynomial.roots_mul (by positivity),
    Polynomial.roots_mul (by positivity), Polynomial.roots_mul (mul_ne_zero hX0 hr0),
    Polynomial.roots_X, Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_prod _ _ hP0,
    bind_filter_eigenvalues_eq G (fun σ ↦ (fiberPoly k σ).roots)]

/-- Unified normalized Laplacian multiset spectrum of `hexGraph G k` (`1 ≤ k`). -/
theorem normLapSpectrum_hexGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Decidable G.IsBipartite] (hconn : G.Connected) [Nontrivial V]
    {k : ℕ} (hk : 1 ≤ k) :
    normLapSpectrum (hexGraph G k) =
      if G.IsBipartite then
        {0, 2} + (r0Poly k).roots + (r2Poly k).roots +
          (k * G.edgeFinset.card + 1 - Fintype.card V) • q5Poly.roots +
          (k * G.edgeFinset.card + 1 - Fintype.card V) • q3Poly.roots +
          ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
            fun σ ↦ (fiberPoly k σ).roots
      else
        {0} + (r0Poly k).roots +
          (k * G.edgeFinset.card + 1 - Fintype.card V) • q5Poly.roots +
          (k * G.edgeFinset.card - Fintype.card V) • q3Poly.roots +
          ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
            fun σ ↦ (fiberPoly k σ).roots := by
  by_cases hb : G.IsBipartite <;>
    simp [hb, normLapSpectrum_hexGraph_of_isBipartite, normLapSpectrum_hexGraph_of_not_isBipartite,
      hconn, hk]

private lemma card_filter_ne_zero_ne_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).card + 1 + normLapMult G 2 =
      Fintype.card V := by
  classical
  have hcomp : (normLapSpectrum G).filter (fun σ : ℝ ↦ ¬ (σ ≠ 0 ∧ σ ≠ 2)) =
      (normLapSpectrum G).filter (0 = ·) + (normLapSpectrum G).filter (2 = ·) := by
    ext x; by_cases h0 : x = 0 <;> [subst h0; by_cases h2 : x = 2] <;> simp_all [eq_comm]
  have hc0 : ((normLapSpectrum G).filter (0 = ·)).card = 1 := by
    rw [← Multiset.count_eq_card_filter_eq, ← normLapMult_def,
      normLapMult_zero_of_connected G hconn]
  have htot := congrArg Multiset.card
    (Multiset.filter_add_not (fun σ : ℝ ↦ σ ≠ 0 ∧ σ ≠ 2) (normLapSpectrum G))
  rw [Multiset.card_add, hcomp, Multiset.card_add, hc0, ← Multiset.count_eq_card_filter_eq,
    ← normLapMult_def, card_normLapSpectrum] at htot; omega

/-- Normalized Laplacian multiset spectrum of `hexagonalGraph G = hexGraph G 1` for bipartite `G`.
-/
theorem normLapSpectrum_hexagonalGraph_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hbip : G.IsBipartite) :
    normLapSpectrum (hexagonalGraph G) =
      {0, 2} + Fintype.card V • ({1 / 2, 3 / 2} : Multiset ℝ) +
        (G.edgeFinset.card + 1 - Fintype.card V) • q5Poly.roots +
        (G.edgeFinset.card + 1 - Fintype.card V) • q3Poly.roots +
        ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
          fun σ ↦ (fiberCubic σ).roots := by
  classical
  have h := normLapSpectrum_hexGraph_of_isBipartite G hconn hbip (by decide : 1 ≤ 1)
  simp_rw [roots_r0Poly_one, roots_r2Poly_one, roots_fiberPoly_one, one_mul] at h
  rw [bind_add_const] at h
  have hc := card_filter_ne_zero_ne_two G hconn
  rw [normLapMult_two_of_connected_of_isBipartite G hconn Fintype.one_lt_card hbip] at hc
  rw [h, ← show ({1 / 2, 3 / 2} : Multiset ℝ) + ({1 / 2, 3 / 2} : Multiset ℝ) +
      ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).card •
        ({1 / 2, 3 / 2} : Multiset ℝ) = Fintype.card V • ({1 / 2, 3 / 2} : Multiset ℝ) by
    rw [← two_nsmul, ← add_nsmul, show
      2 + ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).card = Fintype.card V by omega]]; abel

/-- Normalized Laplacian multiset spectrum of `hexagonalGraph G = hexGraph G 1` for non-bipartite
`G`. -/
theorem normLapSpectrum_hexagonalGraph_of_not_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hnb : ¬ G.IsBipartite) :
    normLapSpectrum (hexagonalGraph G) =
      {0} + Fintype.card V • ({1 / 2, 3 / 2} : Multiset ℝ) +
        (G.edgeFinset.card + 1 - Fintype.card V) • q5Poly.roots +
        (G.edgeFinset.card - Fintype.card V) • q3Poly.roots +
        ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
          fun σ ↦ (fiberCubic σ).roots := by
  classical
  have h := normLapSpectrum_hexGraph_of_not_isBipartite G hconn hnb (by decide : 1 ≤ 1)
  simp_rw [roots_r0Poly_one, roots_fiberPoly_one, one_mul] at h; rw [bind_add_const] at h
  have hc := card_filter_ne_zero_ne_two G hconn
  rw [normLapMult_two_of_connected_of_not_isBipartite G hconn Fintype.one_lt_card hnb] at hc
  rw [h, ← show ({1 / 2, 3 / 2} : Multiset ℝ) +
      ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).card •
        ({1 / 2, 3 / 2} : Multiset ℝ) = Fintype.card V • ({1 / 2, 3 / 2} : Multiset ℝ) by
    nth_rw 1 [← one_nsmul ({1 / 2, 3 / 2} : Multiset ℝ)]; rw [← add_nsmul, show
      1 + ((normLapSpectrum G).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).card = Fintype.card V by omega]]; abel

/-- One-step normalized Laplacian multiset spectrum for `iterHexGraph G k (n + 1)` (bipartite). -/
theorem normLapSpectrum_iterHexGraph_succ_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hbip : G.IsBipartite) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    normLapSpectrum (iterHexGraph G k (n + 1)) =
      {0, 2} + (r0Poly k).roots + (r2Poly k).roots +
        (k * (iterHexGraph G k n).edgeFinset.card + 1 - Fintype.card (HexVertIter G k n)) •
          q5Poly.roots +
        (k * (iterHexGraph G k n).edgeFinset.card + 1 - Fintype.card (HexVertIter G k n)) •
          q3Poly.roots +
        ((normLapSpectrum (iterHexGraph G k n)).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
          fun σ ↦ (fiberPoly k σ).roots := by
  rw [Iso.normLapSpectrum_eq _ (iterHexGraphSuccIso G k n).symm]
  have _ : Nontrivial (HexVertIter G k n) := (nontrivial_hexVertIter_iff G k n).mpr ‹_›
  exact normLapSpectrum_hexGraph_of_isBipartite _ ((iterHexGraph_connected_iff G k n).mpr hconn)
    ((iterHexGraph_isBipartite_iff G k n).mpr hbip) hk

/-- One-step normalized Laplacian multiset spectrum for `iterHexGraph G k (n + 1)` (non-bipartite).
-/
theorem normLapSpectrum_iterHexGraph_succ_of_not_isBipartite {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hnb : ¬ G.IsBipartite) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    normLapSpectrum (iterHexGraph G k (n + 1)) =
      {0} + (r0Poly k).roots +
        (k * (iterHexGraph G k n).edgeFinset.card + 1 - Fintype.card (HexVertIter G k n)) •
          q5Poly.roots +
        (k * (iterHexGraph G k n).edgeFinset.card - Fintype.card (HexVertIter G k n)) •
          q3Poly.roots +
        ((normLapSpectrum (iterHexGraph G k n)).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
          fun σ ↦ (fiberPoly k σ).roots := by
  rw [Iso.normLapSpectrum_eq _ (iterHexGraphSuccIso G k n).symm]
  have _ : Nontrivial (HexVertIter G k n) := (nontrivial_hexVertIter_iff G k n).mpr ‹_›
  exact normLapSpectrum_hexGraph_of_not_isBipartite _ ((iterHexGraph_connected_iff G k n).mpr hconn)
    (mt (iterHexGraph_isBipartite_iff G k n).mp hnb) hk

/-- Unified one-step normalized Laplacian multiset spectrum for `iterHexGraph G k (n + 1)`. -/
theorem normLapSpectrum_iterHexGraph_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Decidable G.IsBipartite] (hconn : G.Connected)
    [Nontrivial V] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    normLapSpectrum (iterHexGraph G k (n + 1)) =
      if G.IsBipartite then
        {0, 2} + (r0Poly k).roots + (r2Poly k).roots +
          (k * (iterHexGraph G k n).edgeFinset.card + 1 - Fintype.card (HexVertIter G k n)) •
            q5Poly.roots +
          (k * (iterHexGraph G k n).edgeFinset.card + 1 - Fintype.card (HexVertIter G k n)) •
            q3Poly.roots +
          ((normLapSpectrum (iterHexGraph G k n)).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
            fun σ ↦ (fiberPoly k σ).roots
      else
        {0} + (r0Poly k).roots +
          (k * (iterHexGraph G k n).edgeFinset.card + 1 - Fintype.card (HexVertIter G k n)) •
            q5Poly.roots +
          (k * (iterHexGraph G k n).edgeFinset.card - Fintype.card (HexVertIter G k n)) •
            q3Poly.roots +
          ((normLapSpectrum (iterHexGraph G k n)).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
            fun σ ↦ (fiberPoly k σ).roots := by
  by_cases hb : G.IsBipartite <;> simp [hb, normLapSpectrum_iterHexGraph_succ_of_isBipartite,
    normLapSpectrum_iterHexGraph_succ_of_not_isBipartite, hconn, hk]

/-- One-step normalized Laplacian multiset spectrum for `iterHexagonalGraph G (n + 1)`. -/
theorem normLapSpectrum_iterHexagonalGraph_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Decidable G.IsBipartite] (hconn : G.Connected)
    [Nontrivial V] (n : ℕ) :
    normLapSpectrum (iterHexagonalGraph G (n + 1)) =
      if G.IsBipartite then
        {0, 2} + Fintype.card (HexVertIter G 1 n) • ({1 / 2, 3 / 2} : Multiset ℝ) +
          ((iterHexagonalGraph G n).edgeFinset.card + 1 - Fintype.card (HexVertIter G 1 n)) •
            q5Poly.roots +
          ((iterHexagonalGraph G n).edgeFinset.card + 1 - Fintype.card (HexVertIter G 1 n)) •
            q3Poly.roots +
          ((normLapSpectrum (iterHexagonalGraph G n)).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
            fun σ ↦ (fiberCubic σ).roots
      else
        {0} + Fintype.card (HexVertIter G 1 n) • ({1 / 2, 3 / 2} : Multiset ℝ) +
          ((iterHexagonalGraph G n).edgeFinset.card + 1 - Fintype.card (HexVertIter G 1 n)) •
            q5Poly.roots +
          ((iterHexagonalGraph G n).edgeFinset.card - Fintype.card (HexVertIter G 1 n)) •
            q3Poly.roots +
          ((normLapSpectrum (iterHexagonalGraph G n)).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
            fun σ ↦ (fiberCubic σ).roots := by
  have _ : Nontrivial (HexVertIter G 1 n) := (nontrivial_hexVertIter_iff G 1 n).mpr ‹_›
  change normLapSpectrum (iterHexGraph G 1 (n + 1)) = _
  rw [Iso.normLapSpectrum_eq _ (iterHexGraphSuccIso G 1 n).symm]
  by_cases hb : G.IsBipartite <;> simp only [hb, ↓reduceIte]
  · exact normLapSpectrum_hexagonalGraph_of_isBipartite _
      ((iterHexGraph_connected_iff G 1 n).mpr hconn) ((iterHexGraph_isBipartite_iff G 1 n).mpr hb)
  · exact normLapSpectrum_hexagonalGraph_of_not_isBipartite _
      ((iterHexGraph_connected_iff G 1 n).mpr hconn) (mt (iterHexGraph_isBipartite_iff G 1 n).mp hb)

end FactorizationsAndMultisets

/-! ### 4. Iterated Spectral Theorems (`theo1`, `theo2`) and $k = 1$ Correspondence -/

section IteratedSpectralTheorems

private lemma count_bind_eq_zero {α β : Type*} [DecidableEq α] (m : Multiset β)
    (f : β → Multiset α) (x : α) (hf : ∀ b ∈ m, (f b).count x = 0) : (m.bind f).count x = 0 := by
  rw [Multiset.count_bind, Multiset.sum_eq_zero]
  exact fun y hy ↦ let ⟨b, hb, hby⟩ := Multiset.mem_map.mp hy; hby ▸ hf b hb

private lemma count_bind_eq_count_single {α β : Type*} [DecidableEq α] [DecidableEq β]
    (m : Multiset β) (f : β → Multiset α) (x : α) (σ : β)
    (hne : ∀ b ∈ m, b ≠ σ → (f b).count x = 0) (hσ : (f σ).count x = 1) :
    (m.bind f).count x = m.count σ := by
  rw [Multiset.count_bind]
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    by_cases hb : b = σ
    · subst hb; rw [hσ, Multiset.count_cons_self,
        ih (fun c hc ↦ hne c (Multiset.mem_cons_of_mem hc)), add_comm 1]
    · rw [hne b (Multiset.mem_cons_self _ _) hb, zero_add, Multiset.count_cons_of_ne (Ne.symm hb)]
      exact ih fun c hc ↦ hne c (Multiset.mem_cons_of_mem hc)

private lemma roots_count_eq_zero_of_eval_ne_zero {p : ℝ[X]} {x : ℝ} (h : p.eval x ≠ 0) :
    p.roots.count x = 0 :=
  Multiset.count_eq_zero.mpr fun hm ↦
    h ((Polynomial.mem_roots (fun hp ↦ by subst hp; simp at h)).mp hm)

private lemma count_pair_eq_one_of_ne {a b x : ℝ} (hab : a ≠ b) (hx : x = a ∨ x = b) :
    ({a, b} : Multiset ℝ).count x = 1 := by
  rw [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  rcases hx with rfl | rfl <;> [simp [hab]; simp [hab.symm]]

private lemma count_pair_eq_zero_of_ne {a b x : ℝ} (ha : x ≠ a) (hb : x ≠ b) :
    ({a, b} : Multiset ℝ).count x = 0 := by simp [Multiset.insert_eq_cons, ha, hb]

private lemma count_sub_mul_sub {a b x : ℝ} (hab : a ≠ b)
    (hx : ((X - C a) * (X - C b)).eval x = 0) : ((X - C a) * (X - C b)).roots.count x = 1 :=
  roots_sub_mul_sub a b ▸ count_pair_eq_one_of_ne hab
    (by simpa [mul_eq_zero, sub_eq_zero] using hx)

private lemma roots_prod_fin_count_of_strictMono {m : ℕ} {f : Fin m → ℝ} (hf : StrictMono f)
    {p : ℝ[X]} (hp : p = ∏ i : Fin m, (X - C (f i))) {r : ℝ} (hr : p.eval r = 0) :
    p.roots.count r = 1 := by
  rw [hp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [hp, Polynomial.eval_prod] at hr; obtain ⟨i₀, _, hi⟩ := Finset.prod_eq_zero_iff.mp hr
  have hir : r = f i₀ := sub_eq_zero.mp (by simpa using hi)
  rw [hir, Multiset.count_map_eq_count' f _ hf.injective]
  exact Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i₀)

private lemma count_bind_filter_fiber {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) (g : ℝ → Multiset ℝ)
    (h : ∀ τ ∈ normLapSpectrum G, 0 < τ → τ < 2 → (g τ).count x = 0) :
    (((normLapSpectrum G).filter fun τ ↦ τ ≠ 0 ∧ τ ≠ 2).bind g).count x = 0 :=
  count_bind_eq_zero _ _ x fun τ hτ ↦ by
    rw [Multiset.mem_filter] at hτ; exact h τ hτ.1
      (lt_of_le_of_ne (mem_normLapSpectrum_nonneg G hτ.1) hτ.2.1.symm)
      (lt_of_le_of_ne (mem_normLapSpectrum_le_two G hτ.1) hτ.2.2)

private lemma normLapMult_bind_count_single {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {σ r : ℝ} (hσ0 : σ ≠ 0) (hσ2 : σ ≠ 2)
    (g : ℝ → ℝ[X]) (hg1 : (g σ).roots.count r = 1)
    (hinj : ∀ {τ : ℝ}, (g τ).eval r = 0 → τ = σ) :
    (((normLapSpectrum G).filter fun τ ↦ τ ≠ 0 ∧ τ ≠ 2).bind fun τ ↦ (g τ).roots).count r =
      normLapMult G σ := by
  classical
  rw [normLapMult_def, ← Multiset.count_filter_of_pos (p := fun τ ↦ τ ≠ 0 ∧ τ ≠ 2) ⟨hσ0, hσ2⟩]
  exact count_bind_eq_count_single _ _ r σ
    (fun τ _ hne ↦ roots_count_eq_zero_of_eval_ne_zero fun hτr ↦ hne (hinj hτr)) hg1

private lemma normLapMult_iterHexGraph_step_counts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {x : ℝ} (hx0 : x ≠ 0) (hx2 : x ≠ 2)
    (hfib : ∀ {τ : ℝ}, 0 < τ → τ < 2 → (fiberPoly k τ).eval x ≠ 0) :
    (G.IsBipartite → normLapMult (iterHexGraph G k n) x =
      (r0Poly k).roots.count x + (r2Poly k).roots.count x +
        (k * (iterHexGraph G k (n - 1)).edgeFinset.card + 1 -
          Fintype.card (HexVertIter G k (n - 1))) * q5Poly.roots.count x +
        (k * (iterHexGraph G k (n - 1)).edgeFinset.card + 1 -
          Fintype.card (HexVertIter G k (n - 1))) * q3Poly.roots.count x) ∧
    (¬ G.IsBipartite → normLapMult (iterHexGraph G k n) x =
      (r0Poly k).roots.count x +
        (k * (iterHexGraph G k (n - 1)).edgeFinset.card + 1 -
          Fintype.card (HexVertIter G k (n - 1))) * q5Poly.roots.count x +
        (k * (iterHexGraph G k (n - 1)).edgeFinset.card -
          Fintype.card (HexVertIter G k (n - 1))) * q3Poly.roots.count x) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  have _ : Nontrivial (HexVertIter G k m) := (nontrivial_hexVertIter_iff G k m).mpr ‹_›
  rw [Iso.normLapMult_eq _ (iterHexGraphSuccIso G k m).symm]
  have hbind := count_bind_filter_fiber (iterHexGraph G k m) x (fun τ ↦ (fiberPoly k τ).roots)
    fun τ _ h0 h2 ↦ roots_count_eq_zero_of_eval_ne_zero (hfib h0 h2)
  have hc := (iterHexGraph_connected_iff G k m).mpr hconn
  refine ⟨fun hb ↦ ?_, fun hnb ↦ ?_⟩
  · rw [normLapMult_def, normLapSpectrum_hexGraph_of_isBipartite _ hc
      ((iterHexGraph_isBipartite_iff G k m).mpr hb) hk]
    simp only [Multiset.count_add, Multiset.count_nsmul, count_pair_eq_zero_of_ne hx0 hx2,
      zero_add, add_zero, hbind]
  · rw [normLapMult_def, normLapSpectrum_hexGraph_of_not_isBipartite _ hc
      (mt (iterHexGraph_isBipartite_iff G k m).mp hnb) hk]
    simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton, hx0, ↓reduceIte,
      zero_add, add_zero, hbind]

private lemma normLapMult_hexagonalGraph_half_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {x : ℝ} (hx : x = 1 / 2 ∨ x = 3 / 2) : normLapMult (hexagonalGraph G) x = Fintype.card V := by
  classical
  have hx0 : x ≠ 0 := by rcases hx with rfl | rfl <;> norm_num
  have hx2 : x ≠ 2 := by rcases hx with rfl | rfl <;> norm_num
  have hq5 := roots_count_eq_zero_of_eval_ne_zero (by
    rcases hx with rfl | rfl <;> norm_num [q5Poly_eval] : q5Poly.eval x ≠ 0)
  have hq3 := roots_count_eq_zero_of_eval_ne_zero (by
    rcases hx with rfl | rfl <;> norm_num [q3Poly_eval] : q3Poly.eval x ≠ 0)
  have hpair := count_pair_eq_one_of_ne (by norm_num : (1 : ℝ) / 2 ≠ 3 / 2) hx
  have hbind := count_bind_filter_fiber G x (fun τ ↦ (fiberCubic τ).roots) fun τ _ h0 h2 ↦
    roots_count_eq_zero_of_eval_ne_zero (by rcases hx with rfl | rfl <;> rw [fiberCubic_eval] <;>
      linarith)
  by_cases hb : G.IsBipartite
  · rw [normLapMult_def, normLapSpectrum_hexagonalGraph_of_isBipartite G hconn hb]
    simp only [Multiset.count_add, Multiset.count_nsmul, count_pair_eq_zero_of_ne hx0 hx2,
      hpair, hq5, hq3, mul_one, mul_zero, zero_add, add_zero, hbind]
  · rw [normLapMult_def, normLapSpectrum_hexagonalGraph_of_not_isBipartite G hconn hb]
    simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton, hx0, ↓reduceIte,
      hpair, hq5, hq3, mul_one, mul_zero, zero_add, add_zero, hbind]

private lemma normLapMult_fiberCubic_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {σ : ℝ} (hσ_pos : 0 < normLapMult G σ) (hσ0 : σ ≠ 0) (hσ2 : σ ≠ 2) :
    (∃ f : Fin 3 → ℝ, StrictMono f ∧
      0 < f 0 ∧ f 0 < 1 / 2 ∧ 1 / 2 < f 1 ∧ f 1 < 3 / 2 ∧ 3 / 2 < f 2 ∧ f 2 < 2 ∧
      fiberCubic σ = ∏ i : Fin 3, (X - C (f i))) ∧
    ∀ {r : ℝ}, (fiberCubic σ).eval r = 0 →
      normLapMult (hexagonalGraph G) r = normLapMult G σ := by
  classical
  have hmem := (normLapMult_pos_iff_mem G σ).mp hσ_pos
  have hσ_gt : 0 < σ := lt_of_le_of_ne (mem_normLapSpectrum_nonneg G hmem) hσ0.symm
  have hσ_lt : σ < 2 := lt_of_le_of_ne (mem_normLapSpectrum_le_two G hmem) hσ2
  obtain ⟨f, hfm, h0, h1, h2, h3, h4, h5, hprod⟩ := exists_roots_fiberCubic hσ_gt hσ_lt
  refine ⟨⟨f, hfm, h0, h1, h2, h3, h4, h5, hprod⟩, fun {r} hr ↦ ?_⟩
  have hr_eval := hr
  have hfr : (fiberPoly 1 σ).eval r = 0 := by
    rw [fiberPoly_one_eq, Polynomial.eval_mul, hr, mul_zero]
  rw [hprod, Polynomial.eval_prod] at hr; obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hr
  have hir : r = f i := sub_eq_zero.mp (by simpa using hi); subst hir
  have ⟨hr0, hr2, hr12, hr32⟩ : f i ≠ 0 ∧ f i ≠ 2 ∧ f i ≠ 1 / 2 ∧ f i ≠ 3 / 2 := by
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hq5 := roots_count_eq_zero_of_eval_ne_zero fun h ↦
    (q5Poly_root_disjoint (by decide : 1 ≤ 1) h).2.2.2.2.2.2.2 hσ_gt hσ_lt hfr
  have hq3 := roots_count_eq_zero_of_eval_ne_zero fun h ↦
    (q3Poly_root_disjoint (by decide : 1 ≤ 1) h).2.2.2.2.2.2 hσ_gt hσ_lt hfr
  have hbind := normLapMult_bind_count_single G hσ0 hσ2 fiberCubic
    (roots_prod_fin_count_of_strictMono hfm hprod hr_eval) (fun h ↦ fiberCubic_root_inj h hr_eval)
  by_cases hb : G.IsBipartite
  · rw [normLapMult_def, normLapSpectrum_hexagonalGraph_of_isBipartite G hconn hb]
    simp only [Multiset.count_add, Multiset.count_nsmul, count_pair_eq_zero_of_ne hr0 hr2,
      count_pair_eq_zero_of_ne hr12 hr32, hq5, hq3, mul_zero, zero_add, add_zero, hbind]
  · rw [normLapMult_def, normLapSpectrum_hexagonalGraph_of_not_isBipartite G hconn hb]
    simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton, hr0, ↓reduceIte,
      count_pair_eq_zero_of_ne hr12 hr32, hq5, hq3, mul_zero, zero_add, add_zero, hbind]

private lemma normLapMult_hexGraph_fiberPoly_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ_pos : 0 < normLapMult G σ) (hσ0 : σ ≠ 0) (hσ2 : σ ≠ 2) :
    (∃ f : Fin 5 → ℝ, StrictMono f ∧ (∀ i : Fin 5, f i ∈ Set.Ioo 0 2) ∧
      fiberPoly k σ = ∏ i : Fin 5, (X - C (f i))) ∧
    ∀ {r : ℝ}, (fiberPoly k σ).eval r = 0 → normLapMult (hexGraph G k) r = normLapMult G σ := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hmem := (normLapMult_pos_iff_mem G σ).mp hσ_pos
  have hσ_gt : 0 < σ := lt_of_le_of_ne (mem_normLapSpectrum_nonneg G hmem) hσ0.symm
  have hσ_lt : σ < 2 := lt_of_le_of_ne (mem_normLapSpectrum_le_two G hmem) hσ2
  obtain ⟨f, hfm, hf_mem, hprod⟩ := exists_roots_fiberPoly hk hσ_gt hσ_lt
  refine ⟨⟨f, hfm, hf_mem, hprod⟩, fun {r} hr ↦ ?_⟩
  have hr_eval := hr; rw [hprod, Polynomial.eval_prod] at hr
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hr
  have hir : r = f i := sub_eq_zero.mp (by simpa using hi); subst hir
  have hr0 := (hf_mem i).1.ne'; have hr2 := (hf_mem i).2.ne
  have hr0_ne := roots_count_eq_zero_of_eval_ne_zero fun h ↦
    (r0Poly_root_disjoint hk h).2.2.2 hσ_gt hσ_lt hr_eval
  have hr2_ne := roots_count_eq_zero_of_eval_ne_zero fun h ↦
    (r2Poly_root_disjoint hk h).2.2 hσ_gt hσ_lt hr_eval
  have hq5_ne := roots_count_eq_zero_of_eval_ne_zero fun h ↦
    (q5Poly_root_disjoint hk1 h).2.2.2.2.2.2.2 hσ_gt hσ_lt hr_eval
  have hq3_ne := roots_count_eq_zero_of_eval_ne_zero fun h ↦
    (q3Poly_root_disjoint hk1 h).2.2.2.2.2.2 hσ_gt hσ_lt hr_eval
  have hbind := normLapMult_bind_count_single G hσ0 hσ2 (fiberPoly k)
    (roots_prod_fin_count_of_strictMono hfm hprod hr_eval) (fun h ↦ fiberPoly_root_inj hk h hr_eval)
  by_cases hb : G.IsBipartite
  · rw [normLapMult_def, normLapSpectrum_hexGraph_of_isBipartite G hconn hb hk1]
    simp only [Multiset.count_add, Multiset.count_nsmul, count_pair_eq_zero_of_ne hr0 hr2,
      hr0_ne, hr2_ne, hq5_ne, hq3_ne, mul_zero, zero_add, add_zero, hbind]
  · rw [normLapMult_def, normLapSpectrum_hexGraph_of_not_isBipartite G hconn hb hk1]
    simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton, hr0, ↓reduceIte,
      hr0_ne, hq5_ne, hq3_ne, mul_zero, zero_add, add_zero, hbind]

/-! #### Part A & Part B: Individual and Unified Theorems (`theo1`, `theo2`) -/

/-- Multiplicity of `0` in `iterHexGraph G k n` is `1`. -/
theorem normLapMult_iterHexGraph_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (k n : ℕ) :
    normLapMult (iterHexGraph G k n) 0 = 1 :=
  normLapMult_zero_of_connected _ ((iterHexGraph_connected_iff G k n).mpr hconn)

/-- Multiplicity of `2` in `iterHexGraph G k n` is `1` when `G` is bipartite. -/
theorem normLapMult_iterHexGraph_two_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hbip : G.IsBipartite) (k n : ℕ) : normLapMult (iterHexGraph G k n) 2 = 1 := by
  have _ : Nontrivial (HexVertIter G k n) := (nontrivial_hexVertIter_iff G k n).mpr ‹_›
  exact normLapMult_two_of_connected_of_isBipartite _ ((iterHexGraph_connected_iff G k n).mpr hconn)
    Fintype.one_lt_card ((iterHexGraph_isBipartite_iff G k n).mpr hbip)

/-- Multiplicity of `2` in `iterHexGraph G k n` is `0` when `G` is non-bipartite. -/
theorem normLapMult_iterHexGraph_two_of_not_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hnb : ¬ G.IsBipartite) (k n : ℕ) : normLapMult (iterHexGraph G k n) 2 = 0 := by
  have _ : Nontrivial (HexVertIter G k n) := (nontrivial_hexVertIter_iff G k n).mpr ‹_›
  exact normLapMult_two_of_connected_of_not_isBipartite _
    ((iterHexGraph_connected_iff G k n).mpr hconn) Fintype.one_lt_card
    (mt (iterHexGraph_isBipartite_iff G k n).mp hnb)

private lemma count_q5_one {x : ℝ} (h : q5Poly.eval x = 0) : q5Poly.roots.count x = 1 := by
  rw [q5Poly_eq_prod] at h ⊢
  exact count_sub_mul_sub (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]) h

private lemma count_q3_one {x : ℝ} (h : q3Poly.eval x = 0) : q3Poly.roots.count x = 1 := by
  rw [q3Poly_eq_prod] at h ⊢
  exact count_sub_mul_sub (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]) h

/-- Multiplicity of any root of `q5Poly` in `iterHexGraph G k n` (`1 ≤ k`, `1 ≤ n`). -/
theorem normLapMult_iterHexGraph_q5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {x : ℝ} (hq5 : q5Poly.eval x = 0) :
    normLapMult (iterHexGraph G k n) x =
      k * (iterHexGraph G k (n - 1)).edgeFinset.card + 1 -
        Fintype.card (HexVertIter G k (n - 1)) := by
  obtain ⟨hq3, hx0, hx2, _, _, hr0, hr2, hfib⟩ := q5Poly_root_disjoint hk hq5
  have hstep := normLapMult_iterHexGraph_step_counts hconn hk hn hx0 hx2 hfib
  rw [roots_count_eq_zero_of_eval_ne_zero hr0, roots_count_eq_zero_of_eval_ne_zero hr2,
    count_q5_one hq5, roots_count_eq_zero_of_eval_ne_zero hq3] at hstep
  by_cases hb : G.IsBipartite <;> simp [hb, hstep.1, hstep.2]

/-- Multiplicity of any root of `q3Poly` in `iterHexGraph G k n` (`1 ≤ k`, `1 ≤ n`, bipartite `G`).
-/
theorem normLapMult_iterHexGraph_q3_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hbip : G.IsBipartite) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {x : ℝ}
    (hq3 : q3Poly.eval x = 0) :
    normLapMult (iterHexGraph G k n) x =
      k * (iterHexGraph G k (n - 1)).edgeFinset.card + 1 -
        Fintype.card (HexVertIter G k (n - 1)) := by
  obtain ⟨hx0, hx2, _, _, hr0, hr2, hfib⟩ := q3Poly_root_disjoint hk hq3
  have hstep := (normLapMult_iterHexGraph_step_counts hconn hk hn hx0 hx2 hfib).1 hbip
  simp [hstep, roots_count_eq_zero_of_eval_ne_zero hr0, roots_count_eq_zero_of_eval_ne_zero hr2,
    roots_count_eq_zero_of_eval_ne_zero fun h5 ↦ (q5Poly_root_disjoint hk h5).1 hq3,
    count_q3_one hq3]

/-- Multiplicity of any root of `q3Poly` in `iterHexGraph G k n` (`1 ≤ k`, `1 ≤ n`, non-bipartite
`G`). -/
theorem normLapMult_iterHexGraph_q3_of_not_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hnb : ¬ G.IsBipartite) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {x : ℝ}
    (hq3 : q3Poly.eval x = 0) :
    normLapMult (iterHexGraph G k n) x =
      k * (iterHexGraph G k (n - 1)).edgeFinset.card - Fintype.card (HexVertIter G k (n - 1)) := by
  obtain ⟨hx0, hx2, _, _, hr0, _, hfib⟩ := q3Poly_root_disjoint hk hq3
  have hstep := (normLapMult_iterHexGraph_step_counts hconn hk hn hx0 hx2 hfib).2 hnb
  simp [hstep, roots_count_eq_zero_of_eval_ne_zero hr0,
    roots_count_eq_zero_of_eval_ne_zero fun h5 ↦ (q5Poly_root_disjoint hk h5).1 hq3,
    count_q3_one hq3]

/-- Cubic fiber eigenvalues and multiplicity preservation for `iterHexagonalGraph G n` (`1 ≤ n`).
-/
theorem normLapMult_iterHexagonalGraph_fiberCubic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ_pos : 0 < normLapMult (iterHexagonalGraph G (n - 1)) σ)
    (hσ0 : σ ≠ 0) (hσ2 : σ ≠ 2) :
    (∃ f : Fin 3 → ℝ, StrictMono f ∧
      0 < f 0 ∧ f 0 < 1 / 2 ∧ 1 / 2 < f 1 ∧ f 1 < 3 / 2 ∧ 3 / 2 < f 2 ∧ f 2 < 2 ∧
      fiberCubic σ = ∏ i : Fin 3, (X - C (f i))) ∧
    ∀ {r : ℝ}, (fiberCubic σ).eval r = 0 →
      normLapMult (iterHexagonalGraph G n) r = normLapMult (iterHexagonalGraph G (n - 1)) σ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel] at hσ_pos ⊢
  have _ : Nontrivial (HexVertIter G 1 m) := (nontrivial_hexVertIter_iff G 1 m).mpr ‹_›
  have hstep := normLapMult_fiberCubic_step (iterHexagonalGraph G m)
    ((iterHexGraph_connected_iff G 1 m).mpr hconn) hσ_pos hσ0 hσ2
  exact ⟨hstep.1, fun hr ↦ (Iso.normLapMult_eq _ (iterHexGraphSuccIso G 1 m).symm _).trans
    (hstep.2 hr)⟩

/-- Multiplicity of `1 / 2` in `iterHexagonalGraph G n` (`1 ≤ n`) is `N_{n-1}`. -/
theorem normLapMult_iterHexagonalGraph_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {n : ℕ} (hn : 1 ≤ n) :
    normLapMult (iterHexagonalGraph G n) (1 / 2) = Fintype.card (HexVertIter G 1 (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  have _ : Nontrivial (HexVertIter G 1 m) := (nontrivial_hexVertIter_iff G 1 m).mpr ‹_›
  exact (Iso.normLapMult_eq _ (iterHexGraphSuccIso G 1 m).symm _).trans
    (normLapMult_hexagonalGraph_half_step (iterHexagonalGraph G m)
      ((iterHexGraph_connected_iff G 1 m).mpr hconn) (Or.inl rfl))

/-- Multiplicity of `3 / 2` in `iterHexagonalGraph G n` (`1 ≤ n`) is `N_{n-1}`. -/
theorem normLapMult_iterHexagonalGraph_three_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {n : ℕ} (hn : 1 ≤ n) :
    normLapMult (iterHexagonalGraph G n) (3 / 2) = Fintype.card (HexVertIter G 1 (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  have _ : Nontrivial (HexVertIter G 1 m) := (nontrivial_hexVertIter_iff G 1 m).mpr ‹_›
  exact (Iso.normLapMult_eq _ (iterHexGraphSuccIso G 1 m).symm _).trans
    (normLapMult_hexagonalGraph_half_step (iterHexagonalGraph G m)
      ((iterHexGraph_connected_iff G 1 m).mpr hconn) (Or.inr rfl))

/-- Complete normalized Laplacian spectrum characterization for the iterated hexagonal graph
`iterHexagonalGraph G n` (`1 ≤ n`) on any connected nontrivial graph `G`. -/
theorem theo1_normLapSpectrum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] {n : ℕ} (hn : 1 ≤ n) :
    (∀ {σ : ℝ}, 0 < normLapMult (iterHexagonalGraph G (n - 1)) σ → σ ≠ 0 → σ ≠ 2 →
      (∃ f : Fin 3 → ℝ, StrictMono f ∧
        0 < f 0 ∧ f 0 < 1 / 2 ∧ 1 / 2 < f 1 ∧ f 1 < 3 / 2 ∧ 3 / 2 < f 2 ∧ f 2 < 2 ∧
        fiberCubic σ = ∏ i : Fin 3, (X - C (f i))) ∧
      ∀ {r : ℝ}, (fiberCubic σ).eval r = 0 →
        normLapMult (iterHexagonalGraph G n) r =
          normLapMult (iterHexagonalGraph G (n - 1)) σ) ∧
    normLapMult (iterHexagonalGraph G n) 0 = 1 ∧
    (G.IsBipartite → normLapMult (iterHexagonalGraph G n) 2 = 1) ∧
    normLapMult (iterHexagonalGraph G n) (1 / 2) = Fintype.card (HexVertIter G 1 (n - 1)) ∧
    normLapMult (iterHexagonalGraph G n) (3 / 2) = Fintype.card (HexVertIter G 1 (n - 1)) ∧
    normLapMult (iterHexagonalGraph G n) ((5 - Real.sqrt 5) / 4) =
      (iterHexagonalGraph G (n - 1)).edgeFinset.card + 1 -
        Fintype.card (HexVertIter G 1 (n - 1)) ∧
    normLapMult (iterHexagonalGraph G n) ((5 + Real.sqrt 5) / 4) =
      (iterHexagonalGraph G (n - 1)).edgeFinset.card + 1 -
        Fintype.card (HexVertIter G 1 (n - 1)) ∧
    (G.IsBipartite →
      normLapMult (iterHexagonalGraph G n) ((3 - Real.sqrt 5) / 4) =
        (iterHexagonalGraph G (n - 1)).edgeFinset.card + 1 -
          Fintype.card (HexVertIter G 1 (n - 1)) ∧
      normLapMult (iterHexagonalGraph G n) ((3 + Real.sqrt 5) / 4) =
        (iterHexagonalGraph G (n - 1)).edgeFinset.card + 1 -
          Fintype.card (HexVertIter G 1 (n - 1))) ∧
    (¬ G.IsBipartite →
      normLapMult (iterHexagonalGraph G n) ((3 - Real.sqrt 5) / 4) =
        (iterHexagonalGraph G (n - 1)).edgeFinset.card -
          Fintype.card (HexVertIter G 1 (n - 1)) ∧
      normLapMult (iterHexagonalGraph G n) ((3 + Real.sqrt 5) / 4) =
        (iterHexagonalGraph G (n - 1)).edgeFinset.card -
          Fintype.card (HexVertIter G 1 (n - 1))) := by
  refine ⟨fun hσ h0 h2 ↦ normLapMult_iterHexagonalGraph_fiberCubic hconn hn hσ h0 h2,
    normLapMult_iterHexGraph_zero hconn 1 n,
    fun hb ↦ normLapMult_iterHexGraph_two_of_isBipartite hconn hb 1 n,
    normLapMult_iterHexagonalGraph_half hconn hn,
    normLapMult_iterHexagonalGraph_three_half hconn hn,
    ?_, ?_, fun hb ↦ ⟨?_, ?_⟩, fun hnb ↦ ⟨?_, ?_⟩⟩
  · simpa using normLapMult_iterHexGraph_q5 hconn le_rfl hn (by simp [q5Poly_eq_prod])
  · simpa using normLapMult_iterHexGraph_q5 hconn le_rfl hn (by simp [q5Poly_eq_prod])
  · simpa using
      normLapMult_iterHexGraph_q3_of_isBipartite hconn hb le_rfl hn (by simp [q3Poly_eq_prod])
  · simpa using
      normLapMult_iterHexGraph_q3_of_isBipartite hconn hb le_rfl hn (by simp [q3Poly_eq_prod])
  · simpa using
      normLapMult_iterHexGraph_q3_of_not_isBipartite hconn hnb le_rfl hn (by simp [q3Poly_eq_prod])
  · simpa using
      normLapMult_iterHexGraph_q3_of_not_isBipartite hconn hnb le_rfl hn (by simp [q3Poly_eq_prod])

/-- Quintic fiber eigenvalues and multiplicity preservation for `iterHexGraph G k n`
(`2 ≤ k`, `1 ≤ n`). -/
theorem normLapMult_iterHexGraph_fiberPoly {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {σ : ℝ} (hσ_pos : 0 < normLapMult (iterHexGraph G k (n - 1)) σ) (hσ0 : σ ≠ 0) (hσ2 : σ ≠ 2) :
    (∃ f : Fin 5 → ℝ, StrictMono f ∧ (∀ i : Fin 5, f i ∈ Set.Ioo 0 2) ∧
      fiberPoly k σ = ∏ i : Fin 5, (X - C (f i))) ∧
    ∀ {r : ℝ}, (fiberPoly k σ).eval r = 0 →
      normLapMult (iterHexGraph G k n) r = normLapMult (iterHexGraph G k (n - 1)) σ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel] at hσ_pos ⊢
  have _ : Nontrivial (HexVertIter G k m) := (nontrivial_hexVertIter_iff G k m).mpr ‹_›
  have hstep := normLapMult_hexGraph_fiberPoly_step (iterHexGraph G k m)
    ((iterHexGraph_connected_iff G k m).mpr hconn) hk hσ_pos hσ0 hσ2
  exact ⟨hstep.1, fun hr ↦
    (Iso.normLapMult_eq _ (iterHexGraphSuccIso G k m).symm _).trans (hstep.2 hr)⟩

private lemma count_r0_one {k : ℕ} {x : ℝ} (h : (r0Poly k).eval x = 0) :
    (r0Poly k).roots.count x = 1 := by
  rw [r0Poly_eq_prod] at h ⊢
  exact count_sub_mul_sub (div_lt_div_of_pos_right (by
    linarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 5 * (k : ℝ) ^ 2 + 6 * k + 5)])
    (by positivity)).ne h

private lemma count_r2_one {k : ℕ} {x : ℝ} (h : (r2Poly k).eval x = 0) :
    (r2Poly k).roots.count x = 1 := by
  rw [r2Poly_eq_prod] at h ⊢
  exact count_sub_mul_sub (div_lt_div_of_pos_right (by
    linarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 5 * (k : ℝ) ^ 2 + 6 * k + 5)])
    (by positivity)).ne h

/-- Multiplicity of any root of `r0Poly k` in `iterHexGraph G k n` (`2 ≤ k`, `1 ≤ n`) is `1`. -/
theorem normLapMult_iterHexGraph_r0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {x : ℝ} (hr0 : (r0Poly k).eval x = 0) :
    normLapMult (iterHexGraph G k n) x = 1 := by
  obtain ⟨hx0, hx2, hr2_ne, hfib⟩ := r0Poly_root_disjoint hk hr0
  have hstep := normLapMult_iterHexGraph_step_counts hconn (by omega) hn hx0 hx2 hfib
  rw [count_r0_one hr0, roots_count_eq_zero_of_eval_ne_zero hr2_ne,
    roots_count_eq_zero_of_eval_ne_zero fun h ↦ (q5Poly_root_disjoint (by omega) h).2.2.2.2.2.1 hr0,
    roots_count_eq_zero_of_eval_ne_zero fun h ↦ (q3Poly_root_disjoint (by omega) h).2.2.2.2.1 hr0]
    at hstep
  by_cases hb : G.IsBipartite <;> simp [hb, hstep.1, hstep.2]

/-- Multiplicity of any root of `r2Poly k` in `iterHexGraph G k n` (`2 ≤ k`, `1 ≤ n`, bipartite
`G`) is `1`. -/
theorem normLapMult_iterHexGraph_r2_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (hbip : G.IsBipartite) {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {x : ℝ}
    (hr2 : (r2Poly k).eval x = 0) :
    normLapMult (iterHexGraph G k n) x = 1 := by
  obtain ⟨hx0, hx2, hfib⟩ := r2Poly_root_disjoint hk hr2
  have hstep := (normLapMult_iterHexGraph_step_counts hconn (by omega) hn hx0 hx2 hfib).1 hbip
  rw [hstep, count_r2_one hr2,
    roots_count_eq_zero_of_eval_ne_zero fun h ↦ (r0Poly_root_disjoint hk h).2.2.1 hr2,
    roots_count_eq_zero_of_eval_ne_zero fun h ↦
      (q5Poly_root_disjoint (by omega) h).2.2.2.2.2.2.1 hr2,
    roots_count_eq_zero_of_eval_ne_zero fun h ↦
      (q3Poly_root_disjoint (by omega) h).2.2.2.2.2.1 hr2]
  ring

/-- Complete normalized Laplacian spectrum characterization for the iterated $k$-hexagonal graph
`iterHexGraph G k n` (`2 ≤ k`, `1 ≤ n`) on any connected nontrivial graph `G`. -/
theorem theo2_normLapSpectrum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] {k n : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (∀ {σ : ℝ}, 0 < normLapMult (iterHexGraph G k (n - 1)) σ → σ ≠ 0 → σ ≠ 2 →
      (∃ f : Fin 5 → ℝ, StrictMono f ∧ (∀ i : Fin 5, f i ∈ Set.Ioo 0 2) ∧
        fiberPoly k σ = ∏ i : Fin 5, (X - C (f i))) ∧
      ∀ {r : ℝ}, (fiberPoly k σ).eval r = 0 →
        normLapMult (iterHexGraph G k n) r = normLapMult (iterHexGraph G k (n - 1)) σ) ∧
    normLapMult (iterHexGraph G k n) 0 = 1 ∧
    normLapMult (iterHexGraph G k n)
      ((5 * (k : ℝ) + 3 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) = 1 ∧
    normLapMult (iterHexGraph G k n)
      ((5 * (k : ℝ) + 3 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) = 1 ∧
    (G.IsBipartite →
      normLapMult (iterHexGraph G k n) 2 = 1 ∧
      normLapMult (iterHexGraph G k n)
        ((3 * (k : ℝ) + 5 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) = 1 ∧
      normLapMult (iterHexGraph G k n)
        ((3 * (k : ℝ) + 5 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) = 1) ∧
    normLapMult (iterHexGraph G k n) ((5 - Real.sqrt 5) / 4) =
      k * (iterHexGraph G k (n - 1)).edgeFinset.card + 1 -
        Fintype.card (HexVertIter G k (n - 1)) ∧
    normLapMult (iterHexGraph G k n) ((5 + Real.sqrt 5) / 4) =
      k * (iterHexGraph G k (n - 1)).edgeFinset.card + 1 -
        Fintype.card (HexVertIter G k (n - 1)) ∧
    (G.IsBipartite →
      normLapMult (iterHexGraph G k n) ((3 - Real.sqrt 5) / 4) =
        k * (iterHexGraph G k (n - 1)).edgeFinset.card + 1 -
          Fintype.card (HexVertIter G k (n - 1)) ∧
      normLapMult (iterHexGraph G k n) ((3 + Real.sqrt 5) / 4) =
        k * (iterHexGraph G k (n - 1)).edgeFinset.card + 1 -
          Fintype.card (HexVertIter G k (n - 1))) ∧
    (¬ G.IsBipartite →
      normLapMult (iterHexGraph G k n) ((3 - Real.sqrt 5) / 4) =
        k * (iterHexGraph G k (n - 1)).edgeFinset.card -
          Fintype.card (HexVertIter G k (n - 1)) ∧
      normLapMult (iterHexGraph G k n) ((3 + Real.sqrt 5) / 4) =
        k * (iterHexGraph G k (n - 1)).edgeFinset.card -
          Fintype.card (HexVertIter G k (n - 1))) := by
  refine ⟨fun hσ h0 h2 ↦ normLapMult_iterHexGraph_fiberPoly hconn hk hn hσ h0 h2,
    normLapMult_iterHexGraph_zero hconn k n,
    normLapMult_iterHexGraph_r0 hconn hk hn (by simp [r0Poly_eq_prod]),
    normLapMult_iterHexGraph_r0 hconn hk hn (by simp [r0Poly_eq_prod]),
    fun hb ↦ ⟨normLapMult_iterHexGraph_two_of_isBipartite hconn hb k n,
      normLapMult_iterHexGraph_r2_of_isBipartite hconn hb hk hn (by simp [r2Poly_eq_prod]),
      normLapMult_iterHexGraph_r2_of_isBipartite hconn hb hk hn (by simp [r2Poly_eq_prod])⟩,
    normLapMult_iterHexGraph_q5 hconn (by omega) hn (by simp [q5Poly_eq_prod]),
    normLapMult_iterHexGraph_q5 hconn (by omega) hn (by simp [q5Poly_eq_prod]),
    fun hb ↦ ⟨normLapMult_iterHexGraph_q3_of_isBipartite hconn hb (by omega) hn
        (by simp [q3Poly_eq_prod]),
      normLapMult_iterHexGraph_q3_of_isBipartite hconn hb (by omega) hn (by simp [q3Poly_eq_prod])⟩,
    fun hnb ↦ ⟨normLapMult_iterHexGraph_q3_of_not_isBipartite hconn hnb (by omega) hn
        (by simp [q3Poly_eq_prod]),
      normLapMult_iterHexGraph_q3_of_not_isBipartite hconn hnb (by omega) hn
        (by simp [q3Poly_eq_prod])⟩⟩

/-! #### Part C: $k = 1$ Spectral Correspondence -/

/-- The `k = 1` iterated graph `iterHexGraph G 1 n` has the same normalized Laplacian spectrum
as `iterHexagonalGraph G n`. -/
theorem normLapSpectrum_iterHexGraph_one_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    normLapSpectrum (iterHexGraph G 1 n) = normLapSpectrum (iterHexagonalGraph G n) :=
  rfl

/-- Specializing `normLapSpectrum_iterHexGraph_succ` at `k = 1` recovers the hexagonal multiset
formula (`normLapSpectrum_iterHexagonalGraph_succ`) via `roots_fiberPoly_one`, `roots_r0Poly_one`,
and `roots_r2Poly_one`. -/
theorem normLapSpectrum_iterHexGraph_one_succ_eq_theo1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Decidable G.IsBipartite] (hconn : G.Connected)
    [Nontrivial V] (n : ℕ) :
    normLapSpectrum (iterHexGraph G 1 (n + 1)) =
      if G.IsBipartite then
        {0, 2} + Fintype.card (HexVertIter G 1 n) • ({1 / 2, 3 / 2} : Multiset ℝ) +
          ((iterHexagonalGraph G n).edgeFinset.card + 1 - Fintype.card (HexVertIter G 1 n)) •
            q5Poly.roots +
          ((iterHexagonalGraph G n).edgeFinset.card + 1 - Fintype.card (HexVertIter G 1 n)) •
            q3Poly.roots +
          ((normLapSpectrum (iterHexagonalGraph G n)).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
            fun σ ↦ (fiberCubic σ).roots
      else
        {0} + Fintype.card (HexVertIter G 1 n) • ({1 / 2, 3 / 2} : Multiset ℝ) +
          ((iterHexagonalGraph G n).edgeFinset.card + 1 - Fintype.card (HexVertIter G 1 n)) •
            q5Poly.roots +
          ((iterHexagonalGraph G n).edgeFinset.card - Fintype.card (HexVertIter G 1 n)) •
            q3Poly.roots +
          ((normLapSpectrum (iterHexagonalGraph G n)).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2).bind
            fun σ ↦ (fiberCubic σ).roots :=
  normLapSpectrum_iterHexagonalGraph_succ G hconn n

end IteratedSpectralTheorems

end Papers.arxiv_2504_12781
