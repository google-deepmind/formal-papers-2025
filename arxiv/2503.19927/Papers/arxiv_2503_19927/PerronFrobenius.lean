module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Fully personalized PageRank and algebraic methods to distribute a random
   walker", arXiv:2503.19927 (v1), https://arxiv.org/abs/2503.19927v1, DOI:
   https://doi.org/10.1007/s40314-025-03336-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19927.Defs
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Perron–Frobenius Theory and Weight-Tuning Structural Controllability

Formalization of Section 2.1.1–2.1.2 (Perron–Frobenius theorem and eigenvector centrality) and
Section 3.1 (weight-tuning control for eigenvector centrality, the 4-node control example, and the
directed 6-cycle counterexample for PageRank weight tuning) of `arXiv:2503.19927v1`, using the
canonical open probability simplex `TopologicalSpace.stdSimplexInterior`.

## Main declarations

- `Papers.arxiv_2503_19927.perron_frobenius_irreducible` and
  `Papers.arxiv_2503_19927.perron_frobenius_irreducible_left`: Perron–Frobenius theorem for
  nonnegative irreducible real matrices.
- `Papers.arxiv_2503_19927.exists_unique_eigenvectorCentrality`: existence and uniqueness of
  unit-sum positive eigenvector centrality on strongly connected digraphs.
- `Papers.arxiv_2503_19927.weight_tuning_eigenvectorCentrality_control` and
  `Papers.arxiv_2503_19927.weight_tuning_eigenvectorCentrality_control_of_pos`: full
  structural controllability of eigenvector centrality on strongly connected digraphs for any
  target vector in `stdSimplexInterior V` or any positive target vector.
- `Papers.arxiv_2503_19927.fourNodeControlDigraph`,
  `Papers.arxiv_2503_19927.fourNodeControlDigraph_isStronglyConnected`,
  `Papers.arxiv_2503_19927.fourNodeControlDigraph_unweighted_centrality_ranking`, and
  `Papers.arxiv_2503_19927.fourNodeControlDigraph_weight_tuning_example`: 4-node strongly
  connected digraph from Figure 1 realizing the reversed-ranking centrality vector
  `![4 / 10, 1 / 10, 3 / 10, 2 / 10]` (reversing `c 0 < c 2 < c 3 < c 1`).
- `Papers.arxiv_2503_19927.cycleSixDigraph`,
  `Papers.arxiv_2503_19927.cycleSixDigraph_adj`,
  `Papers.arxiv_2503_19927.cycleSixDigraph_isStronglyConnected`,
  `Papers.arxiv_2503_19927.cycleSix_rowNormMatrix_eq`,
  `Papers.arxiv_2503_19927.cycleSix_pageRankVec_invariant`,
  `Papers.arxiv_2503_19927.cycleSix_ndrPageRankVec_invariant`, and
  `Papers.arxiv_2503_19927.cycleSix_mprGoogleMatrix_invariant`: invariance of PageRank and
  its variants on the directed 6-cycle under arbitrary positive edge weight modifications.

## Source correspondence

- `content_PRcontrol.tex` (`arXiv:2503.19927v1`), Section 2 (Theorem 1 at
  `content_PRcontrol.tex:74-82`, Eq. (2) at `content_PRcontrol.tex:92`) and Section 3.1.

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2503_19927

open Matrix Finset TopologicalSpace

public section

section PerronFrobeniusAndEigenvectorCentrality

private lemma perronRoot_transpose_eq_of_isIrreducible {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    Aᵀ.perronRoot = A.perronRoot := by
  obtain ⟨r, hr, u, hu, hAu⟩ := hA.exists_mulVec_eq_smul
  obtain ⟨s, hs, v, hv, hAtv⟩ := hA.transpose.exists_mulVec_eq_smul
  have hAr : A.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hA hr.le hu hAu
  have hAts : Aᵀ.perronRoot = s :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hA.transpose hs.le hv hAtv
  have hdot : v ⬝ᵥ (A *ᵥ u) = (Aᵀ *ᵥ v) ⬝ᵥ u := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hAu, hAtv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hdot
  have hvu_pos : 0 < v ⬝ᵥ u :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hu i)) Finset.univ_nonempty
  have hrs : r = s := mul_right_cancel₀ hvu_pos.ne' hdot
  rw [hAts, hAr, hrs]

/-- Perron–Frobenius theorem: for a nonnegative irreducible
real matrix `A`, `A.perronRoot > 0` is a simple root of `A.charpoly` with a strictly positive
right eigenvector unique up to scalar multiples. -/
theorem perron_frobenius_irreducible {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    0 < A.perronRoot ∧ A.charpoly.IsRoot A.perronRoot ∧
      A.charpoly.rootMultiplicity A.perronRoot = 1 ∧
      ∃ c : n → ℝ, (∀ i, 0 < c i) ∧ A *ᵥ c = A.perronRoot • c ∧
        ∀ w : n → ℝ, A *ᵥ w = A.perronRoot • w → ∃ k : ℝ, w = k • c := by
  obtain ⟨r, hr, c, hc, hAc⟩ := hA.exists_mulVec_eq_smul
  have hρ : A.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hA hr.le hc hAc
  have hAc' : A *ᵥ c = A.perronRoot • c := hρ.symm ▸ hAc
  have hmult : A.charpoly.rootMultiplicity A.perronRoot = 1 :=
    hA.rootMultiplicity_charpoly_eq_one hc hAc'
  have hroot : A.charpoly.IsRoot A.perronRoot := by
    by_contra hnot
    rw [Polynomial.rootMultiplicity_eq_zero hnot] at hmult
    omega
  refine ⟨Matrix.perronRoot_pos_of_isIrreducible hA, hroot, hmult, c, hc, hAc', fun w hw ↦ ?_⟩
  exact hA.exists_eq_smul_of_mulVec_eq_smul hc hAc' hw

/-- Left-eigenvector Perron–Frobenius theorem for a nonnegative irreducible real matrix `A`. -/
theorem perron_frobenius_irreducible_left {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    ∃ c : n → ℝ, (∀ i, 0 < c i) ∧ c ᵥ* A = A.perronRoot • c ∧
      ∀ w : n → ℝ, w ᵥ* A = A.perronRoot • w → ∃ k : ℝ, w = k • c := by
  classical
  obtain ⟨_, _, _, c, hc, hAtc, huniq⟩ := perron_frobenius_irreducible hA.transpose
  rw [perronRoot_transpose_eq_of_isIrreducible hA] at hAtc huniq
  have hvec : ∀ u : n → ℝ, u ᵥ* A = Aᵀ *ᵥ u := fun u ↦ by
    ext i
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨c, hc, ?_, fun w hw ↦ huniq w ((hvec w).symm.trans hw)⟩
  exact (hvec c).trans hAtc

private lemma perronRoot_eq_of_subsingleton {V : Type*} [Fintype V] [Nonempty V]
    [Subsingleton V] {W : Matrix V V ℝ} (hnonneg : ∀ i j, 0 ≤ W i j) (v₀ : V) :
    W.perronRoot = W v₀ v₀ := by
  classical
  have hle : W v₀ v₀ ≤ W.perronRoot := by
    refine Matrix.le_perronRoot_of_le_rowSum hnonneg (hnonneg v₀ v₀) fun i ↦ ?_
    rw [Subsingleton.elim i v₀,
      Finset.sum_eq_single v₀ (fun j _ hj ↦ (hj (Subsingleton.elim j v₀)).elim)
        (fun h ↦ (h (Finset.mem_univ v₀)).elim)]
  have hge : W.perronRoot ≤ W v₀ v₀ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : W.perronRoot ^ 1 < W v₀ v₀ + ε :=
      Matrix.perronRoot_lt_of_pow_rowSum_lt hnonneg Nat.one_pos fun i ↦ by
        rw [pow_one, Subsingleton.elim i v₀,
          Finset.sum_eq_single v₀ (fun j _ hj ↦ (hj (Subsingleton.elim j v₀)).elim)
            (fun h ↦ (h (Finset.mem_univ v₀)).elim)]
        linarith
    simpa [pow_one] using hlt.le
  exact le_antisymm hge hle

/-- Existence and uniqueness of unit-sum positive eigenvector centrality
(Eq. (2), `content_PRcontrol.tex:92`) for any positive edge weighting of a strongly connected
finite digraph. -/
theorem exists_unique_eigenvectorCentrality {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) {W : Matrix V V ℝ}
    (hW : IsPositiveWeighting D W) :
    ∃! c : V → ℝ, IsEigenvectorCentrality W c := by
  classical
  rcases subsingleton_or_nontrivial V with _ | _
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨fun _ ↦ (1 : ℝ), isEigenvectorCentrality_iff.mpr
      ⟨mem_stdSimplexInterior_iff.mpr ⟨fun _ ↦ zero_lt_one, ?_⟩, ?_⟩, fun c' hc' ↦ ?_⟩
    · rw [Finset.sum_eq_single v₀ (fun j _ hj ↦ (hj (Subsingleton.elim j v₀)).elim)
        (fun h ↦ (h (Finset.mem_univ v₀)).elim)]
    · ext i
      rw [Subsingleton.elim i v₀, perronRoot_eq_of_subsingleton hW.nonneg v₀]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul,
        mul_one]
      rw [Finset.sum_eq_single v₀ (fun j _ hj ↦ (hj (Subsingleton.elim j v₀)).elim)
        (fun h ↦ (h (Finset.mem_univ v₀)).elim)]
    · ext i
      rw [Subsingleton.elim i v₀]
      have hsum : ∑ j : V, c' j = 1 :=
        (mem_stdSimplexInterior_iff.mp (isEigenvectorCentrality_iff.mp hc').1).2
      rw [Finset.sum_eq_single v₀ (fun j _ hj ↦ (hj (Subsingleton.elim j v₀)).elim)
        (fun h ↦ (h (Finset.mem_univ v₀)).elim)] at hsum
      exact hsum
  · have hWirr : W.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hW.nonneg,
        hW.supportDigraph_eq]
      exact hD
    obtain ⟨_, _, _, c₀, hc₀, hAtc₀, huniq⟩ := perron_frobenius_irreducible hWirr.transpose
    rw [perronRoot_transpose_eq_of_isIrreducible hWirr] at hAtc₀ huniq
    have hS_pos : 0 < ∑ i : V, c₀ i :=
      Finset.sum_pos (fun i _ ↦ hc₀ i) Finset.univ_nonempty
    let c : V → ℝ := (∑ i : V, c₀ i)⁻¹ • c₀
    have hc_mem : c ∈ stdSimplexInterior V := by
      refine mem_stdSimplexInterior_iff.mpr ⟨fun i ↦ mul_pos (inv_pos.mpr hS_pos) (hc₀ i), ?_⟩
      change ∑ i : V, (∑ j : V, c₀ j)⁻¹ * c₀ i = 1
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hS_pos.ne'
    have hc_eig : Wᵀ *ᵥ c = W.perronRoot • c := by
      change Wᵀ *ᵥ ((∑ i : V, c₀ i)⁻¹ • c₀) = W.perronRoot • ((∑ i : V, c₀ i)⁻¹ • c₀)
      rw [Matrix.mulVec_smul, hAtc₀, smul_comm]
    refine ⟨c, isEigenvectorCentrality_iff.mpr ⟨hc_mem, hc_eig⟩, fun c' hc' ↦ ?_⟩
    obtain ⟨hc'mem, hc'eig⟩ := isEigenvectorCentrality_iff.mp hc'
    obtain ⟨k, hk⟩ := huniq c' hc'eig
    have hsum1 : ∑ i : V, c' i = 1 := (mem_stdSimplexInterior_iff.mp hc'mem).2
    rw [hk] at hsum1
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum1
    have hk_eq : k = (∑ i : V, c₀ i)⁻¹ := eq_inv_of_mul_eq_one_left hsum1
    rw [hk, hk_eq]

/-- Weight tuning control: on any strongly connected finite digraph,
every target vector `c ∈ stdSimplexInterior V` is realized as the eigenvector centrality of some
positive edge weighting `W`. -/
theorem weight_tuning_eigenvectorCentrality_control {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) {c : V → ℝ}
    (hc : c ∈ stdSimplexInterior V) :
    ∃ W : Matrix V V ℝ, IsPositiveWeighting D W ∧ IsEigenvectorCentrality W c := by
  classical
  rcases subsingleton_or_nontrivial V with _ | _
  · let W : Matrix V V ℝ := Matrix.of fun i j ↦ if D.Adj i j then (1 : ℝ) else 0
    have hW : IsPositiveWeighting D W := isPositiveWeighting_iff.mpr
      ⟨fun i j hadj ↦ by simp [W, hadj], fun i j hnot ↦ by simp [W, hnot]⟩
    obtain ⟨c₀, hc₀, _⟩ := exists_unique_eigenvectorCentrality hD hW
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hcc₀ : c = c₀ := by
      ext i
      rw [Subsingleton.elim i v₀]
      have h1 : ∑ j : V, c j = 1 := (mem_stdSimplexInterior_iff.mp hc).2
      have h2 : ∑ j : V, c₀ j = 1 :=
        (mem_stdSimplexInterior_iff.mp (isEigenvectorCentrality_iff.mp hc₀).1).2
      rw [Finset.sum_eq_single v₀ (fun j _ hj ↦ (hj (Subsingleton.elim j v₀)).elim)
        (fun h ↦ (h (Finset.mem_univ v₀)).elim)] at h1 h2
      exact h1.trans h2.symm
    exact ⟨W, hW, hcc₀ ▸ hc₀⟩
  · obtain ⟨hc_pos, _⟩ := mem_stdSimplexInterior_iff.mp hc
    let inDeg : V → ℕ := fun i ↦ (Finset.univ.filter fun j : V ↦ D.Adj j i).card
    have hinDeg_pos : ∀ i : V, 0 < inDeg i := by
      intro i
      obtain ⟨j₀, hj₀⟩ := exists_ne i
      have hne : ({i}ᶜ : Set V).Nonempty := ⟨j₀, hj₀⟩
      have hnu : ({i}ᶜ : Set V) ≠ Set.univ := by
        intro huniv
        have hi : i ∈ ({i}ᶜ : Set V) := huniv ▸ Set.mem_univ i
        exact hi rfl
      obtain ⟨j, _, v, hv, hadj⟩ := hD.exists_adj_mem_notMem hne hnu
      have hvi : v = i := by simpa using hv
      subst hvi
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩⟩
    let W : Matrix V V ℝ :=
      Matrix.of fun j i ↦ if D.Adj j i then c i / ((inDeg i : ℝ) * c j) else 0
    have hW : IsPositiveWeighting D W := by
      refine isPositiveWeighting_iff.mpr ⟨fun j i hadj ↦ ?_, fun j i hnot ↦ ?_⟩
      · simp only [W, Matrix.of_apply, hadj, ↓reduceIte]
        have hdeg : (0 : ℝ) < inDeg i := Nat.cast_pos.mpr (hinDeg_pos i)
        exact div_pos (hc_pos i) (mul_pos hdeg (hc_pos j))
      · simp [W, hnot]
    have hWeig : Wᵀ *ᵥ c = (1 : ℝ) • c := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, W, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, one_mul, ite_mul, zero_mul, ← Finset.sum_filter]
      have hdeg_ne : (inDeg i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hinDeg_pos i)).ne'
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : V ↦ D.Adj j i),
          c i / ((inDeg i : ℝ) * c j) * c j = c i / (inDeg i : ℝ) := by
        intro j _
        have hcj : c j ≠ 0 := (hc_pos j).ne'
        field_simp [hdeg_ne, hcj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ (c i) hdeg_ne
    have hWirr : W.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hW.nonneg,
        hW.supportDigraph_eq]
      exact hD
    have hρ : W.perronRoot = 1 := by
      rw [← perronRoot_transpose_eq_of_isIrreducible hWirr]
      exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hWirr.transpose zero_le_one hc_pos
        hWeig
    refine ⟨W, hW, isEigenvectorCentrality_iff.mpr ⟨hc, ?_⟩⟩
    rw [hρ]
    exact hWeig

/-- Weight tuning control for arbitrary positive vectors: on any
strongly connected finite digraph, every strictly positive vector `c : V → ℝ` is a Perron
eigenvector of `Wᵀ` for some positive edge weighting `W`. -/
theorem weight_tuning_eigenvectorCentrality_control_of_pos {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsStronglyConnected) {c : V → ℝ} (hc : ∀ i, 0 < c i) :
    ∃ W : Matrix V V ℝ, IsPositiveWeighting D W ∧ Wᵀ *ᵥ c = W.perronRoot • c := by
  set S : ℝ := ∑ i : V, c i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hc i) Finset.univ_nonempty
  have hS_ne : S ≠ 0 := hS_pos.ne'
  let c' : V → ℝ := S⁻¹ • c
  have hc' : c' ∈ stdSimplexInterior V := by
    refine mem_stdSimplexInterior_iff.mpr ⟨fun i ↦ mul_pos (inv_pos.mpr hS_pos) (hc i), ?_⟩
    change ∑ i : V, S⁻¹ * c i = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hS_ne
  obtain ⟨W, hW, hc'eig⟩ := weight_tuning_eigenvectorCentrality_control hD hc'
  have hWeig' : Wᵀ *ᵥ (S⁻¹ • c) = W.perronRoot • (S⁻¹ • c) :=
    (isEigenvectorCentrality_iff.mp hc'eig).2
  rw [Matrix.mulVec_smul, smul_comm] at hWeig'
  refine ⟨W, hW, ?_⟩
  have hscaled := congrArg (S • ·) hWeig'
  rwa [smul_inv_smul₀ hS_ne, smul_inv_smul₀ hS_ne] at hscaled

/-- The 4-node strongly connected digraph from Figure 1 with edges
`0 → 1`, `1 → 3`, `3 → 2`, `2 → 0`, and `2 → 1`. -/
def fourNodeControlDigraph : Digraph (Fin 4) :=
  Digraph.ofArcSet {(0, 1), (1, 3), (3, 2), (2, 0), (2, 1)}

/-- Definitional unfolding of `fourNodeControlDigraph`. -/
theorem fourNodeControlDigraph_def :
    fourNodeControlDigraph = Digraph.ofArcSet {(0, 1), (1, 3), (3, 2), (2, 0), (2, 1)} := by
  rfl

/-- Adjacency characterization for `fourNodeControlDigraph`. -/
@[simp] theorem fourNodeControlDigraph_adj (i j : Fin 4) :
    fourNodeControlDigraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
        (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by
  simp [fourNodeControlDigraph_def, Digraph.ofArcSet_adj, Prod.mk.injEq]

instance instDecidableRelFourNodeControlDigraph : DecidableRel fourNodeControlDigraph.Adj :=
  fun i j ↦ decidable_of_iff
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1))
    (fourNodeControlDigraph_adj i j).symm

private lemma fourNodeControlDigraph_reflTransGen_zero (j : Fin 4) :
    Relation.ReflTransGen fourNodeControlDigraph.Adj 0 j := by
  have h01 : fourNodeControlDigraph.Adj 0 1 := by simp
  have h13 : fourNodeControlDigraph.Adj 1 3 := by simp
  have h32 : fourNodeControlDigraph.Adj 3 2 := by simp
  fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact ((Relation.ReflTransGen.single h01).tail h13).tail h32
  · exact (Relation.ReflTransGen.single h01).tail h13

private lemma fourNodeControlDigraph_reflTransGen_to_zero (i : Fin 4) :
    Relation.ReflTransGen fourNodeControlDigraph.Adj i 0 := by
  have h13 : fourNodeControlDigraph.Adj 1 3 := by simp
  have h32 : fourNodeControlDigraph.Adj 3 2 := by simp
  have h20 : fourNodeControlDigraph.Adj 2 0 := by simp
  fin_cases i
  · exact Relation.ReflTransGen.refl
  · exact ((Relation.ReflTransGen.single h13).tail h32).tail h20
  · exact Relation.ReflTransGen.single h20
  · exact (Relation.ReflTransGen.single h32).tail h20

/-- The 4-node digraph `fourNodeControlDigraph` is strongly connected. -/
theorem fourNodeControlDigraph_isStronglyConnected :
    fourNodeControlDigraph.IsStronglyConnected :=
  fun i j ↦
    (fourNodeControlDigraph_reflTransGen_to_zero i).trans
      (fourNodeControlDigraph_reflTransGen_zero j)

/-- In the unweighted 4-node digraph `fourNodeControlDigraph`, the
unique eigenvector centrality `c` strictly orders the nodes as `c 0 < c 2 < c 3 < c 1`. -/
theorem fourNodeControlDigraph_unweighted_centrality_ranking {c : Fin 4 → ℝ}
    (hc : IsEigenvectorCentrality (fourNodeControlDigraph.adjMatrix ℝ) c) :
    c 0 < c 2 ∧ c 2 < c 3 ∧ c 3 < c 1 := by
  obtain ⟨hc_mem, hc_eig⟩ := isEigenvectorCentrality_iff.mp hc
  have hc_pos : ∀ i, 0 < c i := (mem_stdSimplexInterior_iff.mp hc_mem).1
  let A := fourNodeControlDigraph.adjMatrix ℝ
  set ρ : ℝ := A.perronRoot
  have hrow0 : c 2 = ρ * c 0 := by
    have h0 := congrFun hc_eig 0
    simpa [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Digraph.adjMatrix_apply,
      fourNodeControlDigraph_adj, Fin.sum_univ_four] using h0
  have hrow1 : c 0 + c 2 = ρ * c 1 := by
    have h1 := congrFun hc_eig 1
    simpa [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Digraph.adjMatrix_apply,
      fourNodeControlDigraph_adj, Fin.sum_univ_four] using h1
  have hrow2 : c 3 = ρ * c 2 := by
    have h2 := congrFun hc_eig 2
    simpa [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Digraph.adjMatrix_apply,
      fourNodeControlDigraph_adj, Fin.sum_univ_four] using h2
  have hrow3 : c 1 = ρ * c 3 := by
    have h3 := congrFun hc_eig 3
    simpa [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Digraph.adjMatrix_apply,
      fourNodeControlDigraph_adj, Fin.sum_univ_four] using h3
  have hρ_pos : 0 < ρ := by
    nlinarith [hc_pos 0, hc_pos 2]
  have hpoly : ρ ^ 4 * c 0 = (1 + ρ) * c 0 := by
    calc ρ ^ 4 * c 0 = ρ * (ρ * (ρ * (ρ * c 0))) := by ring
      _ = ρ * c 1 := by rw [← hrow0, ← hrow2, ← hrow3]
      _ = c 0 + c 2 := hrow1.symm
      _ = (1 + ρ) * c 0 := by rw [hrow0]; ring
  have hρ_gt_one : 1 < ρ := by
    by_contra! hle
    have hpow4 : ρ ^ 4 ≤ 1 := pow_le_one₀ hρ_pos.le hle
    nlinarith [hc_pos 0]
  have h02 : c 0 < c 2 := by rw [hrow0]; exact lt_mul_of_one_lt_left (hc_pos 0) hρ_gt_one
  have h23 : c 2 < c 3 := by rw [hrow2]; exact lt_mul_of_one_lt_left (hc_pos 2) hρ_gt_one
  have h31 : c 3 < c 1 := by rw [hrow3]; exact lt_mul_of_one_lt_left (hc_pos 3) hρ_gt_one
  exact ⟨h02, h23, h31⟩

/-- Weight-tuning example: on `fourNodeControlDigraph`, the exact
reversed-ranking target vector `c₀ = ![4 / 10, 1 / 10, 3 / 10, 2 / 10]` (satisfying
`c₀ 1 < c₀ 3 < c₀ 2 < c₀ 0`) lies in `stdSimplexInterior (Fin 4)` and is realized as the
eigenvector centrality of a positive edge weighting `W`. -/
theorem fourNodeControlDigraph_weight_tuning_example :
    let c₀ : Fin 4 → ℝ := ![4 / 10, 1 / 10, 3 / 10, 2 / 10]
    c₀ ∈ stdSimplexInterior (Fin 4) ∧
      (c₀ 1 < c₀ 3 ∧ c₀ 3 < c₀ 2 ∧ c₀ 2 < c₀ 0) ∧
      ∃ W : Matrix (Fin 4) (Fin 4) ℝ,
        IsPositiveWeighting fourNodeControlDigraph W ∧ IsEigenvectorCentrality W c₀ := by
  intro c₀
  have hc₀ : c₀ ∈ stdSimplexInterior (Fin 4) := by
    rw [mem_stdSimplexInterior_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [c₀]
    · simp only [Fin.sum_univ_four, c₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hord : c₀ 1 < c₀ 3 ∧ c₀ 3 < c₀ 2 ∧ c₀ 2 < c₀ 0 := by
    simp only [c₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hc₀, hord, weight_tuning_eigenvectorCentrality_control
    fourNodeControlDigraph_isStronglyConnected hc₀⟩

end PerronFrobeniusAndEigenvectorCentrality

section CycleSixCounterexample

/-- The directed 6-cycle `C_6` on `Fin 6`. -/
def cycleSixDigraph : Digraph (Fin 6) where
  Adj i j := j = i + 1

/-- Definitional unfolding of `cycleSixDigraph`. -/
theorem cycleSixDigraph_def :
    cycleSixDigraph = (⟨fun i j : Fin 6 ↦ j = i + 1⟩ : Digraph (Fin 6)) := by
  rfl

/-- Adjacency characterization for `cycleSixDigraph`. -/
@[simp] theorem cycleSixDigraph_adj (i j : Fin 6) :
    cycleSixDigraph.Adj i j ↔ j = i + 1 := by
  simp [cycleSixDigraph_def]

instance instDecidableRelCycleSixDigraph : DecidableRel cycleSixDigraph.Adj :=
  fun i j ↦ decidable_of_iff (j = i + 1) (cycleSixDigraph_adj i j).symm

private lemma cycleSixDigraph_reflTransGen_zero (j : Fin 6) :
    Relation.ReflTransGen cycleSixDigraph.Adj 0 j := by
  fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single rfl
  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single rfl) rfl
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.single rfl) rfl) rfl
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail (Relation.ReflTransGen.single rfl) rfl) rfl) rfl
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail (Relation.ReflTransGen.single rfl) rfl) rfl) rfl) rfl

private lemma cycleSixDigraph_reflTransGen_to_zero (i : Fin 6) :
    Relation.ReflTransGen cycleSixDigraph.Adj i 0 := by
  fin_cases i
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail (Relation.ReflTransGen.single rfl) rfl) rfl) rfl) rfl
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail (Relation.ReflTransGen.single rfl) rfl) rfl) rfl
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.single rfl) rfl) rfl
  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single rfl) rfl
  · exact Relation.ReflTransGen.single rfl

/-- The directed 6-cycle `cycleSixDigraph` is strongly connected. -/
theorem cycleSixDigraph_isStronglyConnected : cycleSixDigraph.IsStronglyConnected :=
  fun i j ↦ (cycleSixDigraph_reflTransGen_to_zero i).trans (cycleSixDigraph_reflTransGen_zero j)

/-- On `cycleSixDigraph`, row normalization eliminates all positive edge weights, so
`rowNormMatrix W` equals the unweighted adjacency matrix for every positive weighting `W`. -/
theorem cycleSix_rowNormMatrix_eq {W : Matrix (Fin 6) (Fin 6) ℝ}
    (hW : IsPositiveWeighting cycleSixDigraph W) :
    rowNormMatrix W = cycleSixDigraph.adjMatrix ℝ := by
  obtain ⟨hposW, hzeroW⟩ := isPositiveWeighting_iff.mp hW
  ext i j
  rw [rowNormMatrix_apply, Digraph.adjMatrix_apply]
  have hsum : ∑ k : Fin 6, W i k = W i (i + 1) := by
    refine Finset.sum_eq_single (i + 1) (fun k _ hk ↦ hzeroW i k hk) ?_
    intro hmem
    exact (hmem (Finset.mem_univ (i + 1))).elim
  rw [hsum]
  by_cases hij : j = i + 1
  · subst hij
    have hpos : 0 < W i (i + 1) := hposW i (i + 1) rfl
    simp [cycleSixDigraph_adj, div_self hpos.ne']
  · have hnot : ¬ cycleSixDigraph.Adj i j := hij
    simp [cycleSixDigraph_adj, hij, hzeroW i j hnot]

private lemma cycleSix_adjMatrix_mem_rowStochastic :
    cycleSixDigraph.adjMatrix ℝ ∈ Matrix.rowStochastic ℝ (Fin 6) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [Digraph.adjMatrix_apply]
    split_ifs <;> norm_num
  · simp [Digraph.adjMatrix_apply, cycleSixDigraph_adj]

/-- Counterexample: on the directed 6-cycle `C_6`, the PageRank vector
is positive, stationary for the Google matrix, and invariant under any positive edge weights. -/
theorem cycleSix_pageRankVec_invariant {W : Matrix (Fin 6) (Fin 6) ℝ}
    (hW : IsPositiveWeighting cycleSixDigraph W) {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    {v : Fin 6 → ℝ} (hv : v ∈ stdSimplexInterior (Fin 6)) :
    pageRankVec (rowNormMatrix W) α v ∈ stdSimplexInterior (Fin 6) ∧
      pageRankVec (rowNormMatrix W) α v ᵥ* googleMatrix (rowNormMatrix W) α v =
        pageRankVec (rowNormMatrix W) α v ∧
      pageRankVec (rowNormMatrix W) α v = pageRankVec (cycleSixDigraph.adjMatrix ℝ) α v := by
  have hrow : rowNormMatrix W = cycleSixDigraph.adjMatrix ℝ := cycleSix_rowNormMatrix_eq hW
  have hP : rowNormMatrix W ∈ Matrix.rowStochastic ℝ (Fin 6) :=
    hrow.symm ▸ cycleSix_adjMatrix_mem_rowStochastic
  refine ⟨pageRankVec_mem_stdSimplexInterior hP hα.1 hα.2 hv,
    pageRankVec_vecMul_googleMatrix hP hα.1 hα.2 (mem_stdSimplexInterior_iff.mp hv).2, ?_⟩
  rw [hrow]

/-- Counterexample: node-dependent restart PageRank on `C_6` is
likewise positive, stationary, and invariant under arbitrary positive edge weightings. -/
theorem cycleSix_ndrPageRankVec_invariant {W : Matrix (Fin 6) (Fin 6) ℝ}
    (hW : IsPositiveWeighting cycleSixDigraph W) {α_vec : Fin 6 → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1) {w : Fin 6 → ℝ}
    (hw : w ∈ stdSimplexInterior (Fin 6)) :
    ndrPageRankVec (rowNormMatrix W) α_vec w ∈ stdSimplexInterior (Fin 6) ∧
      ndrPageRankVec (rowNormMatrix W) α_vec w ᵥ* ndrGoogleMatrix (rowNormMatrix W) α_vec w =
        ndrPageRankVec (rowNormMatrix W) α_vec w ∧
      ndrPageRankVec (rowNormMatrix W) α_vec w =
        ndrPageRankVec (cycleSixDigraph.adjMatrix ℝ) α_vec w := by
  have hrow : rowNormMatrix W = cycleSixDigraph.adjMatrix ℝ := cycleSix_rowNormMatrix_eq hW
  have hP : rowNormMatrix W ∈ Matrix.rowStochastic ℝ (Fin 6) :=
    hrow.symm ▸ cycleSix_adjMatrix_mem_rowStochastic
  refine ⟨ndrPageRankVec_mem_stdSimplexInterior hP hα0 hα1 hw,
    ndrPageRankVec_vecMul_ndrGoogleMatrix hP hα0 hα1 hw, ?_⟩
  rw [hrow]

/-- Counterexample: the personalization-matrix Google matrix on `C_6`
is completely invariant under any modification of the positive edge weights. -/
theorem cycleSix_mprGoogleMatrix_invariant {W : Matrix (Fin 6) (Fin 6) ℝ}
    (hW : IsPositiveWeighting cycleSixDigraph W) (α : ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ) :
    mprGoogleMatrix (rowNormMatrix W) α M =
      mprGoogleMatrix (cycleSixDigraph.adjMatrix ℝ) α M := by
  rw [cycleSix_rowNormMatrix_eq hW]

end CycleSixCounterexample

end

end Papers.arxiv_2503_19927
