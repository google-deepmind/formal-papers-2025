module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, "Perfecting the Line
   Graph", arXiv:2507.23231, https://arxiv.org/abs/2507.23231. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.RamanujanGraph
public import PaperLib.Combinatorics.SpectralGraph.SpectralConnectedness
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2507_23231.AntisymmetricSector

/-!
# Spectral Decomposition, Regular Lift Spectra, Second Eigenvalues, and Ramanujan Bounds

This module formalizes the spectral decomposition and regular-graph spectral theory of Sections 3
and 4 of *Perfecting the Line Graph* (`arXiv:2507.23231`):
- **Theorem 8 (`thm:spectral-decomposition`)**:
  $\mathrm{Spec}(\mathrm{HL}'_2(G)) = \mathrm{Spec}(L(G)) \cup \mathrm{Spec}(\mathcal{A}(G))$
  with multiplicities.
- **Theorem 9 (`thm:regular-spectrum`)**: universal regular-lift spectral relation for all $d \ge 0$
  and exact multiset formula for $2 \le d$ (paired with the $d < 2$ counterexamples in
  `Counterexamples.lean`).
- **Theorem 10 (`thm:lift-second-eigenvalue`)** and **Corollary 3 (`cor:lift-ramanujan-type`)**:
  second eigenvalue, spectral gap, and Ramanujan-type bounds for connected non-bipartite
  $d$-regular lifts.
-/

@[expose] public section

namespace Papers.arxiv_2507_23231

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Block Diagonalization and Theorem 8 (Spectral Decomposition) -/

section SpectralDecomposition

variable {V : Type*}

/-- Change-of-basis matrix $P \in \mathbb{R}^{V(\mathrm{HL}'_2(G)) \times (E(G) \oplus E(G))}$
whose columns are `{symBasisVec ω e}` and `{antisymBasisVec ω e}`. -/
noncomputable def sectorBasisMatrix (G : SimpleGraph V) (ω : EdgeOrientation G) :
    Matrix (SymLiftVert G) (G.edgeSet ⊕ G.edgeSet) ℝ :=
  Matrix.of fun p k ↦ match k with
    | .inl e => symBasisVec ω e p
    | .inr e => antisymBasisVec ω e p

theorem transpose_mul_sectorBasisMatrix (G : SimpleGraph V)
    [DecidableEq G.edgeSet] [Fintype (SymLiftVert G)] (ω : EdgeOrientation G) :
    (sectorBasisMatrix G ω)ᵀ * sectorBasisMatrix G ω = (2 : ℝ) • 1 := by
  classical
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  have hsum_pair : ∀ (f : SymLiftVert G → ℝ) (e : G.edgeSet),
      (∀ p, p ≠ ω.toSymLiftVert e →
        p ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e) → f p = 0) →
      ∑ p : SymLiftVert G, f p =
        f (ω.toSymLiftVert e) + f (liftInvolutionIntrinsic G (ω.toSymLiftVert e)) := by
    intro f e hzero
    have hne : ω.toSymLiftVert e ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e) :=
      (liftInvolutionIntrinsic_ne_self G _).symm
    rw [← Finset.sum_subset (s₁ := {ω.toSymLiftVert e,
        liftInvolutionIntrinsic G (ω.toSymLiftVert e)}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
    · intro p _ hp
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact hzero p hp.1 hp.2
  have hdisj_orbit : ∀ {e₁ e₂ : G.edgeSet}, e₁ ≠ e₂ →
      ω.toSymLiftVert e₁ ≠ ω.toSymLiftVert e₂ ∧
      ω.toSymLiftVert e₁ ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e₂) ∧
      liftInvolutionIntrinsic G (ω.toSymLiftVert e₁) ≠ ω.toSymLiftVert e₂ ∧
      liftInvolutionIntrinsic G (ω.toSymLiftVert e₁) ≠
        liftInvolutionIntrinsic G (ω.toSymLiftVert e₂) := by
    intro e₁ e₂ hne
    refine ⟨ω.toSymLiftVert_injective.ne hne, ?_, ?_, ?_⟩
    · intro h
      apply hne
      apply Subtype.ext
      rw [← ω.mk_tail_head e₁, ← ω.mk_tail_head e₂, ← Sym2.eq_swap]
      have h1 : ω.tail e₁ = ω.head e₂ := congrArg (fun q : SymLiftVert G ↦ q.1.1) h
      have h2 : ω.head e₁ = ω.tail e₂ := congrArg (fun q : SymLiftVert G ↦ q.1.2) h
      rw [h1, h2]
    · intro h
      apply hne
      apply Subtype.ext
      rw [← ω.mk_tail_head e₁, ← ω.mk_tail_head e₂, ← Sym2.eq_swap]
      have h1 : ω.head e₁ = ω.tail e₂ := congrArg (fun q : SymLiftVert G ↦ q.1.1) h
      have h2 : ω.tail e₁ = ω.head e₂ := congrArg (fun q : SymLiftVert G ↦ q.1.2) h
      rw [h2, h1]
    · exact ((liftInvolutionIntrinsic G).injective.comp ω.toSymLiftVert_injective).ne hne
  rcases k₁ with e₁ | e₁ <;> rcases k₂ with e₂ | e₂
  · rw [hsum_pair _ e₁ fun p hp1 hp2 ↦ by
      simp [sectorBasisMatrix, symBasisVec_apply, hp1, hp2]]
    by_cases he : e₁ = e₂
    · subst he
      have hne : ω.toSymLiftVert e₁ ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e₁) :=
        (liftInvolutionIntrinsic_ne_self G _).symm
      simp [sectorBasisMatrix, symBasisVec_apply, hne, hne.symm]
      norm_num
    · obtain ⟨h1, h2, h3, h4⟩ := hdisj_orbit he
      simp [sectorBasisMatrix, symBasisVec_apply, he, h1, h2, h3, h4]
  · rw [hsum_pair _ e₁ fun p hp1 hp2 ↦ by
      simp [sectorBasisMatrix, symBasisVec_apply, hp1, hp2]]
    by_cases he : e₁ = e₂
    · subst he
      have hne : ω.toSymLiftVert e₁ ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e₁) :=
        (liftInvolutionIntrinsic_ne_self G _).symm
      simp [sectorBasisMatrix, symBasisVec_apply, antisymBasisVec_apply, hne, hne.symm]
    · obtain ⟨h1, h2, h3, h4⟩ := hdisj_orbit he
      simp [sectorBasisMatrix, symBasisVec_apply, antisymBasisVec_apply, h1, h2, h3, h4]
  · rw [hsum_pair _ e₁ fun p hp1 hp2 ↦ by
      simp [sectorBasisMatrix, antisymBasisVec_apply, hp1, hp2]]
    by_cases he : e₁ = e₂
    · subst he
      have hne : ω.toSymLiftVert e₁ ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e₁) :=
        (liftInvolutionIntrinsic_ne_self G _).symm
      simp [sectorBasisMatrix, symBasisVec_apply, antisymBasisVec_apply, hne, hne.symm]
    · obtain ⟨h1, h2, h3, h4⟩ := hdisj_orbit he
      simp [sectorBasisMatrix, symBasisVec_apply, antisymBasisVec_apply, h1, h2, h3, h4]
  · rw [hsum_pair _ e₁ fun p hp1 hp2 ↦ by
      simp [sectorBasisMatrix, antisymBasisVec_apply, hp1, hp2]]
    by_cases he : e₁ = e₂
    · subst he
      have hne : ω.toSymLiftVert e₁ ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e₁) :=
        (liftInvolutionIntrinsic_ne_self G _).symm
      simp [sectorBasisMatrix, antisymBasisVec_apply, hne, hne.symm]
      norm_num
    · obtain ⟨h1, h2, h3, h4⟩ := hdisj_orbit he
      simp [sectorBasisMatrix, antisymBasisVec_apply, he, h1, h2, h3, h4]

theorem sectorBasisMatrix_mul_transpose (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq (SymLiftVert G)] (ω : EdgeOrientation G) :
    sectorBasisMatrix G ω * (sectorBasisMatrix G ω)ᵀ = (2 : ℝ) • 1 := by
  classical
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply]
  obtain ⟨ep, hep_eq, hp_or⟩ := ω.exists_edge_eq_or_eq_involution p
  have hzero_off : ∀ (f : G.edgeSet → ℝ),
      (∀ e, e ≠ ep → f e = 0) → ∑ e : G.edgeSet, f e = f ep := by
    intro f hz
    exact Finset.sum_eq_single ep (fun e _ hne ↦ hz e hne)
      (fun habs ↦ False.elim (habs (Finset.mem_univ ep)))
  have hp_off : ∀ {e : G.edgeSet}, e ≠ ep →
      p ≠ ω.toSymLiftVert e ∧ p ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e) := by
    intro e hne
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact hne ((Subtype.ext (ω.mk_eq e)).symm.trans hep_eq)
    · rintro rfl
      exact hne ((Subtype.ext (Sym2.eq_swap.trans (ω.mk_eq e))).symm.trans hep_eq)
  rw [hzero_off _ (fun e hne ↦ by
        obtain ⟨h1, h2⟩ := hp_off hne
        simp [sectorBasisMatrix, symBasisVec_apply, h1, h2]),
      hzero_off _ (fun e hne ↦ by
        obtain ⟨h1, h2⟩ := hp_off hne
        simp [sectorBasisMatrix, antisymBasisVec_apply, h1, h2])]
  simp only [Matrix.transpose_apply, sectorBasisMatrix, Matrix.of_apply, symBasisVec_apply,
    antisymBasisVec_apply, smul_eq_mul]
  have hne_inv : liftInvolutionIntrinsic G (ω.toSymLiftVert ep) ≠ ω.toSymLiftVert ep :=
    liftInvolutionIntrinsic_ne_self G _
  rcases hp_or with hp1 | hp2
  · have hp_ne2 : p ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert ep) := by
      rw [hp1]; exact hne_inv.symm
    rw [ite_eq_left hp1, ite_eq_right hp_ne2]
    by_cases hq1 : q = ω.toSymLiftVert ep
    · have hpq : p = q := hp1.trans hq1.symm
      rw [ite_eq_left hq1, ite_eq_left hpq]
      norm_num
    · have hpq : p ≠ q := fun h ↦ hq1 (h.symm.trans hp1)
      rw [ite_eq_right hq1, ite_eq_right hpq]
      by_cases hq2 : q = liftInvolutionIntrinsic G (ω.toSymLiftVert ep)
      · rw [ite_eq_left hq2]
        norm_num
      · rw [ite_eq_right hq2]
        norm_num
  · have hp_ne1 : p ≠ ω.toSymLiftVert ep := by
      rw [hp2]; exact hne_inv
    rw [ite_eq_right hp_ne1, ite_eq_left hp2]
    by_cases hq1 : q = ω.toSymLiftVert ep
    · have hpq : p ≠ q := fun h ↦ hp_ne1 (h.trans hq1)
      have hq2 : q ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert ep) := hq1 ▸ hne_inv.symm
      rw [ite_eq_left hq1, ite_eq_right hq2, ite_eq_right hpq]
      norm_num
    · rw [ite_eq_right hq1]
      by_cases hq2 : q = liftInvolutionIntrinsic G (ω.toSymLiftVert ep)
      · have hpq : p = q := hp2.trans hq2.symm
        rw [ite_eq_left hq2, ite_eq_left hpq]
        norm_num
      · have hpq : p ≠ q := fun h ↦ hq2 (h.symm.trans hp2)
        rw [ite_eq_right hq2, ite_eq_right hpq]
        norm_num

/-- Block diagonalization of `(symmetricLiftIntrinsic G).adjMatrix ℝ` into `G.lineGraph.adjMatrix ℝ`
and `(antisymSignedGraph G ω).adjMatrix ℝ`. -/
theorem blockDiag_adjMatrix_symmetricLiftIntrinsic [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    (ω : EdgeOrientation G) :
    ((1 / 2 : ℝ) • (sectorBasisMatrix G ω)ᵀ) *
        (symmetricLiftIntrinsic G).adjMatrix ℝ * sectorBasisMatrix G ω =
      Matrix.fromBlocks (G.lineGraph.adjMatrix ℝ) 0 0 ((antisymSignedGraph G ω).adjMatrix ℝ) := by
  let P := sectorBasisMatrix G ω
  let B := Matrix.fromBlocks (G.lineGraph.adjMatrix ℝ) 0 0 ((antisymSignedGraph G ω).adjMatrix ℝ)
  have hAP : (symmetricLiftIntrinsic G).adjMatrix ℝ * P = P * B := by
    ext p k
    cases k with
    | inl e =>
      have hLHS : ((symmetricLiftIntrinsic G).adjMatrix ℝ * P) p (.inl e) =
          ((symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ symBasisVec ω e) p := rfl
      have hRHS : (P * B) p (.inl e) =
          (∑ f : G.edgeSet, (G.lineGraph.adjMatrix ℝ f e) • symBasisVec ω f) p := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_apply]
        simp [P, B, sectorBasisMatrix, mul_comm]
      rw [hLHS, hRHS, adjMatrix_symmetricLiftIntrinsic_mulVec_symBasisVec]
    | inr e =>
      have hLHS : ((symmetricLiftIntrinsic G).adjMatrix ℝ * P) p (.inr e) =
          ((symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ antisymBasisVec ω e) p := rfl
      have hRHS : (P * B) p (.inr e) =
          (∑ f : G.edgeSet,
            ((antisymSignedGraph G ω).adjMatrix ℝ f e) • antisymBasisVec ω f) p := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_apply]
        simp [P, B, sectorBasisMatrix, mul_comm]
      rw [hLHS, hRHS, adjMatrix_symmetricLiftIntrinsic_mulVec_antisymBasisVec]
  calc
    ((1 / 2 : ℝ) • Pᵀ) * (symmetricLiftIntrinsic G).adjMatrix ℝ * P
      = ((1 / 2 : ℝ) • Pᵀ) * ((symmetricLiftIntrinsic G).adjMatrix ℝ * P) := Matrix.mul_assoc _ _ _
    _ = ((1 / 2 : ℝ) • Pᵀ) * (P * B) := by rw [hAP]
    _ = ((1 / 2 : ℝ) • (Pᵀ * P)) * B := by rw [← Matrix.mul_assoc, Matrix.smul_mul]
    _ = ((1 / 2 : ℝ) • ((2 : ℝ) • (1 : Matrix _ _ ℝ))) * B := by
          rw [transpose_mul_sectorBasisMatrix G ω]
    _ = B := by rw [smul_smul]; norm_num

private lemma det_X_smul_one (K R : Type*) [Fintype K] [DecidableEq K] [CommRing R] :
    ((Polynomial.X : R[X]) • (1 : Matrix K K R[X])).det = Polynomial.X ^ Fintype.card K := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]

/-- Rectangular Schur characteristic polynomial identity over any commutative ring `R`:
`(A * B).charpoly * X ^ |N| = X ^ |M| * (B * A).charpoly`. -/
theorem charpoly_mul_mul_X_pow {M N R : Type*} [Fintype M] [DecidableEq M] [Fintype N]
    [DecidableEq N] [CommRing R] (A : Matrix M N R) (B : Matrix N M R) :
    (A * B).charpoly * Polynomial.X ^ Fintype.card N =
      Polynomial.X ^ Fintype.card M * (B * A).charpoly := by
  let AX : Matrix M N R[X] := A.map Polynomial.C
  let BX : Matrix N M R[X] := B.map Polynomial.C
  let XM : Matrix M M R[X] := (Polynomial.X : R[X]) • 1
  let XN : Matrix N N R[X] := (Polynomial.X : R[X]) • 1
  let U : Matrix (M ⊕ N) (M ⊕ N) R[X] := Matrix.fromBlocks XM (-AX) 0 1
  let W : Matrix (M ⊕ N) (M ⊕ N) R[X] := Matrix.fromBlocks 1 AX BX XN
  have hUW : U * W = Matrix.fromBlocks (A * B).charmatrix 0 BX XN := by
    dsimp only [U, W]
    rw [Matrix.fromBlocks_multiply]
    have h11 : XM * 1 + -AX * BX = (A * B).charmatrix := by
      rw [Matrix.mul_one, Matrix.neg_mul, ← sub_eq_add_neg, ← Matrix.map_mul]
      ext i j
      by_cases hij : i = j <;> simp [XM, Matrix.charmatrix, hij]
    have h12 : XM * AX + -AX * XN = 0 := by
      ext i j
      simp [XM, XN]
    rw [h11, h12, Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.zero_mul, Matrix.one_mul,
      zero_add]
  have hWU : W * U = Matrix.fromBlocks XM 0 (BX * XM) (B * A).charmatrix := by
    dsimp only [U, W]
    rw [Matrix.fromBlocks_multiply]
    have h12' : (1 : Matrix M M R[X]) * -AX + AX * (1 : Matrix N N R[X]) = 0 := by simp
    have h22 : BX * -AX + XN * 1 = (B * A).charmatrix := by
      rw [Matrix.mul_neg, Matrix.mul_one, add_comm, ← sub_eq_add_neg, ← Matrix.map_mul]
      ext i j
      by_cases hij : i = j <;> simp [XN, Matrix.charmatrix, hij]
    rw [h12', h22]
    simp only [Matrix.one_mul, Matrix.mul_zero, add_zero]
  calc
    (A * B).charpoly * Polynomial.X ^ Fintype.card N
      = (Matrix.fromBlocks (A * B).charmatrix 0 BX XN).det := by
          rw [Matrix.det_fromBlocks_zero₁₂, Matrix.charpoly]
          dsimp only [XN]
          rw [det_X_smul_one N R]
    _ = (U * W).det := by rw [← hUW]
    _ = (W * U).det := by rw [Matrix.det_mul, Matrix.det_mul, mul_comm]
    _ = Polynomial.X ^ Fintype.card M * (B * A).charpoly := by
          rw [hWU, Matrix.det_fromBlocks_zero₁₂, Matrix.charpoly]
          dsimp only [XM]
          rw [det_X_smul_one M R]

private lemma charpoly_mul_comm_sq {K : Type*} [Fintype K] [DecidableEq K]
    (A B : Matrix K K ℝ) :
    (A * B).charpoly = (B * A).charpoly := by
  have h := charpoly_mul_mul_X_pow A B
  rw [mul_comm (Polynomial.X ^ Fintype.card K)] at h
  exact mul_right_cancel₀ ((Polynomial.monic_X_pow (Fintype.card K)).ne_zero) h

/-- Characteristic polynomial factorization of `symmetricLift G` into symmetric and antisymmetric
sectors. -/
theorem charpoly_symmetricLift_eq_mul [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [Fintype G.bipartiteDoubleCover.edgeSet] [DecidableEq G.bipartiteDoubleCover.edgeSet]
    [DecidableRel (symmetricLift G).Adj] [DecidableRel G.lineGraph.Adj]
    (ω : EdgeOrientation G) :
    ((symmetricLift G).adjMatrix ℝ).charpoly =
      (G.lineGraph.adjMatrix ℝ).charpoly * (antisymSignedGraph G ω).charpoly := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : Fintype V := Fintype.ofFinite V
  let P := sectorBasisMatrix G ω
  let Q := (1 / 2 : ℝ) • Pᵀ
  have hPQ : P * Q = 1 := by
    dsimp [Q, P]
    rw [Matrix.mul_smul, sectorBasisMatrix_mul_transpose G ω, smul_smul]
    norm_num
  have hQP : Q * P = 1 := by
    dsimp [Q, P]
    rw [Matrix.smul_mul, transpose_mul_sectorBasisMatrix G ω, smul_smul]
    norm_num
  let eCard : SymLiftVert G ≃ G.edgeSet ⊕ G.edgeSet :=
    Fintype.equivOfCardEq (by
      have htr : (P * Q).trace = (Q * P).trace := Matrix.trace_mul_comm P Q
      rw [hPQ, hQP, Matrix.trace_one, Matrix.trace_one] at htr
      exact Nat.cast_inj.mp htr)
  let P_sq : Matrix (SymLiftVert G) (SymLiftVert G) ℝ := P.submatrix id eCard
  let Q_sq : Matrix (SymLiftVert G) (SymLiftVert G) ℝ := Q.submatrix eCard id
  have hPQ_sq : P_sq * Q_sq = 1 := by
    ext p q
    rw [Matrix.mul_apply, ← congrFun (congrFun hPQ p) q, Matrix.mul_apply]
    exact eCard.sum_comp fun k ↦ P p k * Q k q
  have hconj :
      Q_sq * (symmetricLiftIntrinsic G).adjMatrix ℝ * P_sq =
        (Matrix.fromBlocks (G.lineGraph.adjMatrix ℝ) 0 0
          ((antisymSignedGraph G ω).adjMatrix ℝ)).submatrix eCard eCard := by
    ext p q
    exact congrFun (congrFun (blockDiag_adjMatrix_symmetricLiftIntrinsic G ω)
      (eCard p)) (eCard q)
  have hsim : (Q_sq * (symmetricLiftIntrinsic G).adjMatrix ℝ * P_sq).charpoly =
      ((symmetricLiftIntrinsic G).adjMatrix ℝ).charpoly := by
    rw [Matrix.mul_assoc, charpoly_mul_comm_sq Q_sq _, Matrix.mul_assoc, hPQ_sq, Matrix.mul_one]
  rw [(symmetricLiftIsoIntrinsic G).charpoly_adjMatrix_eq ℝ, ← hsim, hconj]
  change ((Matrix.fromBlocks (G.lineGraph.adjMatrix ℝ) 0 0
      ((antisymSignedGraph G ω).adjMatrix ℝ)).reindex eCard.symm eCard.symm).charpoly = _
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
    (antisymSignedGraph G ω).charpoly_eq_charpoly]

/-- **Theorem 8 (`\label{thm:spectral-decomposition}`, Spectral decomposition via symmetric and
antisymmetric sectors)**:
For any finite simple undirected graph `G` and any edge orientation `ω`, the real adjacency
spectrum multiset of `symmetricLift G` ($\mathrm{HL}'_2(G)$) equals the multiset sum (union with
multiplicities) of `G.lineGraph.spectrumMultiset` and `(antisymSignedGraph G ω).spectrumMultiset`.
-/
theorem spectrumMultiset_symmetricLift_eq_add [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [Fintype G.bipartiteDoubleCover.edgeSet] [DecidableEq G.bipartiteDoubleCover.edgeSet]
    [DecidableRel (symmetricLift G).Adj] [DecidableRel G.lineGraph.Adj]
    (ω : EdgeOrientation G) :
    (symmetricLift G).spectrumMultiset =
      G.lineGraph.spectrumMultiset + (antisymSignedGraph G ω).spectrumMultiset := by
  rw [SimpleGraph.spectrumMultiset_def, SimpleGraph.spectrumMultiset_def,
    SignedGraph.spectrumMultiset_def, charpoly_symmetricLift_eq_mul G ω]
  have hm₁ : (G.lineGraph.adjMatrix ℝ).charpoly.Monic := Matrix.charpoly_monic _
  have hm₂ : (antisymSignedGraph G ω).charpoly.Monic := (antisymSignedGraph G ω).monic_charpoly
  exact Polynomial.roots_mul (hm₁.mul hm₂).ne_zero

end SpectralDecomposition

/-! ### 2. Regular Spectrum (Theorem 9), Second Eigenvalue (Theorem 10), and Corollary 3 -/

section RegularSpectrumAndGap

private lemma unoriented_incMatrix_products {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    let B_inc : Matrix V G.edgeSet ℝ := (G.incMatrix ℝ).submatrix id Subtype.val
    B_inc * B_incᵀ = (d : ℝ) • 1 + G.adjMatrix ℝ ∧
      B_incᵀ * B_inc = G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1 := by
  classical
  intro B_inc
  have hB_apply : ∀ (x : V) (e : G.edgeSet),
      B_inc x e = if x ∈ e.1 then (1 : ℝ) else 0 := by
    intro x e
    have hmem : (e.1 ∈ G.incidenceSet x) ↔ (x ∈ e.1) := by
      change (e.1 ∈ G.edgeSet ∧ x ∈ e.1) ↔ x ∈ e.1
      exact and_iff_right e.2
    simp only [B_inc, Matrix.submatrix_apply, id_eq, incMatrix_apply']
    exact if_congr hmem rfl rfl
  refine ⟨?_, ?_⟩
  · ext u v
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases huv : u = v
    · subst huv
      simp only [Matrix.transpose_apply, hB_apply, G.loopless.irrefl u, ↓reduceIte, add_zero,
        smul_eq_mul, mul_one]
      have hsq : ∀ e : G.edgeSet,
          (if u ∈ e.1 then (1 : ℝ) else 0) * (if u ∈ e.1 then 1 else 0) =
            if e ∈ starClique G u then 1 else 0 := by
        intro e
        rw [if_congr (mem_starClique_iff G u e) rfl rfl]
        by_cases hu : u ∈ e.1 <;> simp [hu]
      simp_rw [hsq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp [card_starClique_eq_degree G u, hreg u]
    · simp only [huv, ↓reduceIte, smul_zero, zero_add]
      by_cases hadj : G.Adj u v
      · let e₀ : G.edgeSet := ⟨s(u, v), hadj⟩
        rw [Finset.sum_eq_single e₀]
        · simp [Matrix.transpose_apply, hB_apply, e₀, hadj]
        · intro e _ hne
          simp only [Matrix.transpose_apply, hB_apply]
          have hnot : ¬ (u ∈ e.1 ∧ v ∈ e.1) := by
            rintro ⟨hu, hv⟩
            exact hne (Subtype.ext ((Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩))
          by_cases hu : u ∈ e.1
          · have hv : v ∉ e.1 := fun hv ↦ hnot ⟨hu, hv⟩
            simp [hu, hv]
          · simp [hu]
        · intro habs
          exact False.elim (habs (Finset.mem_univ e₀))
      · simp only [hadj, ↓reduceIte]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        simp only [Matrix.transpose_apply, hB_apply]
        have hnot : ¬ (u ∈ e.1 ∧ v ∈ e.1) := by
          rintro ⟨hu, hv⟩
          have heq := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
          apply hadj
          rw [← G.mem_edgeSet, ← heq]
          exact e.2
        by_cases hu : u ∈ e.1
        · have hv : v ∉ e.1 := fun hv ↦ hnot ⟨hu, hv⟩
          simp [hu, hv]
        · simp [hu]
  · ext e f
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      SimpleGraph.adjMatrix_apply]
    let ω := EdgeOrientation.arbitrary G
    by_cases hef : e = f
    · subst hef
      simp only [lineGraph_adj_iff_exists, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
        zero_add, smul_eq_mul, mul_one, Matrix.transpose_apply, hB_apply, ite_mul, one_mul,
        zero_mul]
      have hpair : (Finset.univ.filter fun v : V ↦ v ∈ e.1) = {ω.tail e, ω.head e} := by
        ext v
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ v),
          ← ω.mk_tail_head e, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      have hmem_t : ω.tail e ∈ e.1 := by rw [← ω.mk_tail_head e]; exact Sym2.mem_mk_left _ _
      have hmem_h : ω.head e ∈ e.1 := by rw [← ω.mk_tail_head e]; exact Sym2.mem_mk_right _ _
      rw [← Finset.sum_filter, hpair, Finset.sum_pair (ω.tail_ne_head e),
        ite_eq_left hmem_t, ite_eq_left hmem_h]
      norm_num
    · simp only [hef, ↓reduceIte, smul_zero, add_zero]
      by_cases hadj : G.lineGraph.Adj e f
      · simp only [hadj, ↓reduceIte]
        obtain ⟨-, z₀, hz₀e, hz₀f⟩ := lineGraph_adj_iff_exists.mp hadj
        have huniq : ∀ v : V, v ∈ e.1 ∧ v ∈ f.1 → v = z₀ := by
          rintro v ⟨hve, hvf⟩
          by_contra hvz
          have he_eq : e.1 = s(v, z₀) := (Sym2.mem_and_mem_iff hvz).mp ⟨hve, hz₀e⟩
          have hf_eq : f.1 = s(v, z₀) := (Sym2.mem_and_mem_iff hvz).mp ⟨hvf, hz₀f⟩
          exact hef (Subtype.ext (he_eq.trans hf_eq.symm))
        rw [Finset.sum_eq_single z₀]
        · simp [Matrix.transpose_apply, hB_apply, hz₀e, hz₀f]
        · intro v _ hvz
          simp only [Matrix.transpose_apply, hB_apply]
          have hnot : ¬ (v ∈ e.1 ∧ v ∈ f.1) := fun h ↦ hvz (huniq v h)
          by_cases hve : v ∈ e.1
          · have hvf : v ∉ f.1 := fun hvf ↦ hnot ⟨hve, hvf⟩
            simp [hve, hvf]
          · simp [hve]
        · intro habs
          exact False.elim (habs (Finset.mem_univ z₀))
      · simp only [hadj, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp only [Matrix.transpose_apply, hB_apply]
        have hnot : ¬ (v ∈ e.1 ∧ v ∈ f.1) := fun ⟨h1, h2⟩ ↦
          hadj (lineGraph_adj_iff_exists.mpr ⟨hef, v, h1, h2⟩)
        by_cases hve : v ∈ e.1
        · have hvf : v ∉ f.1 := fun hvf ↦ hnot ⟨hve, hvf⟩
          simp [hve, hvf]
        · simp [hve]

private lemma orientedIncMatrix_mul_transpose_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : EdgeOrientation G) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    orientedIncMatrix G ω * (orientedIncMatrix G ω)ᵀ = (d : ℝ) • 1 - G.adjMatrix ℝ := by
  classical
  ext u v
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
     SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp only [G.loopless.irrefl u, ↓reduceIte, sub_zero, smul_eq_mul, mul_one,
      Matrix.transpose_apply, orientedIncMatrix_apply]
    have hsq : ∀ e : G.edgeSet,
        ((if u = ω.tail e then (1 : ℝ) else 0) - (if u = ω.head e then 1 else 0)) *
          ((if u = ω.tail e then 1 else 0) - (if u = ω.head e then 1 else 0)) =
        if e ∈ starClique G u then 1 else 0 := by
      intro e
      have hiff : e ∈ starClique G u ↔ u = ω.tail e ∨ u = ω.head e := by
        rw [mem_starClique_iff, ← ω.mk_tail_head e, Sym2.mem_iff]
      rw [if_congr hiff rfl rfl]
      have hne := ω.tail_ne_head e
      by_cases h1 : u = ω.tail e <;> by_cases h2 : u = ω.head e
      · exact False.elim (hne (h1.symm.trans h2))
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1)]
        norm_num
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]
        norm_num
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
        norm_num
    simp_rw [hsq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp [card_starClique_eq_degree G u, hreg u]
  · simp only [huv, ↓reduceIte, smul_zero, zero_sub]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      let e₀ : G.edgeSet := ⟨s(u, v), hadj⟩
      rw [Finset.sum_eq_single e₀]
      · simp only [Matrix.transpose_apply, orientedIncMatrix_apply]
        have hmk : s(ω.tail e₀, ω.head e₀) = s(u, v) := ω.mk_tail_head e₀
        rcases Sym2.eq_iff.mp hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]
          have hne := ω.tail_ne_head e₀
          simp [hne, hne.symm]
        · rw [← h1, ← h2]
          have hne := ω.tail_ne_head e₀
          simp [hne, hne.symm]
      · intro e _ hne
        simp only [Matrix.transpose_apply, orientedIncMatrix_apply]
        have hnot : ¬ (u ∈ e.1 ∧ v ∈ e.1) := by
          rintro ⟨hu, hv⟩
          exact hne (Subtype.ext ((Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩))
        have hu_iff : u = ω.tail e ∨ u = ω.head e ↔ u ∈ e.1 := by
          rw [← ω.mk_tail_head e, Sym2.mem_iff]
        have hv_iff : v = ω.tail e ∨ v = ω.head e ↔ v ∈ e.1 := by
          rw [← ω.mk_tail_head e, Sym2.mem_iff]
        by_cases hu : u ∈ e.1
        · have hv : v ∉ e.1 := fun hv ↦ hnot ⟨hu, hv⟩
          have hv' : ¬ (v = ω.tail e ∨ v = ω.head e) := mt hv_iff.mp hv
          rw [not_or] at hv'
          simp [hv'.1, hv'.2]
        · have hu' : ¬ (u = ω.tail e ∨ u = ω.head e) := mt hu_iff.mp hu
          rw [not_or] at hu'
          simp [hu'.1, hu'.2]
      · intro habs
        exact False.elim (habs (Finset.mem_univ e₀))
    · simp only [hadj, ↓reduceIte, neg_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      simp only [Matrix.transpose_apply, orientedIncMatrix_apply]
      have hnot : ¬ (u ∈ e.1 ∧ v ∈ e.1) := by
        rintro ⟨hu, hv⟩
        have heq := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
        apply hadj
        rw [← G.mem_edgeSet, ← heq]
        exact e.2
      have hu_iff : u = ω.tail e ∨ u = ω.head e ↔ u ∈ e.1 := by
        rw [← ω.mk_tail_head e, Sym2.mem_iff]
      have hv_iff : v = ω.tail e ∨ v = ω.head e ↔ v ∈ e.1 := by
        rw [← ω.mk_tail_head e, Sym2.mem_iff]
      by_cases hu : u ∈ e.1
      · have hv : v ∉ e.1 := fun hv ↦ hnot ⟨hu, hv⟩
        have hv' : ¬ (v = ω.tail e ∨ v = ω.head e) := mt hv_iff.mp hv
        rw [not_or] at hv'
        simp [hv'.1, hv'.2]
      · have hu' : ¬ (u = ω.tail e ∨ u = ω.head e) := mt hu_iff.mp hu
        rw [not_or] at hu'
        simp [hu'.1, hu'.2]

theorem roots_X_sub_C_pow_eq (a : ℝ) (k : ℕ) :
    ((Polynomial.X - Polynomial.C a) ^ k).roots = Multiset.replicate k a := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm1 : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    have hm2 : ((Polynomial.X - Polynomial.C a) ^ m).Monic := hm1.pow m
    rw [pow_succ', Polynomial.roots_mul (hm1.mul hm2).ne_zero, Polynomial.roots_X_sub_C, ih,
      Multiset.replicate_succ, Multiset.singleton_add]

private lemma charpoly_comp_X_add_C {K : Type*} [Fintype K] [DecidableEq K]
    (M : Matrix K K ℝ) (c : ℝ) :
    ((M + c • 1).charpoly).comp (Polynomial.X + Polynomial.C c) = M.charpoly := by
  let evalHom : ℝ[X] →+* ℝ[X] :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C c)
  change evalHom (M + c • 1).charmatrix.det = M.charmatrix.det
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [evalHom, Matrix.charmatrix, hij, Polynomial.eval₂_sub,
    Polynomial.eval₂_X, Polynomial.eval₂_C]

private lemma charpoly_c_smul_one_add_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c s : ℝ) :
    (((c • (1 : Matrix V V ℝ) + s • G.adjMatrix ℝ).charpoly).comp
        (Polynomial.X + Polynomial.C 2)).roots =
      Finset.univ.val.map fun i ↦ c - 2 + s * G.adjEigenvalues i := by
  have hmat : c • (1 : Matrix V V ℝ) + s • G.adjMatrix ℝ =
      (s • G.adjMatrix ℝ + (c - 2) • 1) + (2 : ℝ) • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hmat, charpoly_comp_X_add_C]
  let hH := G.isHermitian_adjMatrix_real
  let U : Matrix V V ℝ := ↑hH.eigenvectorUnitary
  have hU_inv : (star U) * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_inv' : U * (star U) = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hdiag_A : (star U) * G.adjMatrix ℝ * U = Matrix.diagonal hH.eigenvalues := by
    calc
      (star U) * G.adjMatrix ℝ * U
        = (star U) * (U * Matrix.diagonal hH.eigenvalues * star U) * U := by
            nth_rw 1 [hH.spectral_theorem]
            rfl
      _ = ((star U * U) * Matrix.diagonal hH.eigenvalues) * (star U * U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hH.eigenvalues := by
            rw [hU_inv, Matrix.one_mul, Matrix.mul_one]
  have hconj :
      (star U) * (s • G.adjMatrix ℝ + (c - 2) • 1) * U =
        Matrix.diagonal (fun v : V ↦ c - 2 + s * hH.eigenvalues v) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hdiag_A,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_inv]
    ext u v
    by_cases huv : u = v <;> simp [huv, add_comm]
  have hsim : ((star U) * (s • G.adjMatrix ℝ + (c - 2) • 1) * U).charpoly =
      (s • G.adjMatrix ℝ + (c - 2) • 1).charpoly := by
    rw [Matrix.mul_assoc, charpoly_mul_comm_sq (star U) _, Matrix.mul_assoc, hU_inv',
      Matrix.mul_one]
  rw [← hsim, hconj, Matrix.charpoly_diagonal]
  have hroots_prod : ∀ (S : Finset V) (f : V → ℝ),
      (∏ v ∈ S, (Polynomial.X - Polynomial.C (f v))).roots = S.val.map f := by
    intro S f
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a S ha ih =>
      have hm : (∏ v ∈ S, (Polynomial.X - Polynomial.C (f v))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun v _ ↦ Polynomial.monic_X_sub_C _
      rw [Finset.prod_cons,
        Polynomial.roots_mul (((Polynomial.monic_X_sub_C (f a)).mul hm).ne_zero),
        Polynomial.roots_X_sub_C, ih, Finset.cons_val, Multiset.map_cons, Multiset.singleton_add]
  rw [hroots_prod]
  have hmap_eq : Finset.univ.val.map hH.eigenvalues =
      Finset.univ.val.map G.adjEigenvalues := by
    have h1 : (G.adjMatrix ℝ).charpoly.roots = Finset.univ.val.map hH.eigenvalues := by
      have hsimA : ((star U) * G.adjMatrix ℝ * U).charpoly = (G.adjMatrix ℝ).charpoly := by
        rw [Matrix.mul_assoc, charpoly_mul_comm_sq (star U) _, Matrix.mul_assoc, hU_inv',
          Matrix.mul_one]
      rw [← hsimA, hdiag_A, Matrix.charpoly_diagonal, hroots_prod]
    rw [← h1, G.roots_charpoly_adjMatrix_real]
  calc
    Finset.univ.val.map (fun v ↦ c - 2 + s * hH.eigenvalues v)
      = (Finset.univ.val.map hH.eigenvalues).map (fun x ↦ c - 2 + s * x) :=
          (Multiset.map_map (fun x : ℝ ↦ c - 2 + s * x) hH.eigenvalues Finset.univ.val).symm
    _ = (Finset.univ.val.map G.adjEigenvalues).map (fun x ↦ c - 2 + s * x) := by rw [hmap_eq]
    _ = Finset.univ.val.map (fun i ↦ c - 2 + s * G.adjEigenvalues i) :=
          Multiset.map_map (fun x : ℝ ↦ c - 2 + s * x) G.adjEigenvalues Finset.univ.val

/-- **Universal Regular-Lift Spectral Identity** (valid for **all** `d : ℕ`, including `d = 0, 1`):
for any finite `d`-regular simple graph `G` on `V`, adding `2 * |V|` copies of `-2` to
`(symmetricLift G).spectrumMultiset` yields `{d - 2 + λ_i} + {d - 2 - λ_i} + (-2)^{× |V| d}`. -/
theorem spectrumMultiset_symmetricLift_add_replicate_regular {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.bipartiteDoubleCover.edgeSet] [DecidableEq G.bipartiteDoubleCover.edgeSet]
    [DecidableRel (symmetricLift G).Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (symmetricLift G).spectrumMultiset + Multiset.replicate (2 * Fintype.card V) (-2) =
      (Finset.univ.val.map fun i ↦ (d : ℝ) - 2 + G.adjEigenvalues i) +
      (Finset.univ.val.map fun i ↦ (d : ℝ) - 2 - G.adjEigenvalues i) +
      Multiset.replicate (Fintype.card V * d) (-2) := by
  let _ : DecidableRel G.lineGraph.Adj := Classical.decRel G.lineGraph.Adj
  let ω := EdgeOrientation.arbitrary G
  let n := Fintype.card V
  let m := Fintype.card G.edgeSet
  have h2m : 2 * m = n * d := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : V, G.degree v = n * d := by simp [n, hreg.degree_eq]
    have hm_eq : G.edgeFinset.card = m :=
      G.edgeFinset_card.trans (Fintype.card_congr (Equiv.refl _))
    rw [hsum, hm_eq] at hhand
    exact hhand.symm
  have hroots_X_add_two : ∀ k : ℕ,
      ((Polynomial.X + Polynomial.C (2 : ℝ)) ^ k).roots = Multiset.replicate k (-2) := by
    intro k
    have hrew : (Polynomial.X + Polynomial.C (2 : ℝ)) = Polynomial.X - Polynomial.C (-2 : ℝ) := by
      simp [sub_eq_add_neg]
    rw [hrew, roots_X_sub_C_pow_eq]
  let B_inc : Matrix V G.edgeSet ℝ := (G.incMatrix ℝ).submatrix id Subtype.val
  obtain ⟨hBBt, hBtB⟩ := unoriented_incMatrix_products G hreg
  have hpoly_sym := congrArg (fun p : ℝ[X] ↦ p.comp (Polynomial.X + Polynomial.C 2))
    (charpoly_mul_mul_X_pow B_inc B_incᵀ)
  dsimp only [B_inc] at hpoly_sym
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hpoly_sym
  rw [hBBt, hBtB, charpoly_comp_X_add_C] at hpoly_sym
  have hm_pow : ∀ k : ℕ, ((Polynomial.X + Polynomial.C (2 : ℝ)) ^ k).Monic := fun k ↦ by
    have hrew : (Polynomial.X + Polynomial.C (2 : ℝ)) = Polynomial.X - Polynomial.C (-2 : ℝ) := by
      simp [sub_eq_add_neg]
    rw [hrew]
    exact (Polynomial.monic_X_sub_C (-2 : ℝ)).pow k
  have hm_sym_lhs : (((d : ℝ) • (1 : Matrix V V ℝ) + (1 : ℝ) • G.adjMatrix ℝ).charpoly.comp
      (Polynomial.X + Polynomial.C 2)).Monic :=
    (Matrix.charpoly_monic _).comp (by
      have hrew : (Polynomial.X + Polynomial.C (2 : ℝ)) =
          Polynomial.X - Polynomial.C (-2 : ℝ) := by
        simp [sub_eq_add_neg]
      rw [hrew]; exact Polynomial.monic_X_sub_C _) (by
      have hrew : (Polynomial.X + Polynomial.C (2 : ℝ)) =
          Polynomial.X - Polynomial.C (-2 : ℝ) := by
        simp [sub_eq_add_neg]
      rw [hrew, Polynomial.natDegree_X_sub_C]; decide)
  have hsym_spec :
      G.lineGraph.spectrumMultiset + Multiset.replicate n (-2) =
        (Finset.univ.val.map fun i ↦ (d : ℝ) - 2 + G.adjEigenvalues i) +
          Multiset.replicate m (-2) := by
    have hroots := congrArg Polynomial.roots hpoly_sym
    have h1 : (d : ℝ) • (1 : Matrix V V ℝ) + G.adjMatrix ℝ =
        (d : ℝ) • 1 + (1 : ℝ) • G.adjMatrix ℝ := by simp
    rw [h1] at hroots
    rw [Polynomial.roots_mul ((hm_sym_lhs.mul (hm_pow m)).ne_zero),
      Polynomial.roots_mul (((hm_pow n).mul (Matrix.charpoly_monic _)).ne_zero),
      hroots_X_add_two, hroots_X_add_two,
      charpoly_c_smul_one_add_adjMatrix G (d : ℝ) 1] at hroots
    simp only [one_mul, SimpleGraph.spectrumMultiset_def] at hroots ⊢
    rw [add_comm _ (Multiset.replicate n (-2)), ← hroots]
  let D_inc := orientedIncMatrix G ω
  have hDDt := orientedIncMatrix_mul_transpose_regular G ω hreg
  have hDtD := transpose_mul_orientedIncMatrix G ω
  have hpoly_anti := congrArg (fun p : ℝ[X] ↦ p.comp (Polynomial.X + Polynomial.C 2))
    (charpoly_mul_mul_X_pow D_inc D_incᵀ)
  dsimp only [D_inc] at hpoly_anti
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hpoly_anti
  rw [hDDt, hDtD, charpoly_comp_X_add_C] at hpoly_anti
  have hm_anti_lhs : (((d : ℝ) • (1 : Matrix V V ℝ) + (-1 : ℝ) • G.adjMatrix ℝ).charpoly.comp
      (Polynomial.X + Polynomial.C 2)).Monic :=
    (Matrix.charpoly_monic _).comp (by
      have hrew : (Polynomial.X + Polynomial.C (2 : ℝ)) =
          Polynomial.X - Polynomial.C (-2 : ℝ) := by
        simp [sub_eq_add_neg]
      rw [hrew]; exact Polynomial.monic_X_sub_C _) (by
      have hrew : (Polynomial.X + Polynomial.C (2 : ℝ)) =
          Polynomial.X - Polynomial.C (-2 : ℝ) := by
        simp [sub_eq_add_neg]
      rw [hrew, Polynomial.natDegree_X_sub_C]; decide)
  have hanti_spec :
      (antisymSignedGraph G ω).spectrumMultiset + Multiset.replicate n (-2) =
        (Finset.univ.val.map fun i ↦ (d : ℝ) - 2 - G.adjEigenvalues i) +
          Multiset.replicate m (-2) := by
    have hroots := congrArg Polynomial.roots hpoly_anti
    have h1 : (d : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ =
        (d : ℝ) • 1 + (-1 : ℝ) • G.adjMatrix ℝ := by
      ext i j; simp [sub_eq_add_neg]
    rw [h1] at hroots
    rw [Polynomial.roots_mul ((hm_anti_lhs.mul (hm_pow m)).ne_zero),
      Polynomial.roots_mul (((hm_pow n).mul (Matrix.charpoly_monic _)).ne_zero),
      hroots_X_add_two, hroots_X_add_two,
      charpoly_c_smul_one_add_adjMatrix G (d : ℝ) (-1)] at hroots
    rw [SignedGraph.spectrumMultiset_def, (antisymSignedGraph G ω).charpoly_eq_charpoly,
      add_comm _ (Multiset.replicate n (-2)), ← hroots]
    congr 1
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    ring
  rw [spectrumMultiset_symmetricLift_eq_add G ω]
  have hrep_2n : Multiset.replicate (2 * n) (-2 : ℝ) =
      Multiset.replicate n (-2) + Multiset.replicate n (-2) := by
    rw [two_mul, Multiset.replicate_add]
  have hrep_nd : Multiset.replicate (n * d) (-2 : ℝ) =
      Multiset.replicate m (-2) + Multiset.replicate m (-2) := by
    rw [← h2m, two_mul, Multiset.replicate_add]
  calc
    G.lineGraph.spectrumMultiset + (antisymSignedGraph G ω).spectrumMultiset +
        Multiset.replicate (2 * n) (-2)
      = (G.lineGraph.spectrumMultiset + Multiset.replicate n (-2)) +
          ((antisymSignedGraph G ω).spectrumMultiset + Multiset.replicate n (-2)) := by
          rw [hrep_2n]; ac_rfl
    _ = ((Finset.univ.val.map fun i ↦ (d : ℝ) - 2 + G.adjEigenvalues i) +
          Multiset.replicate m (-2)) +
        ((Finset.univ.val.map fun i ↦ (d : ℝ) - 2 - G.adjEigenvalues i) +
          Multiset.replicate m (-2)) := by
          rw [hsym_spec, hanti_spec]
    _ = (Finset.univ.val.map fun i ↦ (d : ℝ) - 2 + G.adjEigenvalues i) +
        (Finset.univ.val.map fun i ↦ (d : ℝ) - 2 - G.adjEigenvalues i) +
        Multiset.replicate (n * d) (-2) := by
          rw [hrep_nd]; ac_rfl

/-- **Theorem 9 (`\label{thm:regular-spectrum}`, Explicit Spectrum of the Symmetric Lift for
Regular Graphs, sharp `2 ≤ d` form)**:
Let `G` be a finite simple `d`-regular graph on `n = Fintype.card V` vertices with `2 ≤ d`
(necessary when `n > 0`; see `Counterexamples.lean` for `d = 0, 1`). Then
$$\mathrm{Spec}(\mathrm{HL}'_2(G)) = \{d - 2 + \lambda_i\}_{i=1}^n \cup
  \{d - 2 - \lambda_i\}_{i=1}^n \cup \{-2\}^{\times n(d - 2)}.$$ -/
theorem spectrumMultiset_symmetricLift_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.bipartiteDoubleCover.edgeSet] [DecidableEq G.bipartiteDoubleCover.edgeSet]
    [DecidableRel (symmetricLift G).Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    (symmetricLift G).spectrumMultiset =
      (Finset.univ.val.map fun i ↦ (d : ℝ) - 2 + G.adjEigenvalues i) +
      (Finset.univ.val.map fun i ↦ (d : ℝ) - 2 - G.adjEigenvalues i) +
      Multiset.replicate (Fintype.card V * (d - 2)) (-2) := by
  have huniv := spectrumMultiset_symmetricLift_add_replicate_regular G hreg
  have hsplit : Fintype.card V * d = Fintype.card V * (d - 2) + 2 * Fintype.card V := by
    have : d = (d - 2) + 2 := by omega
    nth_rw 1 [this]
    ring
  rw [hsplit, Multiset.replicate_add, ← add_assoc] at huniv
  exact add_right_cancel huniv

/-- Any connected non-bipartite `d`-regular finite graph automatically satisfies `3 ≤ |V|`,
`2 ≤ d`, and `2 ≤ |V(HL'₂(G))|`. -/
theorem three_le_card_and_two_le_deg_of_connected_not_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected)
    (hnbip : ¬ G.IsBipartite) (hreg : G.IsRegularOfDegree d) :
    3 ≤ Fintype.card V ∧ 2 ≤ d ∧ 2 ≤ Fintype.card G.bipartiteDoubleCover.edgeSet := by
  classical
  have hn3 : 3 ≤ Fintype.card V := by
    by_contra! hle2
    have hbip : G.IsBipartite := by
      let eqv := Fintype.equivFin V
      refine ⟨Coloring.mk (fun v ↦ ⟨(eqv v).val, by have := (eqv v).isLt; omega⟩) ?_⟩
      intro u v huv heq
      have hval : (eqv u).val = (eqv v).val := congrArg (Fin.val : Fin 2 → ℕ) heq
      exact G.ne_of_adj huv (eqv.injective (Fin.ext hval))
    exact hnbip hbip
  have hd2 : 2 ≤ d := by
    by_contra! hlt2
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · have hbip : G.IsBipartite := by
        refine ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun {u v} huv _ ↦ ?_⟩
        have h0 := hreg u
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero] at h0
        exact False.elim (Finset.notMem_empty v (h0 ▸ (G.mem_neighborFinset u v).mpr huv))
      exact hnbip hbip
    · obtain ⟨u₀⟩ := hconn.nonempty
      have hcard1 : (G.neighborFinset u₀).card = 1 := by
        rw [G.card_neighborFinset_eq_degree, hreg u₀]
      obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hcard1
      have huv₀ : G.Adj u₀ v₀ :=
        (G.mem_neighborFinset u₀ v₀).mp (hv₀_eq ▸ Finset.mem_singleton_self v₀)
      have hv₀_nb : G.neighborFinset v₀ = {u₀} := by
        have hc1 : (G.neighborFinset v₀).card = 1 := by
          rw [G.card_neighborFinset_eq_degree, hreg v₀]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
        have hu_mem : u₀ ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ u₀).mpr huv₀.symm
        rw [hw, Finset.mem_singleton] at hu_mem
        exact hu_mem ▸ hw
      have hwalk_sub : ∀ {x y : V}, G.Walk x y → x ∈ ({u₀, v₀} : Finset V) →
          y ∈ ({u₀, v₀} : Finset V) := by
        intro x y p
        induction p with
        | nil => exact id
        | @cons a b _ hab _ ih =>
          intro ha
          apply ih
          rcases Finset.mem_insert.mp ha with ha_u | ha'
          · rw [ha_u] at hab
            have hb : b = v₀ := Finset.mem_singleton.mp
              (hv₀_eq ▸ (G.mem_neighborFinset u₀ b).mpr hab)
            simp [hb]
          · have ha_v : a = v₀ := Finset.mem_singleton.mp ha'
            rw [ha_v] at hab
            have hb : b = u₀ := Finset.mem_singleton.mp
              (hv₀_nb ▸ (G.mem_neighborFinset v₀ b).mpr hab)
            simp [hb]
      have huniv_sub : (Finset.univ : Finset V) ⊆ {u₀, v₀} := by
        intro w _
        obtain ⟨p⟩ := hconn.preconnected u₀ w
        exact hwalk_sub p (by simp)
      have hle2 : Fintype.card V ≤ 2 :=
        (Finset.card_le_card huniv_sub).trans (Finset.card_insert_le u₀ {v₀})
      omega
  have hlift2 : 2 ≤ Fintype.card G.bipartiteDoubleCover.edgeSet := by
    have h2m : 2 * G.edgeFinset.card = Fintype.card V * d := by
      have hhand := G.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : V, G.degree v = Fintype.card V * d := by simp [hreg.degree_eq]
      omega
    rw [card_symmetricLift_vert G, h2m]
    nlinarith
  exact ⟨hn3, hd2, hlift2⟩

/-- Second-largest real adjacency eigenvalue $\lambda_2(H)$ of a finite graph with `2 ≤ |W|`. -/
noncomputable def secondAdjEigenvalue {W : Type*} [Fintype W] (H : SimpleGraph W)
    (h2 : 2 ≤ Fintype.card W) : ℝ := by
  classical
  exact H.adjEigenvalues ⟨1, h2⟩

theorem secondAdjEigenvalue_def {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (h2 : 2 ≤ Fintype.card W) :
    secondAdjEigenvalue H h2 = H.adjEigenvalues ⟨1, h2⟩ := by
  classical
  dsimp [secondAdjEigenvalue]
  congr!

/-- Adjacency spectral gap $\mathrm{Gap}(H) = \mathrm{deg} - \lambda_2(H)$. -/
noncomputable def adjSpectralGap {W : Type*} [Fintype W] (H : SimpleGraph W) (deg : ℕ)
    (h2 : 2 ≤ Fintype.card W) : ℝ :=
  (deg : ℝ) - secondAdjEigenvalue H h2

theorem adjSpectralGap_def {W : Type*} [Fintype W] (H : SimpleGraph W) (deg : ℕ)
    (h2 : 2 ≤ Fintype.card W) :
    adjSpectralGap H deg h2 = (deg : ℝ) - secondAdjEigenvalue H h2 :=
  rfl

/-- **Theorem 10 (`\label{thm:lift-second-eigenvalue}`, Second eigenvalue and spectral gap of the
symmetric lift)**:
Let `G` be a connected, non-bipartite, `d`-regular finite simple graph on `n = Fintype.card V`
vertices. Then `symmetricLift G` is connected and `(2 * d - 2)`-regular, with second-largest
adjacency eigenvalue
$$\lambda_2(\mathrm{HL}'_2(G)) = \max\{d - 2 + \lambda_2(G),\; d - 2 - \lambda_n(G)\}$$
and adjacency spectral gap
$$\mathrm{Gap}(\mathrm{HL}'_2(G)) = \min\{d - \lambda_2(G),\; d + \lambda_n(G)\}.$$ -/
theorem secondAdjEigenvalue_and_gap_symmetricLift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hconn : G.Connected) (hnbip : ¬ G.IsBipartite) (hreg : G.IsRegularOfDegree d) :
    let hbounds := three_le_card_and_two_le_deg_of_connected_not_isBipartite hconn hnbip hreg
    let hn2 : 2 ≤ Fintype.card V := by omega
    let hlast : Fintype.card V - 1 < Fintype.card V := by omega
    (symmetricLift G).Connected ∧
      (symmetricLift G).IsRegularOfDegree (2 * d - 2) ∧
      secondAdjEigenvalue (symmetricLift G) hbounds.2.2 =
        max ((d : ℝ) - 2 + secondAdjEigenvalue G hn2)
          ((d : ℝ) - 2 - G.adjEigenvalues ⟨Fintype.card V - 1, hlast⟩) ∧
      adjSpectralGap (symmetricLift G) (2 * d - 2) hbounds.2.2 =
        min ((d : ℝ) - secondAdjEigenvalue G hn2)
          ((d : ℝ) + G.adjEigenvalues ⟨Fintype.card V - 1, hlast⟩) := by
  intro hbounds hn2 hlast
  obtain ⟨hn3, hd2, hlift2⟩ := hbounds
  let _ : DecidableRel (symmetricLift G).Adj := Classical.decRel _
  have : Nonempty V := hconn.nonempty
  have hne_edge : G.edgeSet.Nonempty := by
    obtain ⟨u₀⟩ := hconn.nonempty
    have hpos : 0 < (G.neighborFinset u₀).card := by
      rw [G.card_neighborFinset_eq_degree, hreg u₀]; omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
    exact ⟨s(u₀, v₀), (G.mem_neighborFinset u₀ v₀).mp hv₀⟩
  have hL_conn : (symmetricLift G).Connected :=
    symmetricLift_connected_of_not_isBipartite hconn hne_edge hnbip
  have hL_reg : (symmetricLift G).IsRegularOfDegree (2 * d - 2) :=
    isRegularOfDegree_symmetricLift G hreg
  have hspec := spectrumMultiset_symmetricLift_regular G hreg hd2
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let j₀ : Fin (Fintype.card G.bipartiteDoubleCover.edgeSet) := ⟨0, by omega⟩
  let j₁ : Fin (Fintype.card G.bipartiteDoubleCover.edgeSet) := ⟨1, hlift2⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, hn2⟩
  let iₙ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, hlast⟩
  have hlam0 : G.adjEigenvalues i₀ = (d : ℝ) := hreg.adjEigenvalues_zero_eq_of_regular
  have htop_val : ((2 * d - 2 : ℕ) : ℝ) = 2 * (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hμ0 : (symmetricLift G).adjEigenvalues j₀ = 2 * (d : ℝ) - 2 := by
    have : Nonempty G.bipartiteDoubleCover.edgeSet := hL_conn.nonempty
    rw [hL_reg.adjEigenvalues_zero_eq_of_regular, htop_val]
  let S_lhs := (Finset.univ.erase j₀).val.map (symmetricLift G).adjEigenvalues
  let S_rhs := ((Finset.univ.erase i₀).val.map fun i ↦ (d : ℝ) - 2 + G.adjEigenvalues i) +
    (Finset.univ.val.map fun i ↦ (d : ℝ) - 2 - G.adjEigenvalues i) +
    Multiset.replicate (Fintype.card V * (d - 2)) (-2)
  have hS_eq : S_lhs = S_rhs := by
    have hlhs_cons : (symmetricLift G).spectrumMultiset = (2 * (d : ℝ) - 2) ::ₘ S_lhs := by
      rw [(symmetricLift G).spectrumMultiset_eq_map_adjEigenvalues]
      have huniv_j :
          (Finset.univ : Finset (Fin (Fintype.card G.bipartiteDoubleCover.edgeSet))).val =
            j₀ ::ₘ (Finset.univ.erase j₀).val :=
        (Finset.erase_val Finset.univ j₀) ▸
          (Multiset.cons_erase (Finset.mem_univ j₀)).symm
      rw [huniv_j, Multiset.map_cons, hμ0]
    have hrhs_cons :
        (Finset.univ.val.map fun i ↦ (d : ℝ) - 2 + G.adjEigenvalues i) +
          (Finset.univ.val.map fun i ↦ (d : ℝ) - 2 - G.adjEigenvalues i) +
          Multiset.replicate (Fintype.card V * (d - 2)) (-2) =
        (2 * (d : ℝ) - 2) ::ₘ S_rhs := by
      have huniv_i : (Finset.univ : Finset (Fin (Fintype.card V))).val =
          i₀ ::ₘ (Finset.univ.erase i₀).val :=
        (Finset.erase_val Finset.univ i₀) ▸
          (Multiset.cons_erase (Finset.mem_univ i₀)).symm
      rw [huniv_i, Multiset.map_cons, hlam0,
        show (d : ℝ) - 2 + (d : ℝ) = 2 * (d : ℝ) - 2 by ring]
      simp [S_rhs, Multiset.cons_add]
    rw [hlhs_cons, hrhs_cons] at hspec
    exact (Multiset.cons_inj_right _).mp hspec
  let M_max := max ((d : ℝ) - 2 + G.adjEigenvalues i₁) ((d : ℝ) - 2 - G.adjEigenvalues iₙ)
  have hμ1_le_lhs : ∀ x ∈ S_lhs, x ≤ (symmetricLift G).adjEigenvalues j₁ := by
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j ∈ Finset.univ.erase j₀ := hj
    have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj').1
    have hj_ge : j₁ ≤ j := Fin.le_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hj_ne (Fin.ext h0))
    exact (symmetricLift G).adjEigenvalues_antitone hj_ge
  have hμ1_mem_lhs : (symmetricLift G).adjEigenvalues j₁ ∈ S_lhs :=
    Multiset.mem_map.mpr ⟨j₁,
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne one_ne_zero, Finset.mem_univ j₁⟩, rfl⟩
  have hM_mem_rhs : M_max ∈ S_rhs := by
    rcases max_choice ((d : ℝ) - 2 + G.adjEigenvalues i₁) ((d : ℝ) - 2 - G.adjEigenvalues iₙ)
      with h1 | h2
    · dsimp only [M_max]
      rw [h1]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_map.mpr ⟨i₁,
          Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne one_ne_zero, Finset.mem_univ i₁⟩, rfl⟩))))
    · dsimp only [M_max]
      rw [h2]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_map.mpr ⟨iₙ, Finset.mem_univ iₙ, rfl⟩))))
  have hrhs_le_M : ∀ x ∈ S_rhs, x ≤ M_max := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx12 | hx_rep
    · rcases Multiset.mem_add.mp hx12 with hx1 | hx2
      · rw [Multiset.mem_map] at hx1
        obtain ⟨i, hi, rfl⟩ := hx1
        have hi' : i ∈ Finset.univ.erase i₀ := hi
        have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi').1
        have hi_ge : i₁ ≤ i := Fin.le_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hi_ne (Fin.ext h0))
        have hle := G.adjEigenvalues_antitone hi_ge
        exact (by linarith : (d : ℝ) - 2 + G.adjEigenvalues i ≤
          (d : ℝ) - 2 + G.adjEigenvalues i₁).trans (le_max_left _ _)
      · rw [Multiset.mem_map] at hx2
        obtain ⟨i, -, rfl⟩ := hx2
        have hi_le : i ≤ iₙ := Fin.le_def.mpr (by dsimp [iₙ]; omega)
        have hle := G.adjEigenvalues_antitone hi_le
        exact (by linarith : (d : ℝ) - 2 - G.adjEigenvalues i ≤
          (d : ℝ) - 2 - G.adjEigenvalues iₙ).trans (le_max_right _ _)
    · have hx_eq : x = -2 := Multiset.eq_of_mem_replicate hx_rep
      rw [hx_eq]
      have hle_d : G.adjEigenvalues iₙ ≤ (d : ℝ) := by
        rw [← hlam0]
        exact G.adjEigenvalues_antitone (Fin.zero_le iₙ)
      exact (by linarith : (-2 : ℝ) ≤ (d : ℝ) - 2 - G.adjEigenvalues iₙ).trans (le_max_right _ _)
  have hsecond_eq : (symmetricLift G).adjEigenvalues j₁ = M_max :=
    le_antisymm (hrhs_le_M _ (hS_eq ▸ hμ1_mem_lhs)) (hμ1_le_lhs _ (hS_eq.symm ▸ hM_mem_rhs))
  have h2_final : secondAdjEigenvalue (symmetricLift G) hlift2 =
      max ((d : ℝ) - 2 + secondAdjEigenvalue G hn2) ((d : ℝ) - 2 - G.adjEigenvalues iₙ) := by
    rw [secondAdjEigenvalue_def, secondAdjEigenvalue_def, hsecond_eq]
  refine ⟨hL_conn, ?_, h2_final, ?_⟩
  · intro x
    convert hL_reg x
  · rw [adjSpectralGap_def, htop_val, h2_final]
    rcases le_total ((d : ℝ) - 2 + secondAdjEigenvalue G hn2)
        ((d : ℝ) - 2 - G.adjEigenvalues iₙ) with hle | hge
    · have hmin :
          (d : ℝ) + G.adjEigenvalues iₙ ≤ (d : ℝ) - secondAdjEigenvalue G hn2 := by linarith
      rw [max_eq_right hle, min_eq_right hmin]
      ring
    · have hmin :
          (d : ℝ) - secondAdjEigenvalue G hn2 ≤ (d : ℝ) + G.adjEigenvalues iₙ := by linarith
      rw [max_eq_left hge, min_eq_left hmin]
      ring

/-- **Corollary 3 (`\label{cor:lift-ramanujan-type}`, Ramanujan-type input, general `θ` bound)**:
If `G` is a connected, non-bipartite, `d`-regular graph satisfying `|λ_i(G)| ≤ θ` for all
nontrivial eigenvalues (`i ≥ 1`), then
`λ₂(HL'₂(G)) ≤ d - 2 + θ`, `Gap(HL'₂(G)) ≥ d - θ`, and
`Gap(HL'₂(G)) / (2d - 2) ≥ (d - θ) / (2d - 2)`. -/
theorem ramanujan_type_lift_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {θ : ℝ}
    (hconn : G.Connected) (hnbip : ¬ G.IsBipartite) (hreg : G.IsRegularOfDegree d)
    (hθ : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ θ) :
    let hbounds := three_le_card_and_two_le_deg_of_connected_not_isBipartite hconn hnbip hreg
    secondAdjEigenvalue (symmetricLift G) hbounds.2.2 ≤ (d : ℝ) - 2 + θ ∧
      (d : ℝ) - θ ≤ adjSpectralGap (symmetricLift G) (2 * d - 2) hbounds.2.2 ∧
      ((d : ℝ) - θ) / ((2 * d - 2 : ℕ) : ℝ) ≤
        adjSpectralGap (symmetricLift G) (2 * d - 2) hbounds.2.2 / ((2 * d - 2 : ℕ) : ℝ) := by
  intro hbounds
  obtain ⟨hn3, hd2, hlift2⟩ := hbounds
  have hn2 : 2 ≤ Fintype.card V := by omega
  have hlast : Fintype.card V - 1 < Fintype.card V := by omega
  obtain ⟨-, -, hlam2, -⟩ := secondAdjEigenvalue_and_gap_symmetricLift hconn hnbip hreg
  have h1 : secondAdjEigenvalue G hn2 ≤ θ := by
    rw [secondAdjEigenvalue_def]
    exact (le_abs_self _).trans (hθ ⟨1, hn2⟩ Nat.one_pos)
  have h2 : -G.adjEigenvalues ⟨Fintype.card V - 1, hlast⟩ ≤ θ :=
    (neg_le_abs _).trans (hθ ⟨Fintype.card V - 1, hlast⟩ (show 0 < Fintype.card V - 1 by omega))
  have hup : secondAdjEigenvalue (symmetricLift G) hlift2 ≤ (d : ℝ) - 2 + θ := by
    rw [hlam2]
    exact max_le (by linarith) (by linarith)
  have htop_val : ((2 * d - 2 : ℕ) : ℝ) = 2 * (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hgap : (d : ℝ) - θ ≤ adjSpectralGap (symmetricLift G) (2 * d - 2) hlift2 := by
    rw [adjSpectralGap_def, htop_val]
    linarith
  have hpos_deg : (0 : ℝ) < ((2 * d - 2 : ℕ) : ℝ) := by
    rw [htop_val]
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    linarith
  exact ⟨hup, hgap, div_le_div_of_nonneg_right hgap hpos_deg.le⟩

/-- **Corollary 3 (`\label{cor:lift-ramanujan-type}`, Ramanujan specialization)**:
If `G` is a non-bipartite `d`-regular Ramanujan graph (`G.IsRamanujan d`), then
`λ₂(HL'₂(G)) ≤ d - 2 + 2√(d - 1)` and `Gap(HL'₂(G)) ≥ d - 2√(d - 1)`. -/
theorem ramanujan_symmetricLift_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hram : G.IsRamanujan d) (hnbip : ¬ G.IsBipartite) :
    let hbounds := three_le_card_and_two_le_deg_of_connected_not_isBipartite
      hram.connected hnbip hram.isRegularOfDegree
    secondAdjEigenvalue (symmetricLift G) hbounds.2.2 ≤
        (d : ℝ) - 2 + 2 * Real.sqrt ((d : ℝ) - 1) ∧
      (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1) ≤
        adjSpectralGap (symmetricLift G) (2 * d - 2) hbounds.2.2 := by
  let _ : DecidableEq V := Classical.decEq V
  have hexp := hram.isSpectralExpander_of_not_isBipartite hnbip
  have h := ramanujan_type_lift_bounds hram.connected hnbip hram.isRegularOfDegree
    (fun _ hi ↦ hexp.abs_adjEigenvalues_le hi)
  exact ⟨h.1, h.2.1⟩

end RegularSpectrumAndGap

end Papers.arxiv_2507_23231
