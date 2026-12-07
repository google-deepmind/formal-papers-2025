module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Sone, Akram Touil, Kenji Maeda, Paola
   Cappellaro, Sebastian Deffner, "No-go theorem for environment-assisted invariance in
   non-unitary dynamics", arXiv:2503.10400 (v3), https://arxiv.org/abs/2503.10400, DOI:
   https://doi.org/10.1088/1367-2630/ade46f. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10400.Defs
public import Papers.arxiv_2503_10400.UnitaryEnvariance
public import Papers.arxiv_2503_10400.PreliminaryLemma

import Papers.arxiv_2503_10400.ExampleDFS
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Bipartite No-Go Theorem and Subspace Unitarity

Formalization of Section 3.1 (`\label{sec:bipartite}`, Theorem 1) and Appendix C
(`\label{app:theorem1}`) of `arXiv:2503.10400v3` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), without external megatheorems.

## Main declarations

- `Papers.«arxiv-2503.10400».isBlockUpperTriangularKraus_of_isEnvariancePair`,
  `Papers.«arxiv-2503.10400».isBlockUpperTriangularKraus_right_of_isEnvariancePair`,
  `Papers.«arxiv-2503.10400».actsUnitarilyOnSubspace_of_isBlockUpperTriangularKraus`,
  `Papers.«arxiv-2503.10400».theorem1_repaired_subspace_unitary`,
  `Papers.«arxiv-2503.10400».isEnvariancePair_pure_iff_subspace_unitary`.
- `Papers.«arxiv-2503.10400».isDirectSumDFSKraus_iff_subspace_comp_zero`,
  `Papers.«arxiv-2503.10400».isLiteralDFSOperation_of_channel_invariant_comp`,
  `Papers.«arxiv-2503.10400».fullRank_envariance_unitary`,
  `Papers.«arxiv-2503.10400».classicalMixedState`, `Papers.«arxiv-2503.10400».dephasingChannel`,
  `Papers.«arxiv-2503.10400».classicalState_dephasing_witness`.
- `Papers.«arxiv-2503.10400».cePsi`, `Papers.«arxiv-2503.10400».ceBasis`,
  `Papers.«arxiv-2503.10400».ceKraus`, `Papers.«arxiv-2503.10400».ceChannel`,
  `Papers.«arxiv-2503.10400».counterexample_literal_theorem1_witness`,
  `Papers.«arxiv-2503.10400».counterexample_literal_theorem1`,
  `Papers.«arxiv-2503.10400».counterexample_app_c_kroneckerDelta_and_krausRank`.

## Source correspondence

Corresponds to `outputFinal.tex` (`arXiv:2503.10400v3`):
Section 3.1 (lines 379–427) and Appendix C (lines 813–912).

## Formalization notes

1. Theorem 1 (`\label{theorem1}`) and Eq. `(409)` (`\label{eq:DFS_S}`) claim that every
   envariance channel takes the direct-sum DFS form `(√p_μ U_d) ⊕ γ_μ` when
   `d ≤ min (dim S) (dim E)`. When `d < min (dim S) (dim E)`, relaxation from `S_d^⊥` into `S_d`
   is allowed (`IsBlockUpperTriangularKraus`), formalized sharply in
   `theorem1_repaired_subspace_unitary` and refuted in `counterexample_literal_theorem1`.
2. Appendix C Eqs. `(881)` (`\label{app:eq:KroneckerDelta1}`), `(889)`
   (`\label{app:eq:trace_unitary}`), and `(899)` (`\label{app:eq:M=1}`) are false even for DFS
   operations, as witnessed by the paper's own Section 5 example in
   `counterexample_app_c_kroneckerDelta_and_krausRank`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10400

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

open QuantumInformation

/-! ### Section 1: Block Upper-Triangular Kraus and Subspace Unitarity Characterization -/

section SubspaceUnitarity

private lemma ofMatrix_symm_sum {ι m n : Type*} (s : Finset ι) (F : ι → CStarMatrix m n ℂ) :
    CStarMatrix.ofMatrix.symm (∑ i ∈ s, F i) = ∑ i ∈ s, CStarMatrix.ofMatrix.symm (F i) := by
  ext a b; simp [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]

private lemma ofMatrix_symm_mul_rect {l m n : Type*} [Fintype m]
    (M : CStarMatrix l m ℂ) (N : CStarMatrix m n ℂ) :
    CStarMatrix.ofMatrix.symm (M * N) =
      CStarMatrix.ofMatrix.symm M * CStarMatrix.ofMatrix.symm N := by
  ext a b; simp [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, Matrix.mul_apply]

private lemma ofMatrix_symm_conjTranspose {m n : Type*} (M : CStarMatrix m n ℂ) :
    CStarMatrix.ofMatrix.symm M.conjTranspose = (CStarMatrix.ofMatrix.symm M)ᴴ := by ext a b; rfl

private lemma ofMatrix_symm_one {n : Type*} [DecidableEq n] :
    CStarMatrix.ofMatrix.symm (1 : CStarMatrix n n ℂ) = 1 := by ext a b; rfl

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma forall_eq_zero_of_sum_mul_conjTranspose_eq_zero {ι m n : Type*} [Fintype ι]
    [Fintype n] {A : ι → Matrix m n ℂ} (h : ∑ μ : ι, A μ * (A μ)ᴴ = 0) :
    ∀ μ, A μ = 0 := fun μ ↦ by
  ext i j
  have hdiag : ∑ ν : ι, ∑ k : n, ‖A ν i k‖ ^ 2 = 0 := by
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
      Complex.zero_re, Complex.re_sum, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re] using
      congrArg (fun M : Matrix m m ℂ ↦ (M i i).re) h
  have hμ := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ ↦
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _).mp hdiag μ (Finset.mem_univ μ)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hμ j (Finset.mem_univ j)))

private lemma eq_zero_of_mul_conjTranspose_eq_zero {m n : Type*} [Fintype n]
    {B : Matrix m n ℂ} (h : B * Bᴴ = 0) : B = 0 :=
  forall_eq_zero_of_sum_mul_conjTranspose_eq_zero (A := fun _ : Unit ↦ B) (by simpa using h) ()

private lemma diagonal_mul_inv_eq_one {d : ℕ} {c : Fin d → ℂ} (hc : ∀ k, c k ≠ 0) :
    Matrix.diagonal c * Matrix.diagonal (fun k ↦ (c k)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; ext a b
  by_cases hab : a = b
  · subst hab; simp [mul_inv_cancel₀ (hc a)]
  · simp [hab]

private lemma transpose_mul_starEntrywise_of_cols {e : Type*} {d : ℕ} [Fintype e]
    {V_E : Matrix e (Fin d) ℂ} (hVE : IsOrthonormalCols V_E) :
    V_Eᵀ * starEntrywise V_E = 1 := by
  calc V_Eᵀ * starEntrywise V_E = V_Eᵀ * (V_Eᴴ)ᵀ := by congr 1; ext a b; simp
    _ = (V_Eᴴ * V_E)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = 1 := by rw [isOrthonormalCols_iff.mp hVE, Matrix.transpose_one]

private lemma bipartiteMatrix_smul {s e : Type*} (c : ℂ) (ψ : s × e → ℂ) :
    bipartiteMatrix (c • ψ) = c • bipartiteMatrix ψ := by ext i j; simp [bipartiteMatrix_apply]

private lemma kronecker_schrodingerKraus_id_pureState {ι s e : Type*} [Fintype ι]
    [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e] (Γ : ι → Matrix s s ℂ)
    (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1) (ψ : s × e → ℂ) :
    intermediateLeft (CStarMatrix.pureState ψ) (schrodingerKrausQuantumChannel Γ hΓ) =
      ∑ μ : ι, CStarMatrix.pureState ((Γ μ ⊗ₖ (1 : Matrix e e ℂ)) *ᵥ ψ) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; rw [intermediateLeft_def]
  change ((schrodingerKrausQuantumChannel Γ hΓ).toCP.kronecker
      (QuantumChannel.id e).toCP (CStarMatrix.pureState ψ)) (a₁, a₂) (b₁, b₂) = _
  rw [CompletelyPositiveMap.kronecker_def, CompletelyPositiveMap.kroneckerLinearMap_apply]
  have hS (i₁ j₁ : s) : (schrodingerKrausQuantumChannel Γ hΓ).toCP
      (CStarMatrix.stdBasis i₁ j₁) a₁ b₁ = ∑ μ : ι, Γ μ a₁ i₁ * star (Γ μ b₁ j₁) := by
    rw [QuantumChannel.toCP_apply, schrodingerKrausQuantumChannel_apply, CStarMatrix.ofMatrix_apply]
    simp only [Matrix.sum_apply, CStarMatrix.stdBasis_def, Equiv.symm_apply_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, ite_and]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_eq_single j₁ (fun _ _ h ↦ by simp [h.symm]) (by simp),
      Finset.sum_eq_single i₁ (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
  have hE (i₂ j₂ : e) : (QuantumChannel.id e).toCP (CStarMatrix.stdBasis i₂ j₂) a₂ b₂ =
      if a₂ = i₂ ∧ b₂ = j₂ then 1 else 0 := by
    rw [QuantumChannel.toCP_apply, QuantumChannel.id_apply, CStarMatrix.stdBasis_def,
      CStarMatrix.ofMatrix_apply, Matrix.single_apply]; simp [eq_comm]
  simp_rw [hS, hE]
  simp only [CStarMatrix.pureState_apply, CStarMatrix.sum_apply, Matrix.mulVec, dotProduct,
    Matrix.kronecker_apply, Fintype.sum_prod_type]
  have hinner (i₁ j₁ : s) : (∑ i₂ : e, ∑ j₂ : e, ψ (i₁, i₂) * star (ψ (j₁, j₂)) *
        (∑ μ : ι, Γ μ a₁ i₁ * star (Γ μ b₁ j₁)) * (if a₂ = i₂ ∧ b₂ = j₂ then (1 : ℂ) else 0)) =
      ∑ μ : ι, (Γ μ a₁ i₁ * ψ (i₁, a₂)) * star (Γ μ b₁ j₁ * ψ (j₁, b₂)) := by
    rw [Finset.sum_eq_single a₂ (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm hi), mul_zero]) (by simp),
      Finset.sum_eq_single b₂ (fun _ _ hj ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.symm hj), mul_zero]) (by simp)]
    simp only [and_self, ↓reduceIte, mul_one, Finset.mul_sum, star_mul']
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hinner]
  have hs (μ : ι) (c : s) (d : e) : (∑ x : s, ∑ y : e, Γ μ c x *
      (1 : Matrix e e ℂ) d y * ψ (x, y)) = ∑ x : s, Γ μ c x * ψ (x, d) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.sum_eq_single d (fun _ _ hy ↦ by simp [hy.symm]) (by simp)]; simp
  rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [hs μ a₁ a₂, hs μ b₁ b₂, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_sum, Finset.mul_sum]

private lemma pureState_eq_pureState_iff_phase {n : Type*} [Fintype n] {ψ φ : n → ℂ}
    (hψ : IsUnitVec ψ) (h : CStarMatrix.pureState φ = CStarMatrix.pureState ψ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ φ = ω • ψ := by
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : n, ψ p₀ ≠ 0 := by_contra fun hall ↦ by
    push Not at hall; have hsum := isUnitVec_iff.mp hψ; simp [hall] at hsum
  have hdiag := congrArg (fun Z : CStarMatrix n n ℂ ↦ (Z p₀ p₀).re) h
  simp only [CStarMatrix.pureState_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re] at hdiag
  let ω : ℂ := φ p₀ / ψ p₀
  have hω_norm : ‖ω‖ = 1 := by
    simp [ω, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdiag, hp₀]
  have hω_mul : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; simp
  refine ⟨ω, hω_norm, funext fun p ↦ ?_⟩
  have hp := congrArg (fun Z : CStarMatrix n n ℂ ↦ Z p p₀) h
  simp only [CStarMatrix.pureState_apply] at hp
  rw [(div_mul_cancel₀ (φ p₀) hp₀).symm, star_mul'] at hp
  have hp' : φ p * star ω = ψ p :=
    mul_right_cancel₀ (star_ne_zero.mpr hp₀) (by linear_combination hp)
  calc φ p = (φ p * star ω) * ω := by rw [mul_assoc, mul_comm (star ω) ω, hω_mul, mul_one]
    _ = (ω • ψ) p := by rw [hp']; simp [mul_comm]

private lemma isSchmidtDecomp_swap {s e : Type*} [Fintype s] [Fintype e] {d : ℕ}
    {ψ : s × e → ℂ} {c : Fin d → ℂ} {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E) :
    IsSchmidtDecomp (fun p : e × s ↦ ψ (p.2, p.1)) c V_E V_S := by
  obtain ⟨hVS, hVE, hc, hbm⟩ := isSchmidtDecomp_iff.mp hsch
  refine isSchmidtDecomp_iff.mpr ⟨hVE, hVS, hc, ?_⟩
  have htr : bipartiteMatrix (fun p : e × s ↦ ψ (p.2, p.1)) = (bipartiteMatrix ψ)ᵀ := by
    ext j i; simp [bipartiteMatrix_apply]
  rw [htr, hbm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma isEnvariancePair_swap {s e : Type*} [Fintype s] [Fintype e]
    {ψ : s × e → ℂ} {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E) :
    IsEnvariancePair (CStarMatrix.pureState fun p : e × s ↦ ψ (p.2, p.1)) Φ_E Φ_S := by
  classical
  let ψ' : e × s → ℂ := fun p ↦ ψ (p.2, p.1)
  rw [isEnvariancePair_iff]; ext a b
  have hswap : ((Φ_E.kronecker Φ_S) (CStarMatrix.pureState ψ')) a b =
      ((Φ_S.kronecker Φ_E) (CStarMatrix.pureState ψ)) (a.2, a.1) (b.2, b.1) := by
    change (Φ_E.toCP.kronecker Φ_S.toCP (CStarMatrix.pureState ψ')) a b =
      (Φ_S.toCP.kronecker Φ_E.toCP (CStarMatrix.pureState ψ)) (a.2, a.1) (b.2, b.1)
    rw [CompletelyPositiveMap.kronecker_def, CompletelyPositiveMap.kroneckerLinearMap_apply,
      CompletelyPositiveMap.kronecker_def, CompletelyPositiveMap.kroneckerLinearMap_apply]
    rw [show (∑ i₁ : e, ∑ j₁ : e, ∑ i₂ : s, ∑ j₂ : s, CStarMatrix.pureState ψ' (i₁, i₂) (j₁, j₂) *
          Φ_E.toCP (CStarMatrix.stdBasis i₁ j₁) a.1 b.1 *
          Φ_S.toCP (CStarMatrix.stdBasis i₂ j₂) a.2 b.2) =
        ∑ i₁ : e, ∑ j₁ : e, ∑ i₂ : s, ∑ j₂ : s, CStarMatrix.pureState ψ (i₂, i₁) (j₂, j₁) *
          Φ_S.toCP (CStarMatrix.stdBasis i₂ j₂) a.2 b.2 *
          Φ_E.toCP (CStarMatrix.stdBasis i₁ j₁) a.1 b.1 from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
        fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp only [CStarMatrix.pureState_apply, ψ']; ring]
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  rw [hswap, isEnvariancePair_iff.mp henv]; rfl

private lemma kraus_mul_basis_of_blocks {n : Type*} {d : ℕ} [Fintype n] [DecidableEq n]
    {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V) (M : Matrix n n ℂ)
    (hQMP : compProj V * M * subspaceProj V = 0) {A : Matrix (Fin d) (Fin d) ℂ}
    (hVMV : Vᴴ * M * V = A) : M * V = V * A := by
  have hPQ : subspaceProj V + compProj V = 1 := by simp [compProj_def]
  have hPV : subspaceProj V * V = V := by
    simp only [subspaceProj_def, Matrix.mul_assoc, isOrthonormalCols_iff.mp hV, Matrix.mul_one]
  have hQMV : compProj V * M * V = 0 := by
    rw [show compProj V * M * V = compProj V * M * (subspaceProj V * V) by rw [hPV],
      ← Matrix.mul_assoc, hQMP, Matrix.zero_mul]
  calc M * V = (subspaceProj V + compProj V) * M * V := by rw [hPQ, Matrix.one_mul]
    _ = V * (Vᴴ * M * V) + compProj V * M * V := by
        simp only [Matrix.add_mul, subspaceProj_def, Matrix.mul_assoc]
    _ = V * A := by rw [hVMV, hQMV, add_zero]

private lemma isBlockUpperTriangularKraus_of_left_blocks {n ι : Type*} {d : ℕ}
    [Fintype n] [Fintype ι] [DecidableEq n] {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V)
    (Γ : ι → Matrix n n ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (c : ι → ℂ) (hc_sum : ∑ μ, ‖c μ‖ ^ 2 = 1)
    (hQΓP : ∀ μ, compProj V * Γ μ * subspaceProj V = 0)
    (hVΓV : ∀ μ, Vᴴ * Γ μ * V = c μ • (U : Matrix (Fin d) (Fin d) ℂ)) :
    IsBlockUpperTriangularKraus V Γ := by
  have hΓV (μ : ι) : Γ μ * V = c μ • (V * (U : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [kraus_mul_basis_of_blocks hV (Γ μ) (hQΓP μ) (hVΓV μ), Matrix.mul_smul]
  have hVQ : Vᴴ * compProj V = 0 := by
    rw [compProj_def, Matrix.mul_sub, Matrix.mul_one, subspaceProj_def, ← Matrix.mul_assoc,
      isOrthonormalCols_iff.mp hV, Matrix.one_mul, sub_self]
  have hcross : ∑ μ : ι, star (c μ) • (Vᴴ * Γ μ * compProj V) = 0 := by
    have hV1Q : Vᴴ * (∑ μ : ι, (Γ μ)ᴴ * Γ μ) * compProj V = 0 := by rw [hΓ, Matrix.mul_one, hVQ]
    have hfactor : Vᴴ * (∑ μ : ι, (Γ μ)ᴴ * Γ μ) * compProj V =
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (∑ μ : ι, star (c μ) • (Vᴴ * Γ μ * compProj V)) := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      calc Vᴴ * ((Γ μ)ᴴ * Γ μ) * compProj V
          = (c μ • (V * (U : Matrix (Fin d) (Fin d) ℂ)))ᴴ * (Γ μ * compProj V) := by
            rw [← hΓV μ]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (star (c μ) • (Vᴴ * Γ μ * compProj V)) := by
            simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.mul_assoc]
    have hmul := congrArg (fun M : Matrix (Fin d) n ℂ ↦ (U : Matrix (Fin d) (Fin d) ℂ) * M)
      (hfactor.symm.trans hV1Q)
    rwa [← Matrix.mul_assoc, unitary_mul_conj U, Matrix.one_mul, Matrix.mul_zero] at hmul
  exact (isBlockUpperTriangularKraus_def V Γ).mpr ⟨U, c, hc_sum, fun μ ↦ ⟨hQΓP μ, hVΓV μ⟩, hcross,
    by
      simp_rw [Matrix.mul_assoc]; rw [← Matrix.mul_sum]; simp_rw [← Matrix.mul_assoc]
      rw [← Matrix.sum_mul, hΓ, Matrix.one_mul, compProj_mul_self hV]⟩

/-- **Sharp Repair of Theorem 1 (left half)**: for any bipartite pure state `|ψ⟩` with Schmidt
decomposition `bipartiteMatrix ψ = V_S * diagonal c * V_Eᵀ` and any envariance pair `(Φ_S, Φ_E)`,
every finite Kraus representation `Γ` of `Φ_S` is block upper-triangular with respect to
`S_d ⊕ S_d^⊥`. -/
theorem isBlockUpperTriangularKraus_of_isEnvariancePair {s e ι : Type*} {d : ℕ}
    [Fintype s] [Fintype e] [Fintype ι] [DecidableEq s]
    {ψ : s × e → ℂ} (hψ : IsUnitVec ψ) {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E)
    {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E)
    (Γ : ι → Matrix s s ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1)
    (hΦ : Φ_S = schrodingerKrausQuantumChannel Γ hΓ) :
    IsBlockUpperTriangularKraus V_S Γ := by
  classical
  obtain ⟨hVS, hVE, hc, hbm⟩ := isSchmidtDecomp_iff.mp hsch
  obtain ⟨φ_σ, hφ_σ, hσ_eq⟩ := lemma1_intermediateLeft_pure hψ henv
  obtain ⟨α, hα_eq, hα_sum⟩ := (pureState_eq_sum_pureState_iff hφ_σ _).mp <| by
    rw [← kronecker_schrodingerKraus_id_pureState Γ hΓ ψ, ← hΦ, hσ_eq]
  let Ψ : Matrix s e ℂ := bipartiteMatrix ψ
  let Φm : Matrix s e ℂ := bipartiteMatrix φ_σ
  have hΓΨ (μ : ι) : Γ μ * Ψ = α μ • Φm := by
    simpa [Ψ, Φm, bipartiteMatrix_kronecker_mulVec, Matrix.transpose_one, Matrix.mul_one,
      bipartiteMatrix_smul] using congrArg bipartiteMatrix (hα_eq μ)
  have hred_eq : Φm * Φmᴴ = Ψ * Ψᴴ := by
    have hred := reducedLeft_intermediateLeft henv
    rw [hσ_eq] at hred
    simpa [ofMatrix_symm_reducedLeft, ofMatrix_symm_pureState,
      Matrix.partialTraceRight_pureVecDensity, ← bipartiteMatrix_def, Ψ, Φm] using
      congrArg CStarMatrix.ofMatrix.symm hred
  have hQΨ : compProj V_S * Ψ = 0 := by
    have hQV : compProj V_S * V_S = 0 := by
      rw [compProj_def, Matrix.sub_mul, Matrix.one_mul, subspaceProj_def, Matrix.mul_assoc,
        isOrthonormalCols_iff.mp hVS, Matrix.mul_one, sub_self]
    rw [show Ψ = bipartiteMatrix ψ from rfl, hbm]
    simp only [← Matrix.mul_assoc, hQV, Matrix.zero_mul]
  have hQΦ : compProj V_S * Φm = 0 := eq_zero_of_mul_conjTranspose_eq_zero <| by
    calc (compProj V_S * Φm) * (compProj V_S * Φm)ᴴ
        = compProj V_S * (Φm * Φmᴴ) * (compProj V_S)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hred_eq]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (compProj V_S), hQΨ, Matrix.zero_mul]
  let R : Matrix e (Fin d) ℂ := starEntrywise V_E * Matrix.diagonal (fun k ↦ (c k)⁻¹)
  have hΨ_rinv : Ψ * R = V_S := by
    rw [show Ψ = bipartiteMatrix ψ from rfl, hbm]; simp only [R, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V_Eᵀ, transpose_mul_starEntrywise_of_cols hVE, Matrix.one_mul,
      diagonal_mul_inv_eq_one hc, Matrix.mul_one]
  let U_mat : Matrix (Fin d) (Fin d) ℂ := V_Sᴴ * Φm * R
  have hQΓV (μ : ι) : compProj V_S * Γ μ * V_S = 0 := by
    conv_lhs => rhs; rw [← hΨ_rinv]
    rw [← Matrix.mul_assoc (compProj V_S * Γ μ), Matrix.mul_assoc (compProj V_S), hΓΨ μ,
      Matrix.mul_smul, Matrix.smul_mul, hQΦ, Matrix.zero_mul, smul_zero]
  have hQΓP (μ : ι) : compProj V_S * Γ μ * subspaceProj V_S = 0 := by
    rw [subspaceProj_def, ← Matrix.mul_assoc, hQΓV μ, Matrix.zero_mul]
  have hVΓV (μ : ι) : V_Sᴴ * Γ μ * V_S = α μ • U_mat := by
    conv_lhs => rhs; rw [← hΨ_rinv]
    rw [← Matrix.mul_assoc (V_Sᴴ * Γ μ), Matrix.mul_assoc V_Sᴴ, hΓΨ μ, Matrix.mul_smul,
      Matrix.smul_mul]
  have hΓV (μ : ι) : Γ μ * V_S = α μ • (V_S * U_mat) := by
    rw [kraus_mul_basis_of_blocks hVS (Γ μ) (hQΓP μ) (hVΓV μ), Matrix.mul_smul]
  have hU_left : U_matᴴ * U_mat = 1 := by
    have hV1V : V_Sᴴ * (∑ μ : ι, (Γ μ)ᴴ * Γ μ) * V_S = 1 := by
      rw [hΓ, Matrix.mul_one, isOrthonormalCols_iff.mp hVS]
    have hterm (μ : ι) :
        V_Sᴴ * ((Γ μ)ᴴ * Γ μ) * V_S = ((‖α μ‖ ^ 2 : ℝ) : ℂ) • (U_matᴴ * U_mat) := by
      rw [← Matrix.mul_assoc V_Sᴴ, Matrix.mul_assoc (V_Sᴴ * (Γ μ)ᴴ), ← Matrix.conjTranspose_mul,
        hΓV μ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc V_Sᴴ V_S,
        isOrthonormalCols_iff.mp hVS, Matrix.one_mul, Complex.star_def, mul_comm _ (α μ),
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Matrix.mul_sum, Matrix.sum_mul] at hV1V
    simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hα_sum, Complex.ofReal_one,
      one_smul] at hV1V
    exact hV1V
  exact isBlockUpperTriangularKraus_of_left_blocks hVS Γ hΓ
    ⟨U_mat, by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
               exact mul_eq_one_comm.mp hU_left⟩
    α hα_sum hQΓP hVΓV

/-- **Sharp Repair of Theorem 1 (right half)**: every finite Kraus representation `Γ` of `Φ_E`
for an envariance pair `(Φ_S, Φ_E)` on `|ψ⟩` is block upper-triangular with respect to
`E_d ⊕ E_d^⊥`. -/
theorem isBlockUpperTriangularKraus_right_of_isEnvariancePair {s e ι : Type*} {d : ℕ}
    [Fintype s] [Fintype e] [Fintype ι] [DecidableEq e]
    {ψ : s × e → ℂ} (hψ : IsUnitVec ψ) {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E)
    {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E)
    (Γ : ι → Matrix e e ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1)
    (hΦ : Φ_E = schrodingerKrausQuantumChannel Γ hΓ) :
    IsBlockUpperTriangularKraus V_E Γ := by
  have hψ' : IsUnitVec (fun p : e × s ↦ ψ (p.2, p.1)) := by
    rw [isUnitVec_iff, Fintype.sum_prod_type, Finset.sum_comm]
    simpa [Fintype.sum_prod_type] using isUnitVec_iff.mp hψ
  exact isBlockUpperTriangularKraus_of_isEnvariancePair hψ' (isSchmidtDecomp_swap hsch)
    (isEnvariancePair_swap henv) Γ hΓ hΦ

/-- Every channel with a block upper-triangular Kraus representation acts unitarily on `range V`.
-/
theorem actsUnitarilyOnSubspace_of_isBlockUpperTriangularKraus {n ι : Type*} {d : ℕ}
    [Fintype n] [Fintype ι] [DecidableEq n] {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V)
    {Φ : QuantumChannel n n} {Γ : ι → Matrix n n ℂ} (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1)
    (hΦ : Φ = schrodingerKrausQuantumChannel Γ hΓ)
    (hbut : IsBlockUpperTriangularKraus V Γ) :
    ActsUnitarilyOnSubspace Φ V := by
  obtain ⟨U, c, hc_sum, hblocks, _, _⟩ := (isBlockUpperTriangularKraus_def V Γ).mp hbut
  have hΓV (μ : ι) : Γ μ * V = c μ • (V * (U : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [kraus_mul_basis_of_blocks hV (Γ μ) (hblocks μ).1 (hblocks μ).2, Matrix.mul_smul]
  rw [actsUnitarilyOnSubspace_def]; refine ⟨U, fun A ↦ ?_⟩
  rw [hΦ, schrodingerKrausQuantumChannel_apply, Equiv.symm_apply_apply]; congr 1
  have hterm (μ : ι) : Γ μ * (V * A * Vᴴ) * (Γ μ)ᴴ = ((‖c μ‖ ^ 2 : ℝ) : ℂ) •
      (V * ((U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) * Vᴴ) := by
    have hVΓh : Vᴴ * (Γ μ)ᴴ = star (c μ) • ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Vᴴ) := by
      rw [← Matrix.conjTranspose_mul, hΓV μ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
    calc Γ μ * (V * A * Vᴴ) * (Γ μ)ᴴ
        = (c μ • (V * (U : Matrix (Fin d) (Fin d) ℂ))) * A *
            (star (c μ) • ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Vᴴ)) := by
          rw [← hΓV μ, ← hVΓh]; simp only [Matrix.mul_assoc]
      _ = (star (c μ) * c μ) •
            (V * ((U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) * Vᴴ) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = ((‖c μ‖ ^ 2 : ℝ) : ℂ) •
            (V * ((U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) * Vᴴ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hc_sum, Complex.ofReal_one, one_smul]

private lemma mul_single_mul_conjTranspose_apply {n : Type*} {d : ℕ} [DecidableEq (Fin d)]
    (M : Matrix n (Fin d) ℂ) (k ℓ : Fin d) (i j : n) :
    (M * Matrix.single k ℓ (1 : ℂ) * Mᴴ) i j = M i k * star (M j ℓ) := by
  rw [Matrix.mul_apply]
  have hL (x : Fin d) : (M * Matrix.single k ℓ (1 : ℂ)) i x = if x = ℓ then M i k else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k (fun y _ hy ↦ by simp [hy.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hx : x = ℓ <;> simp [hx, Ne.symm]
  simp_rw [hL, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single ℓ (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma mul_unitary_single_mul_conjTranspose_apply {m : Type*} {d : ℕ} [DecidableEq (Fin d)]
    (M : Matrix m (Fin d) ℂ) (W : Matrix.unitaryGroup (Fin d) ℂ) (k ℓ : Fin d) (a b : m) :
    (M * ((W : Matrix (Fin d) (Fin d) ℂ) * Matrix.single k ℓ (1 : ℂ) *
        (W : Matrix (Fin d) (Fin d) ℂ)ᴴ) * Mᴴ) a b =
      (M * (W : Matrix (Fin d) (Fin d) ℂ)) a k *
        star ((M * (W : Matrix (Fin d) (Fin d) ℂ)) b ℓ) := by
  rw [show M * ((W : Matrix (Fin d) (Fin d) ℂ) * Matrix.single k ℓ (1 : ℂ) *
        (W : Matrix (Fin d) (Fin d) ℂ)ᴴ) * Mᴴ =
      (M * (W : Matrix (Fin d) (Fin d) ℂ)) * Matrix.single k ℓ (1 : ℂ) *
        (M * (W : Matrix (Fin d) (Fin d) ℂ))ᴴ by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], mul_single_mul_conjTranspose_apply]

private lemma pureState_eq_sum_kronecker_of_isSchmidtDecomp {s e : Type*} {d : ℕ}
    [Fintype s] [Fintype e] [DecidableEq (Fin d)] {ψ : s × e → ℂ} {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E) :
    CStarMatrix.pureState ψ =
      ∑ k : Fin d, ∑ ℓ : Fin d, (c k * star (c ℓ)) • CStarMatrix.ofMatrix
        ((V_S * Matrix.single k ℓ (1 : ℂ) * V_Sᴴ) ⊗ₖ
          (V_E * Matrix.single k ℓ (1 : ℂ) * V_Eᴴ)) := by
  obtain ⟨_, _, _, hbm⟩ := isSchmidtDecomp_iff.mp hsch
  have hψ_entry (i : s) (j : e) : ψ (i, j) = ∑ k : Fin d, c k * V_S i k * V_E j k := by
    have hij := congrArg (fun M : Matrix s e ℂ ↦ M i j) hbm
    rw [bipartiteMatrix_apply] at hij; rw [hij]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [CStarMatrix.pureState_apply, hψ_entry, star_sum, star_mul',
    CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.ofMatrix_apply,
    Matrix.kronecker_apply, mul_single_mul_conjTranspose_apply]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

private lemma kronecker_subspaceUnitary_pureState {s e : Type*} {d : ℕ}
    [Fintype s] [Fintype e] {ψ : s × e → ℂ} {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E)
    {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (U_Sd U_Ed : Matrix.unitaryGroup (Fin d) ℂ)
    (hS : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      Φ_S (CStarMatrix.ofMatrix (V_S * A * V_Sᴴ)) =
        CStarMatrix.ofMatrix (V_S * ((U_Sd : Matrix (Fin d) (Fin d) ℂ) * A *
          (U_Sd : Matrix (Fin d) (Fin d) ℂ)ᴴ) * V_Sᴴ))
    (hE : ∀ B : Matrix (Fin d) (Fin d) ℂ,
      Φ_E (CStarMatrix.ofMatrix (V_E * B * V_Eᴴ)) =
        CStarMatrix.ofMatrix (V_E * ((U_Ed : Matrix (Fin d) (Fin d) ℂ) * B *
          (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᴴ) * V_Eᴴ)) :
    ∃ φ : s × e → ℂ,
      bipartiteMatrix φ =
        V_S * ((U_Sd : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal c *
          (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᵀ) * V_Eᵀ ∧
      (Φ_S.kronecker Φ_E) (CStarMatrix.pureState ψ) = CStarMatrix.pureState φ := by
  classical
  let US : Matrix s (Fin d) ℂ := V_S * (U_Sd : Matrix (Fin d) (Fin d) ℂ)
  let UE : Matrix e (Fin d) ℂ := V_E * (U_Ed : Matrix (Fin d) (Fin d) ℂ)
  let φ : s × e → ℂ := fun p ↦ ∑ k : Fin d, c k * US p.1 k * UE p.2 k
  refine ⟨φ, ?_, ?_⟩
  · rw [show V_S * ((U_Sd : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal c *
        (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᵀ) * V_Eᵀ = US * Matrix.diagonal c * UEᵀ by
      simp only [US, UE, Matrix.transpose_mul, Matrix.mul_assoc]]
    ext i j
    simp only [φ, bipartiteMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [pureState_eq_sum_kronecker_of_isSchmidtDecomp hsch, map_sum]
    simp_rw [map_sum, map_smul, QuantumChannel.kronecker_ofMatrix_kronecker, hS, hE,
      Equiv.symm_apply_apply]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [CStarMatrix.pureState_apply, φ, star_sum, star_mul', CStarMatrix.sum_apply,
      CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
      mul_unitary_single_mul_conjTranspose_apply]
    symm; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- **Converse of Theorem 1 (subspace-unitary sufficiency)**: if `Φ_S` acts unitarily on `S_d` via
`U_Sd`, `Φ_E` acts unitarily on `E_d` via `U_Ed`, and `U_Sd * diagonal c = diagonal c * U_Ed^*`,
then `(Φ_S, Φ_E)` is an envariance pair for `|ψ⟩⟨ψ|`. -/
theorem isEnvariancePair_of_actsUnitarilyOnSubspace {s e : Type*} {d : ℕ}
    [Fintype s] [Fintype e] {ψ : s × e → ℂ} {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E)
    {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (U_Sd U_Ed : Matrix.unitaryGroup (Fin d) ℂ)
    (hS : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      Φ_S (CStarMatrix.ofMatrix (V_S * A * V_Sᴴ)) =
        CStarMatrix.ofMatrix (V_S * ((U_Sd : Matrix (Fin d) (Fin d) ℂ) * A *
          (U_Sd : Matrix (Fin d) (Fin d) ℂ)ᴴ) * V_Sᴴ))
    (hE : ∀ B : Matrix (Fin d) (Fin d) ℂ,
      Φ_E (CStarMatrix.ofMatrix (V_E * B * V_Eᴴ)) =
        CStarMatrix.ofMatrix (V_E * ((U_Ed : Matrix (Fin d) (Fin d) ℂ) * B *
          (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᴴ) * V_Eᴴ))
    (hmatch : (U_Sd : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal c =
      Matrix.diagonal c * starEntrywise (U_Ed : Matrix (Fin d) (Fin d) ℂ)) :
    IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E := by
  classical
  obtain ⟨φ, hφ_bm, hφ_eq⟩ := kronecker_subspaceUnitary_pureState hsch U_Sd U_Ed hS hE
  have hφ_eq_ψ : φ = ψ := by
    rw [← bipartiteMatrix_inj, hφ_bm, (isSchmidtDecomp_iff.mp hsch).2.2.2,
      hmatch, Matrix.mul_assoc (Matrix.diagonal c), starEntrywise_mul_transpose_of_unitary,
      Matrix.mul_one]
  rw [isEnvariancePair_iff, hφ_eq, hφ_eq_ψ]

private lemma exists_schrodingerKrausQuantumChannel {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel n n) :
    ∃ (Γ : n × n → Matrix n n ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1),
      Φ = schrodingerKrausQuantumChannel Γ hΓ := by
  obtain ⟨K, hK⟩ := Φ.toCP.exists_schrodingerKraus
  let Γ : n × n → Matrix n n ℂ := fun μ ↦ CStarMatrix.ofMatrix.symm (K μ)
  have hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1 := by
    have htp := (isTracePreserving_schrodingerKrausMap_iff K).mp <| by
      rw [show (CStarMatrix.schrodingerKrausMap K).toLinearMap = Φ.toCP.toLinearMap from
        LinearMap.ext fun A ↦ (hK A).symm]
      exact Φ.isTracePreserving
    simpa only [ofMatrix_symm_sum, ofMatrix_symm_mul_rect, ofMatrix_symm_conjTranspose,
      ofMatrix_symm_one, Γ] using congrArg CStarMatrix.ofMatrix.symm htp
  refine ⟨Γ, hΓ, QuantumChannel.ext fun A ↦ CStarMatrix.ofMatrix.symm.injective ?_⟩
  rw [schrodingerKrausQuantumChannel_apply, ← QuantumChannel.toCP_apply, hK A]
  simp only [ofMatrix_symm_sum, ofMatrix_symm_mul_rect, ofMatrix_symm_conjTranspose,
    Equiv.symm_apply_apply, Γ]

/-- **Sharp Repair of Theorem 1**: for any normalized bipartite pure state `|ψ⟩` with Schmidt
decomposition `bipartiteMatrix ψ = V_S * diagonal c * V_Eᵀ` and any envariance pair `(Φ_S, Φ_E)`,
both `Φ_S` and `Φ_E` act unitarily on the Schmidt support subspaces `S_d` and `E_d` via coupled
`d × d` unitaries `U_Sd` and `U_Ed` satisfying `U_Sd * diagonal c = diagonal c * U_Ed^*`. -/
theorem theorem1_repaired_subspace_unitary {s e : Type*} {d : ℕ}
    [Fintype s] [Fintype e] {ψ : s × e → ℂ} (hψ : IsUnitVec ψ) {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E)
    {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E) :
    ActsUnitarilyOnSubspace Φ_S V_S ∧ ActsUnitarilyOnSubspace Φ_E V_E ∧
    ∃ U_Sd U_Ed : Matrix.unitaryGroup (Fin d) ℂ,
      (∀ A : Matrix (Fin d) (Fin d) ℂ,
        Φ_S (CStarMatrix.ofMatrix (V_S * A * V_Sᴴ)) =
          CStarMatrix.ofMatrix (V_S * ((U_Sd : Matrix (Fin d) (Fin d) ℂ) * A *
            (U_Sd : Matrix (Fin d) (Fin d) ℂ)ᴴ) * V_Sᴴ)) ∧
      (∀ B : Matrix (Fin d) (Fin d) ℂ,
        Φ_E (CStarMatrix.ofMatrix (V_E * B * V_Eᴴ)) =
          CStarMatrix.ofMatrix (V_E * ((U_Ed : Matrix (Fin d) (Fin d) ℂ) * B *
            (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᴴ) * V_Eᴴ)) ∧
      (U_Sd : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal c =
        Matrix.diagonal c * starEntrywise (U_Ed : Matrix (Fin d) (Fin d) ℂ) := by
  classical
  obtain ⟨Γ_S, hΓS_sum, hΦS_eq⟩ := exists_schrodingerKrausQuantumChannel Φ_S
  obtain ⟨Γ_E, hΓE_sum, hΦE_eq⟩ := exists_schrodingerKrausQuantumChannel Φ_E
  obtain ⟨hVS, hVE, _, hbm⟩ := isSchmidtDecomp_iff.mp hsch
  have hactS := actsUnitarilyOnSubspace_of_isBlockUpperTriangularKraus hVS hΓS_sum hΦS_eq
    (isBlockUpperTriangularKraus_of_isEnvariancePair hψ hsch henv Γ_S hΓS_sum hΦS_eq)
  have hactE := actsUnitarilyOnSubspace_of_isBlockUpperTriangularKraus hVE hΓE_sum hΦE_eq
    (isBlockUpperTriangularKraus_right_of_isEnvariancePair hψ hsch henv Γ_E hΓE_sum hΦE_eq)
  obtain ⟨U_Sd, hUS⟩ := (actsUnitarilyOnSubspace_def Φ_S V_S).mp hactS
  obtain ⟨U_Ed, hUE⟩ := (actsUnitarilyOnSubspace_def Φ_E V_E).mp hactE
  obtain ⟨φ, hφ_bm, hφ_eq⟩ := kronecker_subspaceUnitary_pureState hsch U_Sd U_Ed hUS hUE
  obtain ⟨ω, hω, hφ_smul⟩ := pureState_eq_pureState_iff_phase hψ <| by
    rw [← hφ_eq, isEnvariancePair_iff.mp henv]
  have hω_mul : star ω * ω = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; simp
  let U_Sd_mat : Matrix (Fin d) (Fin d) ℂ := star ω • (U_Sd : Matrix (Fin d) (Fin d) ℂ)
  let U_Sd' : Matrix.unitaryGroup (Fin d) ℂ := ⟨U_Sd_mat, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [U_Sd_mat, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_star, mul_comm ω, hω_mul, unitary_mul_conj U_Sd, one_smul]⟩
  have hUS' : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      Φ_S (CStarMatrix.ofMatrix (V_S * A * V_Sᴴ)) =
        CStarMatrix.ofMatrix (V_S * ((U_Sd' : Matrix (Fin d) (Fin d) ℂ) * A *
          (U_Sd' : Matrix (Fin d) (Fin d) ℂ)ᴴ) * V_Sᴴ) := fun A ↦ by
    rw [hUS A]; congr 3
    change (U_Sd : Matrix (Fin d) (Fin d) ℂ) * A * (U_Sd : Matrix (Fin d) (Fin d) ℂ)ᴴ =
      U_Sd_mat * A * U_Sd_matᴴ
    simp only [U_Sd_mat, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_star, mul_comm ω, hω_mul, one_smul]
  have hmid_ω : (U_Sd : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal c *
      (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᵀ = ω • Matrix.diagonal c := by
    have hbm_eq : V_S * ((U_Sd : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal c *
        (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᵀ) * V_Eᵀ = ω • (V_S * Matrix.diagonal c * V_Eᵀ) := by
      rw [← hφ_bm, ← hbm, hφ_smul, bipartiteMatrix_smul]
    have h1 := congrArg (fun M : Matrix s e ℂ ↦ V_Sᴴ * M * starEntrywise V_E) hbm_eq
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] at h1
    simpa only [← Matrix.mul_assoc V_Sᴴ V_S, isOrthonormalCols_iff.mp hVS, Matrix.one_mul,
      ← Matrix.mul_assoc V_Eᵀ (starEntrywise V_E), transpose_mul_starEntrywise_of_cols hVE,
      Matrix.mul_one, Matrix.mul_assoc] using h1
  have hmatch : (U_Sd' : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal c =
      Matrix.diagonal c * starEntrywise (U_Ed : Matrix (Fin d) (Fin d) ℂ) := by
    have hleft : (U_Sd' : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal c *
        (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᵀ = Matrix.diagonal c := by
      change (star ω • (U_Sd : Matrix (Fin d) (Fin d) ℂ)) * Matrix.diagonal c *
        (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᵀ = _
      rw [Matrix.smul_mul, Matrix.smul_mul, hmid_ω, smul_smul, hω_mul, one_smul]
    simpa only [Matrix.mul_assoc, transpose_mul_starEntrywise_of_unitary, Matrix.mul_one] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦
        M * starEntrywise (U_Ed : Matrix (Fin d) (Fin d) ℂ)) hleft
  exact ⟨hactS, hactE, U_Sd', U_Ed, hUS', hUE, hmatch⟩

/-- **Complete Characterization of Pure-State Envariance**: under `IsUnitVec ψ` and
`IsSchmidtDecomp ψ c V_S V_E`, `(Φ_S, Φ_E)` is an envariance pair for `|ψ⟩⟨ψ|` if and only if
`Φ_S` and `Φ_E` act unitarily on `S_d` and `E_d` via coupled `d × d` unitaries satisfying
`U_Sd * diagonal c = diagonal c * U_Ed^*`. -/
theorem isEnvariancePair_pure_iff_subspace_unitary {s e : Type*} {d : ℕ}
    [Fintype s] [Fintype e] {ψ : s × e → ℂ} (hψ : IsUnitVec ψ) {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E)
    (Φ_S : QuantumChannel s s) (Φ_E : QuantumChannel e e) :
    IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E ↔
      ∃ U_Sd U_Ed : Matrix.unitaryGroup (Fin d) ℂ,
        (∀ A : Matrix (Fin d) (Fin d) ℂ,
          Φ_S (CStarMatrix.ofMatrix (V_S * A * V_Sᴴ)) =
            CStarMatrix.ofMatrix (V_S * ((U_Sd : Matrix (Fin d) (Fin d) ℂ) * A *
              (U_Sd : Matrix (Fin d) (Fin d) ℂ)ᴴ) * V_Sᴴ)) ∧
        (∀ B : Matrix (Fin d) (Fin d) ℂ,
          Φ_E (CStarMatrix.ofMatrix (V_E * B * V_Eᴴ)) =
            CStarMatrix.ofMatrix (V_E * ((U_Ed : Matrix (Fin d) (Fin d) ℂ) * B *
              (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᴴ) * V_Eᴴ)) ∧
        (U_Sd : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal c =
          Matrix.diagonal c * starEntrywise (U_Ed : Matrix (Fin d) (Fin d) ℂ) :=
  ⟨fun henv ↦ (theorem1_repaired_subspace_unitary hψ hsch henv).2.2,
    fun ⟨U_Sd, U_Ed, hS, hE, hmatch⟩ ↦
      isEnvariancePair_of_actsUnitarilyOnSubspace hsch U_Sd U_Ed hS hE hmatch⟩

end SubspaceUnitarity

/-! ### Section 2: Direct-Sum DFS Conditions, Full-Rank Collapse, and Mixed States -/

section DFSFormAndFullRank

/-- Under block upper-triangularity with positive weights `(p μ : ℝ)` (`c μ = √(p μ)`), a Kraus
representation `{Γ μ}` takes the direct-sum DFS form iff `subspaceProj V * Γ μ * compProj V = 0`
for every `μ`. -/
theorem isDirectSumDFSKraus_iff_subspace_comp_zero {n ι : Type*} {d : ℕ}
    [Fintype n] [Fintype ι] [DecidableEq n] {V : Matrix n (Fin d) ℂ}
    (Γ : ι → Matrix n n ℂ) (U : Matrix.unitaryGroup (Fin d) ℂ) (p : ι → ℝ)
    (hp_pos : ∀ μ, 0 < p μ) (hp_sum : ∑ μ, p μ = 1)
    (hQΓP : ∀ μ, compProj V * Γ μ * subspaceProj V = 0)
    (hVΓV : ∀ μ, Vᴴ * Γ μ * V = (Real.sqrt (p μ) : ℂ) • (U : Matrix (Fin d) (Fin d) ℂ))
    (hQcomp : ∑ μ, compProj V * (Γ μ)ᴴ * Γ μ * compProj V = compProj V) :
    IsDirectSumDFSKraus V Γ ↔ ∀ μ, subspaceProj V * Γ μ * compProj V = 0 := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, hblocks, _⟩ := (isDirectSumDFSKraus_def V Γ).mp h
    exact fun μ ↦ (hblocks μ).1
  · intro hPΓQ
    refine (isDirectSumDFSKraus_def V Γ).mpr ⟨U, p, fun μ ↦ ⟨hp_pos μ,
      (Finset.single_le_sum (fun ν _ ↦ (hp_pos ν).le) (Finset.mem_univ μ)).trans_eq hp_sum⟩,
      hp_sum, fun μ ↦ ⟨hPΓQ μ, hQΓP μ, hVΓV μ⟩, ?_⟩
    have hPQ : subspaceProj V + compProj V = 1 := by simp [compProj_def]
    have hterm (μ : ι) : (compProj V * Γ μ * compProj V)ᴴ * (compProj V * Γ μ * compProj V) =
        compProj V * (Γ μ)ᴴ * Γ μ * compProj V := by
      have hΓQ : compProj V * Γ μ * compProj V = Γ μ * compProj V := by
        conv_rhs => rw [← Matrix.one_mul (Γ μ), ← hPQ]
        rw [Matrix.add_mul, Matrix.add_mul, hPΓQ μ, zero_add]
      rw [hΓQ, Matrix.conjTranspose_mul, (isHermitian_compProj V).eq]
      simp only [Matrix.mul_assoc]
    simpa only [hterm] using hQcomp

private lemma phase_align_dfs_of_nonzero {n : Type*} {d M : ℕ} [Fintype n] [DecidableEq n]
    {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V)
    (Γ : Fin M → Matrix n n ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (c : Fin M → ℂ)
    (hc_nz : ∀ μ, c μ ≠ 0) (hc_sum : ∑ μ, ‖c μ‖ ^ 2 = 1)
    (hPΓQ : ∀ μ, subspaceProj V * Γ μ * compProj V = 0)
    (hQΓP : ∀ μ, compProj V * Γ μ * subspaceProj V = 0)
    (hVΓV : ∀ μ, Vᴴ * Γ μ * V = c μ • (U : Matrix (Fin d) (Fin d) ℂ)) :
    IsLiteralDFSOperation (schrodingerKrausQuantumChannel Γ hΓ) V := by
  let θ : Fin M → ℂ := fun μ ↦ ((‖c μ‖ : ℝ) : ℂ) / c μ
  have hθ (μ : Fin M) : θ μ * star (θ μ) = 1 := by
    simp only [θ, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, ← Complex.ofReal_mul, ← sq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hc_nz μ))))
  have hθ' (μ : Fin M) : star (θ μ) * θ μ = 1 := (mul_comm _ _).trans (hθ μ)
  let Γ' : Fin M → Matrix n n ℂ := fun μ ↦ θ μ • Γ μ
  have hΓ' : ∑ μ, (Γ' μ)ᴴ * Γ' μ = 1 := by
    simpa only [Γ', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hθ,
      one_smul] using hΓ
  have hΦ : schrodingerKrausQuantumChannel Γ hΓ = schrodingerKrausQuantumChannel Γ' hΓ' :=
    QuantumChannel.ext fun X ↦ by
      simp only [schrodingerKrausQuantumChannel_apply, Γ', Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hθ', one_smul]
  have hQcomp : ∑ μ, compProj V * (Γ' μ)ᴴ * Γ' μ * compProj V = compProj V := by
    simp_rw [Matrix.mul_assoc]; rw [← Matrix.mul_sum]; simp_rw [← Matrix.mul_assoc]
    rw [← Matrix.sum_mul, hΓ', Matrix.one_mul, compProj_mul_self hV]
  exact (isLiteralDFSOperation_def _ V).mpr ⟨M, Γ', hΓ', hΦ,
    (isDirectSumDFSKraus_iff_subspace_comp_zero Γ' U (fun μ ↦ ‖c μ‖ ^ 2)
      (fun μ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hc_nz μ))) hc_sum
      (fun μ ↦ by simp only [Γ', Matrix.mul_smul, Matrix.smul_mul, hQΓP μ, smul_zero])
      (fun μ ↦ by simp only [Γ', θ, Matrix.mul_smul, Matrix.smul_mul, hVΓV μ, smul_smul,
        Real.sqrt_sq (norm_nonneg _), div_mul_cancel₀ _ (hc_nz μ)])
      hQcomp).mpr fun μ ↦ by simp only [Γ', Matrix.mul_smul, Matrix.smul_mul, hPΓQ μ, smul_zero]⟩

private lemma inv_sqrt2_sq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma sum_erase_pair_congr {α : Type*} [AddCommMonoid α] {M : ℕ} {μ₀ μ₁ : Fin M}
    (hne : μ₁ ≠ μ₀) (F G : Fin M → α) (hpair : F μ₀ + F μ₁ = G μ₀ + G μ₁)
    (hrest : ∀ μ, μ ≠ μ₀ → μ ≠ μ₁ → F μ = G μ) : ∑ μ, F μ = ∑ μ, G μ := by
  have hsplit (H : Fin M → α) :
      ∑ μ : Fin M, H μ = H μ₀ + H μ₁ + ∑ μ ∈ (Finset.univ.erase μ₀).erase μ₁, H μ := by
    rw [← Finset.add_sum_erase Finset.univ H (Finset.mem_univ μ₀),
      ← Finset.add_sum_erase (Finset.univ.erase μ₀) H
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ μ₁⟩), add_assoc]
  rw [hsplit F, hsplit G, hpair]; congr 1
  exact Finset.sum_congr rfl fun μ hμ ↦ hrest μ
    (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1 (Finset.mem_erase.mp hμ).1

private lemma matrix_add_sub_pair {l m p : Type*} [Fintype m]
    (A B : Matrix l m ℂ) (C D : Matrix m p ℂ) :
    ((Real.sqrt 2 : ℂ)⁻¹ • (A + B)) * ((Real.sqrt 2 : ℂ)⁻¹ • (C + D)) +
      ((Real.sqrt 2 : ℂ)⁻¹ • (A - B)) * ((Real.sqrt 2 : ℂ)⁻¹ • (C - D)) = A * C + B * D := by
  have hid : (A + B) * (C + D) + (A - B) * (C - D) = (2 : ℂ) • (A * C + B * D) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, two_smul]; abel
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, inv_sqrt2_sq, hid]
  rw [inv_mul_cancel₀ (by norm_num), one_smul]

private lemma elim_zeros_dfs_aux {n : Type*} {d M : ℕ} [Fintype n] [DecidableEq n]
    {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ∀ k : ℕ, ∀ (Γ : Fin M → Matrix n n ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1) (c : Fin M → ℂ),
      (Finset.univ.filter fun μ ↦ c μ = 0).card = k → (∑ μ, ‖c μ‖ ^ 2 = 1) →
      (∀ μ, subspaceProj V * Γ μ * compProj V = 0) →
      (∀ μ, compProj V * Γ μ * subspaceProj V = 0) →
      (∀ μ, Vᴴ * Γ μ * V = c μ • (U : Matrix (Fin d) (Fin d) ℂ)) →
      IsLiteralDFSOperation (schrodingerKrausQuantumChannel Γ hΓ) V := by
  intro k; induction k with
  | zero =>
    intro Γ hΓ c hk hc_sum hPΓQ hQΓP hVΓV
    have hc_nz : ∀ μ, c μ ≠ 0 := fun μ h0 ↦ by
      have hmem : μ ∈ Finset.univ.filter fun ν ↦ c ν = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      rw [Finset.card_eq_zero.mp hk] at hmem; exact Finset.notMem_empty _ hmem
    exact phase_align_dfs_of_nonzero hV Γ hΓ U c hc_nz hc_sum hPΓQ hQΓP hVΓV
  | succ k ih =>
    intro Γ hΓ c hk hc_sum hPΓQ hQΓP hVΓV
    obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : Fin M, c μ₀ ≠ 0 := by_contra fun h ↦ by
      push Not at h; simp [h] at hc_sum
    have hcard_pos : 0 < (Finset.univ.filter fun μ ↦ c μ = 0).card := by omega
    obtain ⟨μ₁, hμ₁_mem⟩ := Finset.card_pos.mp hcard_pos
    have hμ₁ : c μ₁ = 0 := (Finset.mem_filter.mp hμ₁_mem).2
    have hμ_ne : μ₁ ≠ μ₀ := fun h ↦ hμ₀ (h ▸ hμ₁)
    let r2 : ℂ := (Real.sqrt 2 : ℂ)⁻¹
    have hr2_nz : r2 ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have hr2_star : star r2 = r2 := by simp [r2]
    have hr2_norm : ‖r2‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num), one_div]
    let Γ' : Fin M → Matrix n n ℂ := fun μ ↦
      if μ = μ₀ then r2 • (Γ μ₀ + Γ μ₁) else if μ = μ₁ then r2 • (Γ μ₀ - Γ μ₁) else Γ μ
    let c' : Fin M → ℂ := fun μ ↦
      if μ = μ₀ then r2 * c μ₀ else if μ = μ₁ then r2 * c μ₀ else c μ
    have hΓ0 : Γ' μ₀ = r2 • (Γ μ₀ + Γ μ₁) := by simp [Γ']
    have hΓ1 : Γ' μ₁ = r2 • (Γ μ₀ - Γ μ₁) := by simp [Γ', hμ_ne]
    have hpair_prod (X : Matrix n n ℂ) :
        Γ' μ₀ * X * (Γ' μ₀)ᴴ + Γ' μ₁ * X * (Γ' μ₁)ᴴ =
          Γ μ₀ * X * (Γ μ₀)ᴴ + Γ μ₁ * X * (Γ μ₁)ᴴ := by
      rw [hΓ0, hΓ1]; simp only [Matrix.conjTranspose_smul, hr2_star, Matrix.conjTranspose_add,
        Matrix.conjTranspose_sub, Matrix.mul_assoc]
      simpa only [r2, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul] using
        matrix_add_sub_pair (Γ μ₀) (Γ μ₁) (X * (Γ μ₀)ᴴ) (X * (Γ μ₁)ᴴ)
    have hΓ' : ∑ μ, (Γ' μ)ᴴ * Γ' μ = 1 := by
      refine (sum_erase_pair_congr hμ_ne (fun μ ↦ (Γ' μ)ᴴ * Γ' μ) (fun μ ↦ (Γ μ)ᴴ * Γ μ) ?_
        fun μ h0 h1 ↦ by simp [Γ', h0, h1]).trans hΓ
      rw [hΓ0, hΓ1]; simp only [Matrix.conjTranspose_smul, hr2_star, Matrix.conjTranspose_add,
        Matrix.conjTranspose_sub]
      exact matrix_add_sub_pair (Γ μ₀)ᴴ (Γ μ₁)ᴴ (Γ μ₀) (Γ μ₁)
    have hΦ : schrodingerKrausQuantumChannel Γ hΓ = schrodingerKrausQuantumChannel Γ' hΓ' :=
      QuantumChannel.ext fun X ↦ by
        simp only [schrodingerKrausQuantumChannel_apply]; congr 1
        exact sum_erase_pair_congr hμ_ne _ _ (hpair_prod _).symm fun μ h0 h1 ↦ by simp [Γ', h0, h1]
    have hc'_sum : ∑ μ, ‖c' μ‖ ^ 2 = 1 :=
      (sum_erase_pair_congr hμ_ne _ _ (by
        simp only [c', ↓reduceIte, hμ_ne, norm_mul, mul_pow, hr2_norm, hμ₁, norm_zero]; ring)
        fun μ h0 h1 ↦ by simp [c', h0, h1]).trans hc_sum
    have hcard' : (Finset.univ.filter fun μ ↦ c' μ = 0).card = k := by
      have hfilt : (Finset.univ.filter fun μ ↦ c' μ = 0) =
          (Finset.univ.filter fun μ ↦ c μ = 0).erase μ₁ := by
        ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, c']
        split_ifs with h0 h1
        exacts [by simp [h0, hr2_nz, hμ₀], by simp [h1, hr2_nz, hμ₀], by simp [h1]]
      rw [hfilt, Finset.card_erase_of_mem hμ₁_mem, hk]; omega
    rw [hΦ]
    refine ih Γ' hΓ' c' hcard' hc'_sum (fun μ ↦ ?_) (fun μ ↦ ?_) (fun μ ↦ ?_)
    · dsimp only [Γ']; split_ifs <;> simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
        Matrix.sub_mul, hPΓQ μ₀, hPΓQ μ₁, hPΓQ μ]
    · dsimp only [Γ']; split_ifs <;> simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
        Matrix.sub_mul, hQΓP μ₀, hQΓP μ₁, hQΓP μ]
    · dsimp only [Γ', c']; split_ifs <;> simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, hVΓV μ₀, hVΓV μ₁, hVΓV μ, hμ₁, smul_smul]

/-- If a channel `Φ` has a block upper-triangular Kraus representation `{Γ μ}` on `V` with no
upper-right relaxation (`subspaceProj V * Γ μ * compProj V = 0`), then `Φ` is a literal DFS
operation on `V`. -/
theorem isLiteralDFSOperation_of_isBlockUpperTriangularKraus_subspace_comp_zero
    {n ι : Type*} {d : ℕ} [Fintype n] [Fintype ι] [DecidableEq n]
    {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V) {Φ : QuantumChannel n n}
    (Γ : ι → Matrix n n ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1)
    (hΦ : Φ = schrodingerKrausQuantumChannel Γ hΓ)
    (hbut : IsBlockUpperTriangularKraus V Γ)
    (hPΓQ : ∀ μ, subspaceProj V * Γ μ * compProj V = 0) :
    IsLiteralDFSOperation Φ V := by
  classical
  obtain ⟨U, c, hc_sum, hblocks, _, _⟩ := (isBlockUpperTriangularKraus_def V Γ).mp hbut
  let eqv := (Fintype.equivFin ι).symm
  let Γm : Fin (Fintype.card ι) → Matrix n n ℂ := fun μ ↦ Γ (eqv μ)
  have hΓm : ∑ μ, (Γm μ)ᴴ * Γm μ = 1 :=
    (Fintype.sum_equiv eqv _ (fun ν ↦ (Γ ν)ᴴ * Γ ν) fun _ ↦ rfl).trans hΓ
  rw [show Φ = schrodingerKrausQuantumChannel Γm hΓm by
    rw [hΦ]; refine QuantumChannel.ext fun X ↦ ?_
    simp only [schrodingerKrausQuantumChannel_apply]; congr 1
    exact (Fintype.sum_equiv eqv _ (fun ν ↦ Γ ν * CStarMatrix.ofMatrix.symm X * (Γ ν)ᴴ)
      fun _ ↦ rfl).symm]
  exact elim_zeros_dfs_aux hV U _ Γm hΓm (fun μ ↦ c (eqv μ)) rfl
    ((Fintype.sum_equiv eqv _ (fun ν ↦ ‖c ν‖ ^ 2) fun _ ↦ rfl).trans hc_sum)
    (fun μ ↦ hPΓQ (eqv μ)) (fun μ ↦ (hblocks (eqv μ)).1) (fun μ ↦ (hblocks (eqv μ)).2)

private lemma id_kraus_eq_smul {ι : Type*} {d : ℕ} [Fintype ι] [Nonempty ι] [DecidableEq (Fin d)]
    (L : ι → Matrix (Fin d) (Fin d) ℂ) (hL : ∑ μ, (L μ)ᴴ * L μ = 1)
    (hid : ∀ A : Matrix (Fin d) (Fin d) ℂ, ∑ μ, L μ * A * (L μ)ᴴ = A) :
    ∃ c : ι → ℂ, (∑ μ, ‖c μ‖ ^ 2 = 1) ∧ ∀ μ, L μ = c μ • 1 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨μ₀⟩ := ‹Nonempty ι›
    exact ⟨fun μ ↦ if μ = μ₀ then 1 else 0, by
      rw [Finset.sum_eq_single μ₀ (fun ν _ hν ↦ by simp [hν]) (by simp)]
      simp, fun μ ↦ Subsingleton.elim _ _⟩
  · let s : ℂ := (Real.sqrt d : ℂ)⁻¹
    have hs_nz : s ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hd)))
    let ψd : Fin d × Fin d → ℂ := fun p ↦ if p.1 = p.2 then s else 0
    have hψd : IsUnitVec ψd := by
      rw [isUnitVec_iff, Fintype.sum_prod_type]
      simp_rw [fun i : Fin d ↦ show ∑ j : Fin d, ‖ψd (i, j)‖ ^ 2 = (d : ℝ)⁻¹ by
        rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [ψd, hj.symm]) (by simp)]
        simp [ψd, s, Complex.norm_real, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')
    have hbm : bipartiteMatrix ψd = s • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j; by_cases h : i = j <;> simp [ψd, h]
    have hΦd : schrodingerKrausQuantumChannel L hL = QuantumChannel.id (Fin d) :=
      QuantumChannel.ext fun X ↦ by
        rw [schrodingerKrausQuantumChannel_apply, hid _, Equiv.apply_symm_apply,
          QuantumChannel.id_apply]
    obtain ⟨c, hc_eq, hc_sum⟩ := (pureState_eq_sum_pureState_iff hψd _).mp <| by
      rw [← kronecker_schrodingerKraus_id_pureState L hL ψd, hΦd, intermediateLeft_def,
        QuantumChannel.kronecker_id_id, QuantumChannel.id_apply]
    refine ⟨c, hc_sum, fun μ ↦ smul_right_injective (Matrix (Fin d) (Fin d) ℂ) hs_nz ?_⟩
    have hbm_μ := congrArg bipartiteMatrix (hc_eq μ)
    rwa [bipartiteMatrix_kronecker_mulVec, Matrix.transpose_one, Matrix.mul_one,
      bipartiteMatrix_smul, hbm, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm (c μ) s,
      ← smul_smul] at hbm_μ

/-- **Characterization of literal DFS operations**: a channel `Φ` is a literal DFS operation on
`V` (`IsOrthonormalCols V`) if `Φ` acts unitarily on `range V` and leaves the orthogonal
complement `S_d^⊥` invariant in the sense that `P * Φ(Q) * P = 0`. -/
theorem isLiteralDFSOperation_of_channel_invariant_comp {n : Type*} {d : ℕ}
    [Fintype n] [DecidableEq n] {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V)
    {Φ : QuantumChannel n n} (hact : ActsUnitarilyOnSubspace Φ V)
    (hcomp : subspaceProj V * CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix (compProj V))) *
      subspaceProj V = 0) :
    IsLiteralDFSOperation Φ V := by
  classical
  by_cases hn : IsEmpty n
  · have hd0 : IsEmpty (Fin d) := ⟨fun k ↦ by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M k k) (isOrthonormalCols_iff.mp hV)
      simp [Matrix.mul_apply, Finset.sum_eq_zero (fun i _ ↦ isEmptyElim i)] at h⟩
    let Γ0 : Fin 1 → Matrix n n ℂ := fun _ ↦ 1
    refine (isLiteralDFSOperation_def Φ V).mpr ⟨1, Γ0, by simp [Γ0],
      QuantumChannel.ext fun X ↦ CStarMatrix.ext fun i _ ↦ isEmptyElim i,
      (isDirectSumDFSKraus_def V Γ0).mpr ⟨1, fun _ ↦ 1, fun _ ↦ ⟨zero_lt_one, le_rfl⟩, by simp,
        fun _ ↦ ⟨by ext a; exact isEmptyElim a, by ext a; exact isEmptyElim a,
          by ext a; exact hd0.elim a⟩, by ext a; exact isEmptyElim a⟩⟩
  have : Nonempty n := not_isEmpty_iff.mp hn
  obtain ⟨Γ, hΓ, hΦ⟩ := exists_schrodingerKrausQuantumChannel Φ
  have hPΓQ : ∀ μ, subspaceProj V * Γ μ * compProj V = 0 := by
    refine forall_eq_zero_of_sum_mul_conjTranspose_eq_zero ?_
    have hterm (μ : n × n) : (subspaceProj V * Γ μ * compProj V) *
        (subspaceProj V * Γ μ * compProj V)ᴴ =
        subspaceProj V * (Γ μ * compProj V * (Γ μ)ᴴ) * subspaceProj V := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (isHermitian_subspaceProj V).eq,
        (isHermitian_compProj V).eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (compProj V) (compProj V), compProj_mul_self hV]
    simp_rw [hterm]; rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    simpa [hΦ, schrodingerKrausQuantumChannel_apply] using hcomp
  obtain ⟨U, hU⟩ := (actsUnitarilyOnSubspace_def Φ V).mp hact
  have hQΓV : ∀ μ, compProj V * Γ μ * V = 0 := by
    have hΦP : CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix (subspaceProj V))) =
        subspaceProj V := by
      rw [← show V * (1 : Matrix (Fin d) (Fin d) ℂ) * Vᴴ = subspaceProj V by
          simp [subspaceProj_def],
        hU 1, Equiv.symm_apply_apply, Matrix.mul_one, unitary_mul_conj U, Matrix.mul_one]
    refine forall_eq_zero_of_sum_mul_conjTranspose_eq_zero ?_
    have hterm (μ : n × n) : (compProj V * Γ μ * V) * (compProj V * Γ μ * V)ᴴ =
        compProj V * (Γ μ * subspaceProj V * (Γ μ)ᴴ) * compProj V := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (isHermitian_compProj V).eq,
        subspaceProj_def]; simp only [Matrix.mul_assoc]
    simp_rw [hterm]; rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    simpa [hΦ, schrodingerKrausQuantumChannel_apply, hΦP, compProj_mul_subspaceProj hV] using
      congrArg (fun M ↦ compProj V * M * compProj V) hΦP
  have hQΓP (μ : n × n) : compProj V * Γ μ * subspaceProj V = 0 := by
    rw [subspaceProj_def, ← Matrix.mul_assoc, hQΓV μ, Matrix.zero_mul]
  let Km : n × n → Matrix (Fin d) (Fin d) ℂ := fun μ ↦ Vᴴ * Γ μ * V
  let Lm : n × n → Matrix (Fin d) (Fin d) ℂ := fun μ ↦ (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Km μ
  have hΓV (μ : n × n) : Γ μ * V = V * Km μ := kraus_mul_basis_of_blocks hV (Γ μ) (hQΓP μ) rfl
  have hLm_sum : ∑ μ, (Lm μ)ᴴ * Lm μ = 1 := by
    have hterm (μ : n × n) : (Lm μ)ᴴ * Lm μ = Vᴴ * ((Γ μ)ᴴ * Γ μ) * V := by
      have h1 : (Lm μ)ᴴ * Lm μ = (V * Km μ)ᴴ * (V * Km μ) := by
        simp only [Lm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, isOrthonormalCols_iff.mp hV, Matrix.one_mul]
        rw [← Matrix.mul_assoc (U : Matrix (Fin d) (Fin d) ℂ), unitary_mul_conj U, Matrix.one_mul]
      rw [h1, ← hΓV μ]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, hΓ, Matrix.mul_one,
      isOrthonormalCols_iff.mp hV]
  have hid (A : Matrix (Fin d) (Fin d) ℂ) : ∑ μ, Lm μ * A * (Lm μ)ᴴ = A := by
    have h1 := congrArg (fun Z ↦ Vᴴ * CStarMatrix.ofMatrix.symm Z * V) (hU A)
    have hterm (μ : n × n) : Vᴴ * (Γ μ * (V * A * Vᴴ) * (Γ μ)ᴴ) * V = Km μ * A * (Km μ)ᴴ := by
      have hVΓh : Vᴴ * (Γ μ)ᴴ = (Km μ)ᴴ * Vᴴ := by
        rw [← Matrix.conjTranspose_mul, hΓV μ, Matrix.conjTranspose_mul]
      calc Vᴴ * (Γ μ * (V * A * Vᴴ) * (Γ μ)ᴴ) * V
          = (Vᴴ * (Γ μ * V)) * A * ((Vᴴ * (Γ μ)ᴴ) * V) := by simp only [Matrix.mul_assoc]
        _ = Km μ * A * (Km μ)ᴴ := by
            rw [hΓV μ, hVΓh, ← Matrix.mul_assoc Vᴴ V, isOrthonormalCols_iff.mp hV, Matrix.one_mul,
              Matrix.mul_assoc _ Vᴴ V, isOrthonormalCols_iff.mp hV, Matrix.mul_one]
    rw [hΦ, schrodingerKrausQuantumChannel_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Matrix.mul_sum, Matrix.sum_mul] at h1
    simp_rw [hterm] at h1
    have hconj := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦
      (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * M * (U : Matrix (Fin d) (Fin d) ℂ)) <|
      show ∑ μ, Km μ * A * (Km μ)ᴴ =
          (U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ by
        simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, isOrthonormalCols_iff.mp hV,
          Matrix.one_mul, Matrix.mul_one] using h1
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc] at hconj
    rw [← Matrix.mul_assoc (U : Matrix (Fin d) (Fin d) ℂ)ᴴ, unitary_conj_mul U,
      Matrix.one_mul, Matrix.mul_one] at hconj
    exact (Finset.sum_congr rfl fun μ _ ↦ by
      simp only [Lm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]).trans hconj
  obtain ⟨c, hc_sum, hc_eq⟩ := id_kraus_eq_smul Lm hLm_sum hid
  have hVΓV (μ : n × n) : Vᴴ * Γ μ * V = c μ • (U : Matrix (Fin d) (Fin d) ℂ) := by
    rw [← Matrix.one_mul (Vᴴ * Γ μ * V), ← unitary_mul_conj U, Matrix.mul_assoc,
      show (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (Vᴴ * Γ μ * V) = Lm μ from rfl,
      hc_eq μ, Matrix.mul_smul, Matrix.mul_one]
  exact isLiteralDFSOperation_of_isBlockUpperTriangularKraus_subspace_comp_zero hV Γ hΓ hΦ
    (isBlockUpperTriangularKraus_of_left_blocks hV Γ hΓ U c hc_sum hQΓP hVΓV) hPΓQ

/-- Exact iff characterization of literal DFS operations: `Φ` is a literal DFS operation on
`V` iff `Φ` acts unitarily on `range V` and leaves `S_d^⊥` invariant
(`Φ(Q X Q) = Q Y Q` for all `X`). -/
theorem isLiteralDFSOperation_iff_channel_invariant_comp {n : Type*} {d : ℕ}
    [Fintype n] [DecidableEq n] {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V)
    (Φ : QuantumChannel n n) :
    IsLiteralDFSOperation Φ V ↔
      ActsUnitarilyOnSubspace Φ V ∧
      ∀ X : Matrix n n ℂ, ∃ Y : Matrix n n ℂ,
        CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix (compProj V * X * compProj V))) =
          compProj V * Y * compProj V := by
  constructor
  · intro hlit
    obtain ⟨M, Γ, hΓ, hΦ, hdfs⟩ := (isLiteralDFSOperation_def Φ V).mp hlit
    obtain ⟨U, p, hp, hp_sum, hblocks, hQcomp⟩ := (isDirectSumDFSKraus_def V Γ).mp hdfs
    have hPQ : subspaceProj V + compProj V = 1 := by simp [compProj_def]
    have hΓQ (μ : Fin M) : Γ μ * compProj V = compProj V * Γ μ * compProj V := by
      conv_lhs => rw [← Matrix.one_mul (Γ μ), ← hPQ]
      rw [Matrix.add_mul, Matrix.add_mul, (hblocks μ).1, zero_add]
    have hact : ActsUnitarilyOnSubspace Φ V := by
      refine actsUnitarilyOnSubspace_of_isBlockUpperTriangularKraus hV hΓ hΦ <|
        (isBlockUpperTriangularKraus_def V Γ).mpr ⟨U, fun μ ↦ (Real.sqrt (p μ) : ℂ),
          by simp_rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hp _).1.le, hp_sum],
          fun μ ↦ ⟨(hblocks μ).2.1, (hblocks μ).2.2⟩,
          Finset.sum_eq_zero fun μ _ ↦ by
            have hVs : Vᴴ * subspaceProj V = Vᴴ := by
              rw [subspaceProj_def, ← Matrix.mul_assoc, isOrthonormalCols_iff.mp hV, Matrix.one_mul]
            rw [← hVs, Matrix.mul_assoc Vᴴ, Matrix.mul_assoc Vᴴ (subspaceProj V * Γ μ),
              (hblocks μ).1, Matrix.mul_zero, smul_zero],
          (Finset.sum_congr rfl fun μ _ ↦ by
            rw [← hΓQ μ, Matrix.conjTranspose_mul, (isHermitian_compProj V).eq]
            simp only [Matrix.mul_assoc]).trans hQcomp⟩
    refine ⟨hact, fun X ↦ ⟨∑ μ, Γ μ * (compProj V * X * compProj V) * (Γ μ)ᴴ, ?_⟩⟩
    rw [hΦ, schrodingerKrausQuantumChannel_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hL : compProj V * (Γ μ * compProj V) = Γ μ * compProj V := by
      rw [← Matrix.mul_assoc, ← hΓQ μ]
    have hR : (compProj V * (Γ μ)ᴴ) * compProj V = compProj V * (Γ μ)ᴴ := by
      simpa only [Matrix.conjTranspose_mul, (isHermitian_compProj V).eq, Matrix.mul_assoc] using
        congrArg Matrix.conjTranspose hL
    calc Γ μ * (compProj V * X * compProj V) * (Γ μ)ᴴ
        = (compProj V * (Γ μ * compProj V)) * X * ((compProj V * (Γ μ)ᴴ) * compProj V) := by
          rw [hL, hR]; simp only [Matrix.mul_assoc]
      _ = compProj V * (Γ μ * (compProj V * X * compProj V) * (Γ μ)ᴴ) * compProj V := by
          simp only [Matrix.mul_assoc]
  · rintro ⟨hact, hcomp⟩
    obtain ⟨Y, hY⟩ := hcomp 1
    refine isLiteralDFSOperation_of_channel_invariant_comp hV hact ?_
    rw [← show compProj V * 1 * compProj V = compProj V by
        rw [Matrix.mul_one, compProj_mul_self hV], hY]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (subspaceProj V) (compProj V), subspaceProj_mul_compProj hV,
      Matrix.zero_mul]

/-- When `d = Fintype.card n`, orthonormal columns `V : Matrix n (Fin d) ℂ` span the full space
(`subspaceProj V = 1` and `compProj V = 0`). -/
theorem compProj_eq_zero_of_isOrthonormalCols_of_card_eq {n : Type*} {d : ℕ}
    [Fintype n] [DecidableEq n] {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V)
    (hd : d = Fintype.card n) :
    subspaceProj V = 1 ∧ compProj V = 0 := by
  let eqv : n ≃ Fin d := Fintype.equivFinOfCardEq hd.symm
  let Vsq : Matrix (Fin d) (Fin d) ℂ := V.submatrix eqv.symm id
  have hVsq_left : Vsqᴴ * Vsq = 1 := by
    ext a b
    have h1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M a b) (isOrthonormalCols_iff.mp hV)
    simp only [Vsq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at h1 ⊢
    exact (Fintype.sum_equiv eqv.symm _ (fun j ↦ star (V j a) * V j b) (fun _ ↦ rfl)).trans h1
  have hP : subspaceProj V = 1 := by
    rw [subspaceProj_def]; ext i j
    simpa [Vsq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M (eqv i) (eqv j))
        (mul_eq_one_comm.mp hVsq_left)
  exact ⟨hP, by rw [compProj_def, hP, sub_self]⟩

/-- Full-rank subspace unitarity forces global unitarity and literal DFS structure. -/
theorem fullRank_actsUnitarilyOnSubspace_iff_unitary {n : Type*} {d : ℕ}
    [Fintype n] [DecidableEq n] {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V)
    (hd : d = Fintype.card n) (Φ : QuantumChannel n n) :
    ActsUnitarilyOnSubspace Φ V ↔
      (∃ U : Matrix.unitaryGroup n ℂ, Φ = unitaryQuantumChannel U) ∧
      IsLiteralDFSOperation Φ V := by
  obtain ⟨hP, hQ⟩ := compProj_eq_zero_of_isOrthonormalCols_of_card_eq hV hd
  constructor
  · intro hact
    obtain ⟨U_d, hUd⟩ := (actsUnitarilyOnSubspace_def Φ V).mp hact
    let Um : Matrix n n ℂ := V * (U_d : Matrix (Fin d) (Fin d) ℂ) * Vᴴ
    have hUm : Um ∈ Matrix.unitaryGroup n ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      calc Um * Umᴴ = V * ((U_d : Matrix (Fin d) (Fin d) ℂ) *
              (U_d : Matrix (Fin d) (Fin d) ℂ)ᴴ) * Vᴴ := by
            simp only [Um, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, isOrthonormalCols_iff.mp hV,
              Matrix.one_mul]
        _ = 1 := by rw [unitary_mul_conj U_d, Matrix.mul_one, ← subspaceProj_def, hP]
    exact ⟨⟨⟨Um, hUm⟩, QuantumChannel.ext fun X ↦ by
        let A : Matrix (Fin d) (Fin d) ℂ := Vᴴ * CStarMatrix.ofMatrix.symm X * V
        have hVAV : V * A * Vᴴ = CStarMatrix.ofMatrix.symm X := by
          rw [show V * A * Vᴴ = (V * Vᴴ) * CStarMatrix.ofMatrix.symm X * (V * Vᴴ) by
              simp only [A, Matrix.mul_assoc], ← subspaceProj_def, hP, Matrix.one_mul,
            Matrix.mul_one]
        conv_lhs => rw [← CStarMatrix.ofMatrix.apply_symm_apply X, ← hVAV]
        rw [hUd A, unitaryQuantumChannel_apply]; congr 1
        simp only [Um, A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]⟩,
      isLiteralDFSOperation_of_channel_invariant_comp hV hact
        (by simp [hQ, show CStarMatrix.ofMatrix.symm (0 : CStarMatrix n n ℂ) = 0 from rfl])⟩
  · rintro ⟨_, hlit⟩
    exact ((isLiteralDFSOperation_iff_channel_invariant_comp hV Φ).mp hlit).1

/-- **Full-Rank Collapse**: when `d = Fintype.card s = Fintype.card e`, pure-state envariance
forces both `Φ_S` and `Φ_E` to be globally unitary channels (and literal DFS operations). -/
theorem fullRank_envariance_unitary {s e : Type*} {d : ℕ}
    [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e]
    {ψ : s × e → ℂ} (hψ : IsUnitVec ψ) {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E)
    (hdS : d = Fintype.card s) (hdE : d = Fintype.card e)
    {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E) :
    (∃ U_S : Matrix.unitaryGroup s ℂ, Φ_S = unitaryQuantumChannel U_S) ∧
    (∃ U_E : Matrix.unitaryGroup e ℂ, Φ_E = unitaryQuantumChannel U_E) ∧
    IsLiteralDFSOperation Φ_S V_S ∧ IsLiteralDFSOperation Φ_E V_E := by
  obtain ⟨hVS, hVE, _, _⟩ := isSchmidtDecomp_iff.mp hsch
  obtain ⟨hactS, hactE, _⟩ := theorem1_repaired_subspace_unitary hψ hsch henv
  obtain ⟨hUS, hlitS⟩ := (fullRank_actsUnitarilyOnSubspace_iff_unitary hVS hdS Φ_S).mp hactS
  obtain ⟨hUE, hlitE⟩ := (fullRank_actsUnitarilyOnSubspace_iff_unitary hVE hdE Φ_E).mp hactE
  exact ⟨hUS, hUE, hlitS, hlitE⟩

/-- Classically correlated two-qubit mixed state `ρ = (1/2)(|0,0⟩⟨0,0| + |1,1⟩⟨1,1|)` (footnote
on line 426). -/
def classicalMixedState : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • (CStarMatrix.stdBasis (0, 0) (0, 0) + CStarMatrix.stdBasis (1, 1) (1, 1))

/-- Kraus operators `{|0⟩⟨0|, |1⟩⟨1|}` of the completely dephasing single-qubit channel. -/
def dephasingKraus (μ : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single μ μ (1 : ℂ)

/-- Completeness of `dephasingKraus`. -/
theorem dephasingKraus_complete : ∑ μ : Fin 2, (dephasingKraus μ)ᴴ * dephasingKraus μ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dephasingKraus]

/-- Completely dephasing single-qubit quantum channel `Φ(X) = ∑ k, |k⟩⟨k| X |k⟩⟨k|`. -/
def dephasingChannel : QuantumChannel (Fin 2) (Fin 2) :=
  schrodingerKrausQuantumChannel dephasingKraus dephasingKraus_complete

/-- **Mixed-State Envariance Witness** (footnote on line 426): the classically correlated mixed
state `classicalMixedState` is envariant under the non-unitary `dephasingChannel`, which fails to
act unitarily even on the full 2D Hilbert space. -/
theorem classicalState_dephasing_witness :
    CStarMatrix.IsDensityMatrix classicalMixedState ∧
    IsEnvariancePair classicalMixedState dephasingChannel dephasingChannel ∧
    (¬ ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, dephasingChannel = unitaryQuantumChannel U) ∧
    ¬ ActsUnitarilyOnSubspace dephasingChannel (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hρ_dm : CStarMatrix.IsDensityMatrix classicalMixedState := by
    rw [CStarMatrix.isDensityMatrix_iff]; refine ⟨?_, ?_⟩
    · have hsc : classicalMixedState = (1 / 2 : ℝ) •
          (CStarMatrix.stdBasis ((0 : Fin 2), (0 : Fin 2)) (0, 0) +
            CStarMatrix.stdBasis ((1 : Fin 2), (1 : Fin 2)) (1, 1)) := by
        ext i j; simp [classicalMixedState, CStarMatrix.smul_apply, mul_add]
      rw [hsc]; exact smul_nonneg (by norm_num) (add_nonneg
        (CStarMatrix.isDensityMatrix_pure_stdBasis ((0 : Fin 2), (0 : Fin 2))).nonneg
        (CStarMatrix.isDensityMatrix_pure_stdBasis ((1 : Fin 2), (1 : Fin 2))).nonneg)
    · simp only [classicalMixedState, CStarMatrix.trace_smul, CStarMatrix.trace_add,
        CStarMatrix.trace_stdBasis, ↓reduceIte, smul_eq_mul]; norm_num
  have henv : IsEnvariancePair classicalMixedState dephasingChannel dephasingChannel := by
    rw [isEnvariancePair_iff, classicalMixedState, map_smul, map_add]
    have hk (k : Fin 2) :
        (dephasingChannel.kronecker dephasingChannel) (CStarMatrix.stdBasis (k, k) (k, k)) =
          CStarMatrix.stdBasis (k, k) (k, k) := by
      have hdeph : dephasingChannel (CStarMatrix.stdBasis k k) = CStarMatrix.stdBasis k k := by
        rw [dephasingChannel, schrodingerKrausQuantumChannel_apply]; ext i j
        fin_cases k <;> fin_cases i <;> fin_cases j <;>
          simp [dephasingKraus, CStarMatrix.stdBasis_def]
      rw [show CStarMatrix.stdBasis (k, k) (k, k) =
          CStarMatrix.ofMatrix (Matrix.single k k (1 : ℂ) ⊗ₖ Matrix.single k k (1 : ℂ)) by
        rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one],
        QuantumChannel.kronecker_ofMatrix_kronecker, ← CStarMatrix.stdBasis_def k k, hdeph,
        CStarMatrix.stdBasis_def, Equiv.symm_apply_apply]
    rw [hk 0, hk 1]
  have hnot_act : ¬ ActsUnitarilyOnSubspace dephasingChannel (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [actsUnitarilyOnSubspace_def]; rintro ⟨U, hU⟩
    have h01 := hU (Matrix.single 0 1 (1 : ℂ))
    have hL : dephasingChannel (CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) 1 1)) = 0 := by
      rw [dephasingChannel, schrodingerKrausQuantumChannel_apply]; ext i j
      fin_cases i <;> fin_cases j <;> simp [dephasingKraus]
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, hL] at h01
    have hmat := congrArg CStarMatrix.ofMatrix.symm h01
    rw [Equiv.symm_apply_apply,
      show CStarMatrix.ofMatrix.symm (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 0 from rfl] at hmat
    have hcon := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
      (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * M * (U : Matrix (Fin 2) (Fin 2) ℂ)) hmat
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc] at hcon
    rw [← Matrix.mul_assoc (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, unitary_conj_mul U, Matrix.one_mul,
      Matrix.mul_one] at hcon
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hcon
  have hnot_u : ¬ ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      dephasingChannel = unitaryQuantumChannel U := by
    rintro ⟨U, hU⟩; exact hnot_act ((actsUnitarilyOnSubspace_def _ _).mpr
      ⟨U, fun A ↦ by simp [hU, unitaryQuantumChannel_apply]⟩)
  exact ⟨hρ_dm, henv, hnot_u, hnot_act⟩

end DFSFormAndFullRank

/-! ### Section 3: Errata Refutations (Literal Theorem 1 and Appendix C) -/

section ErrataRefutations

/-- Rank-2 entangled pure state `(1/√2)(|0,0⟩ + |1,1⟩)` on `Fin 3 × Fin 3` (`d = 2 < 3`). -/
def cePsi (p : Fin 3 × Fin 3) : ℂ :=
  if (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 1) then (Real.sqrt 2 : ℂ)⁻¹ else 0

/-- Entrywise evaluation of `cePsi`. -/
@[simp, grind =]
theorem cePsi_apply (i j : Fin 3) :
    cePsi (i, j) = if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by rfl

/-- Orthonormal basis matrix `V₂ : Matrix (Fin 3) (Fin 2) ℂ` spanning `span {|0⟩, |1⟩}`. -/
def ceBasis : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i k ↦ if (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then 1 else 0

/-- Entrywise evaluation of `ceBasis`. -/
@[simp, grind =]
theorem ceBasis_apply (i : Fin 3) (k : Fin 2) :
    ceBasis i k = if (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then 1 else 0 := by rfl

/-- Block upper-triangular Kraus operators on `Fin 3` with unitary `S₂` block and `|0⟩⟨2|`
relaxation from `S₂^⊥` into `S₂`. -/
def ceKraus (μ : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ •
    if μ = 0 then !![1, 0, 1; 0, 1, 0; 0, 0, 0] else !![1, 0, -1; 0, 1, 0; 0, 0, 0]

/-- Entrywise evaluation of `ceKraus`. -/
@[simp, grind =]
theorem ceKraus_apply (μ : Fin 2) (i j : Fin 3) :
    ceKraus μ i j =
      (Real.sqrt 2 : ℂ)⁻¹ * (if μ = 0 then !![(1 : ℂ), 0, 1; 0, 1, 0; 0, 0, 0] i j
        else !![(1 : ℂ), 0, -1; 0, 1, 0; 0, 0, 0] i j) := by
  simp only [ceKraus, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> rfl

/-- Completeness of `ceKraus`. -/
theorem ceKraus_complete : ∑ μ : Fin 2, (ceKraus μ)ᴴ * ceKraus μ = 1 := by
  rw [Fin.sum_univ_two]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, inv_sqrt2_sq] <;>
    norm_num

/-- Counterexample channel `Φ_S` on `Fin 3` induced by `ceKraus`. -/
def ceChannel : QuantumChannel (Fin 3) (Fin 3) :=
  schrodingerKrausQuantumChannel ceKraus ceKraus_complete

/-- Evaluation of `ceChannel`. -/
@[simp, grind =]
theorem ceChannel_apply (X : CStarMatrix (Fin 3) (Fin 3) ℂ) :
    ceChannel X =
      CStarMatrix.ofMatrix (∑ μ : Fin 2, ceKraus μ * CStarMatrix.ofMatrix.symm X * (ceKraus μ)ᴴ) :=
  schrodingerKrausQuantumChannel_apply ceKraus ceKraus_complete X

/-- Explicit `Fin 3` (`d = 2`) counterexample witness to literal Theorem 1 (`\label{theorem1}`) and
Eq. `(409)` (`\label{eq:DFS_S}`): `(ceChannel, QuantumChannel.id (Fin 3))` is an envariance pair
for the rank-2 entangled state `cePsi` with block upper-triangular Kraus family `ceKraus`, yet
`ceChannel` is not a literal DFS operation. -/
theorem counterexample_literal_theorem1_witness :
    IsUnitVec cePsi ∧
    schmidtRank cePsi = 2 ∧
    IsSchmidtDecomp cePsi ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹] ceBasis ceBasis ∧
    IsEnvariancePair (CStarMatrix.pureState cePsi) ceChannel (QuantumChannel.id (Fin 3)) ∧
    IsBlockUpperTriangularKraus ceBasis ceKraus ∧
    ¬ IsLiteralDFSOperation ceChannel ceBasis := by
  let r2 : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hr2_nz : r2 ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have hr2_norm : ‖r2‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num), one_div]
  have hψ : IsUnitVec cePsi := by
    rw [isUnitVec_iff, Fintype.sum_prod_type]; simp only [Fin.sum_univ_three, cePsi_apply]
    norm_num [hr2_norm]
  have hV : IsOrthonormalCols ceBasis := by
    rw [isOrthonormalCols_iff]; ext j k; fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply]
  have hsch : IsSchmidtDecomp cePsi ![r2, r2] ceBasis ceBasis := by
    refine isSchmidtDecomp_iff.mpr ⟨hV, hV, fun k ↦ by fin_cases k <;> simp [hr2_nz], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [r2, Matrix.mul_apply]
  have hrank : schmidtRank cePsi = 2 := by
    let A : Matrix (Fin 3) (Fin 3) ℂ := bipartiteMatrix cePsi
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    let e : LinearMap.range A.mulVecLin ≃ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun y ↦ ![y.1 0, y.1 1]
        map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp
        map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp
        invFun := fun u ↦
          ⟨![u 0, u 1, 0], ⟨![(Real.sqrt 2 : ℂ) * u 0, (Real.sqrt 2 : ℂ) * u 1, 0], by
            ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, hsq]⟩⟩
        left_inv := fun ⟨v, w, hw⟩ ↦ by
          have h2 : v 2 = 0 := by rw [← hw]; simp [A, Matrix.mulVec, dotProduct]
          ext i; fin_cases i <;> simp [h2]
        right_inv := fun u ↦ by ext k; fin_cases k <;> simp }
    rw [schmidtRank_def]; exact (LinearEquiv.finrank_eq e).trans (Module.finrank_fin_fun ℂ)
  have hKV (μ : Fin 2) : ceKraus μ * ceBasis = r2 • ceBasis := by
    fin_cases μ <;> { ext i j; fin_cases i <;> fin_cases j <;> simp [r2, Matrix.mul_apply] }
  have hS1 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      ceChannel (CStarMatrix.ofMatrix (ceBasis * A * ceBasisᴴ)) =
        CStarMatrix.ofMatrix (ceBasis * (((1 : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) * A * ((1 : Matrix.unitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ)ᴴ) * ceBasisᴴ) := fun A ↦ by
    rw [ceChannel_apply, Equiv.symm_apply_apply]; congr 1
    have hterm (μ : Fin 2) : ceKraus μ * (ceBasis * A * ceBasisᴴ) * (ceKraus μ)ᴴ =
        (1 / 2 : ℂ) • (ceBasis * A * ceBasisᴴ) := by
      have hVK : ceBasisᴴ * (ceKraus μ)ᴴ = r2 • ceBasisᴴ := by
        simpa [r2, Matrix.conjTranspose_smul] using congrArg Matrix.conjTranspose (hKV μ)
      calc ceKraus μ * (ceBasis * A * ceBasisᴴ) * (ceKraus μ)ᴴ
          = (ceKraus μ * ceBasis) * A * (ceBasisᴴ * (ceKraus μ)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = (r2 * r2) • (ceBasis * A * ceBasisᴴ) := by
            rw [hKV μ, hVK]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = (1 / 2 : ℂ) • (ceBasis * A * ceBasisᴴ) := by simp only [r2, inv_sqrt2_sq]; norm_num
    simp_rw [hterm, Fin.sum_univ_two, ← add_smul, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
      one_smul]; simp
  have henv :
      IsEnvariancePair (CStarMatrix.pureState cePsi) ceChannel (QuantumChannel.id (Fin 3)) :=
    isEnvariancePair_of_actsUnitarilyOnSubspace hsch 1 1 hS1 (fun B ↦ by simp) (by simp)
  have hbut : IsBlockUpperTriangularKraus ceBasis ceKraus := by
    refine (isBlockUpperTriangularKraus_def ceBasis ceKraus).mpr
      ⟨1, fun _ ↦ r2, by simp [hr2_norm], fun μ ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · fin_cases μ <;> { ext i j; fin_cases i <;> fin_cases j <;>
        simp [compProj_def, subspaceProj_def, Matrix.mul_apply, Fin.sum_univ_three] }
    · fin_cases μ <;> { ext i j; fin_cases i <;> fin_cases j <;> simp [r2, Matrix.mul_apply] }
    · rw [Fin.sum_univ_two]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [r2, compProj_def, subspaceProj_def, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [Fin.sum_univ_two]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [compProj_def, subspaceProj_def, Matrix.mul_apply, Fin.sum_univ_three,
          inv_sqrt2_sq]; norm_num
  have hnot_dfs : ¬ IsLiteralDFSOperation ceChannel ceBasis := by
    intro hlit
    obtain ⟨Y, hY⟩ :=
      ((isLiteralDFSOperation_iff_channel_invariant_comp hV ceChannel).mp hlit).2 1
    have hQ : compProj ceBasis = Matrix.single 2 2 (1 : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [compProj_def, subspaceProj_def, Matrix.mul_apply]
    have hch2 : CStarMatrix.ofMatrix.symm
        (ceChannel (CStarMatrix.ofMatrix (Matrix.single 2 2 1))) = Matrix.single 0 0 1 := by
      rw [ceChannel_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Fin.sum_univ_two]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, inv_sqrt2_sq]; norm_num
    rw [hQ, Matrix.mul_one, show (Matrix.single 2 2 (1 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *
        Matrix.single 2 2 1 = Matrix.single 2 2 1 by simp, hch2] at hY
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) hY
    simp [Matrix.mul_apply] at h00
  exact ⟨hψ, hrank, hsch, henv, hbut, hnot_dfs⟩

/-- **Refutation of Literal Theorem 1 (`\label{theorem1}`) and Eq. `(409)` (`\label{eq:DFS_S}`)**:
under all standing hypotheses (normalized entangled pure state with Schmidt rank
`2 ≤ d ≤ min (dim S) (dim E)` and envariance pair `(Φ_S, Φ_E)`), `Φ_S` need not be a literal
DFS operation. -/
theorem counterexample_literal_theorem1 :
    ¬ (∀ (s e : Type) [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e]
        (d : ℕ) (_ : 2 ≤ d) (_ : d ≤ min (Fintype.card s) (Fintype.card e))
        (ψ : s × e → ℂ) (_ : IsUnitVec ψ) (_ : schmidtRank ψ = d)
        (c : Fin d → ℂ) (V_S : Matrix s (Fin d) ℂ) (V_E : Matrix e (Fin d) ℂ)
        (_ : IsSchmidtDecomp ψ c V_S V_E)
        (Φ_S : QuantumChannel s s) (Φ_E : QuantumChannel e e)
        (_ : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E),
        IsLiteralDFSOperation Φ_S V_S ∧ IsLiteralDFSOperation Φ_E V_E) := by
  intro h
  obtain ⟨hψ, hrank, hsch, henv, _, hnot⟩ := counterexample_literal_theorem1_witness
  exact hnot (h (Fin 3) (Fin 3) 2 (by norm_num) (by simp) cePsi hψ hrank
    ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹] ceBasis ceBasis hsch
    ceChannel (QuantumChannel.id (Fin 3)) henv).1

/-- **Refutation of Appendix C Eqs. `(881)`, `(889)`, and `(899)`**: even for a genuine DFS
envariance operation (`dfsChannel (1/2)` on `dfsExampleVec`), the minimal Kraus rank is `M = 2`
(not `M = 1`), `Tr[ρ_S Γ_0ᴴ Γ_0] = 1/2 ≠ 1`, and `Tr[ρ_S Γ_0ᴴ Γ_1] = 1/2 ≠ 0`. -/
theorem counterexample_app_c_kroneckerDelta_and_krausRank :
    (∃ (s e : Type) (_ : Fintype s) (_ : Fintype e) (_ : DecidableEq s) (_ : DecidableEq e)
        (d : ℕ) (c : Fin d → ℂ) (V_S : Matrix s (Fin d) ℂ) (V_E : Matrix e (Fin d) ℂ)
        (ψ : s × e → ℂ) (Φ_S : QuantumChannel s s) (Φ_E : QuantumChannel e e)
        (M : ℕ) (Γ : Fin M → Matrix s s ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1),
        2 ≤ d ∧ d ≤ min (Fintype.card s) (Fintype.card e) ∧
        IsUnitVec ψ ∧ schmidtRank ψ = d ∧ IsSchmidtDecomp ψ c V_S V_E ∧
        IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E ∧
        IsLiteralDFSOperation Φ_S V_S ∧
        Φ_S = schrodingerKrausQuantumChannel Γ hΓ ∧
        (∀ M' (Γ' : Fin M' → Matrix s s ℂ) (hΓ' : ∑ ν, (Γ' ν)ᴴ * Γ' ν = 1),
          Φ_S = schrodingerKrausQuantumChannel Γ' hΓ' → M ≤ M') ∧
        M = 2 ∧
        (∃ μ : Fin M,
          (CStarMatrix.ofMatrix.symm (reducedLeft (CStarMatrix.pureState ψ)) *
            (Γ μ)ᴴ * Γ μ).trace = (1 / 2 : ℂ)) ∧
        (∃ μ ν : Fin M, μ ≠ ν ∧
          (CStarMatrix.ofMatrix.symm (reducedLeft (CStarMatrix.pureState ψ)) *
            (Γ μ)ᴴ * Γ ν).trace = (1 / 2 : ℂ))) ∧
    ¬ (∀ (s e : Type) [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e]
        (d : ℕ) (_ : 2 ≤ d) (_ : d ≤ min (Fintype.card s) (Fintype.card e))
        (ψ : s × e → ℂ) (_ : IsUnitVec ψ) (_ : schmidtRank ψ = d)
        (c : Fin d → ℂ) (V_S : Matrix s (Fin d) ℂ) (V_E : Matrix e (Fin d) ℂ)
        (_ : IsSchmidtDecomp ψ c V_S V_E)
        (Φ_S : QuantumChannel s s) (Φ_E : QuantumChannel e e)
        (_ : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E)
        (M : ℕ) (Γ : Fin M → Matrix s s ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1)
        (_ : Φ_S = schrodingerKrausQuantumChannel Γ hΓ)
        (_ : ∀ M' (Γ' : Fin M' → Matrix s s ℂ) (hΓ' : ∑ ν, (Γ' ν)ᴴ * Γ' ν = 1),
          Φ_S = schrodingerKrausQuantumChannel Γ' hΓ' → M ≤ M'),
        M = 1) ∧
    ¬ (∀ (s e : Type) [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e]
        (d : ℕ) (_ : 2 ≤ d) (_ : d ≤ min (Fintype.card s) (Fintype.card e))
        (ψ : s × e → ℂ) (_ : IsUnitVec ψ) (_ : schmidtRank ψ = d)
        (c : Fin d → ℂ) (V_S : Matrix s (Fin d) ℂ) (V_E : Matrix e (Fin d) ℂ)
        (_ : IsSchmidtDecomp ψ c V_S V_E)
        (Φ_S : QuantumChannel s s) (Φ_E : QuantumChannel e e)
        (_ : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E)
        (M : ℕ) (Γ : Fin M → Matrix s s ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1)
        (_ : Φ_S = schrodingerKrausQuantumChannel Γ hΓ)
        (_ : ∀ M' (Γ' : Fin M' → Matrix s s ℂ) (hΓ' : ∑ ν, (Γ' ν)ᴴ * Γ' ν = 1),
          Φ_S = schrodingerKrausQuantumChannel Γ' hΓ' → M ≤ M'),
        ∀ μ : Fin M,
          (CStarMatrix.ofMatrix.symm (reducedLeft (CStarMatrix.pureState ψ)) *
            (Γ μ)ᴴ * Γ μ).trace = 1) ∧
    ¬ (∀ (s e : Type) [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e]
        (d : ℕ) (_ : 2 ≤ d) (_ : d ≤ min (Fintype.card s) (Fintype.card e))
        (ψ : s × e → ℂ) (_ : IsUnitVec ψ) (_ : schmidtRank ψ = d)
        (c : Fin d → ℂ) (V_S : Matrix s (Fin d) ℂ) (V_E : Matrix e (Fin d) ℂ)
        (_ : IsSchmidtDecomp ψ c V_S V_E)
        (Φ_S : QuantumChannel s s) (Φ_E : QuantumChannel e e)
        (_ : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E)
        (M : ℕ) (Γ : Fin M → Matrix s s ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1)
        (_ : Φ_S = schrodingerKrausQuantumChannel Γ hΓ)
        (_ : ∀ M' (Γ' : Fin M' → Matrix s s ℂ) (hΓ' : ∑ ν, (Γ' ν)ᴴ * Γ' ν = 1),
          Φ_S = schrodingerKrausQuantumChannel Γ' hΓ' → M ≤ M'),
        ∀ μ ν : Fin M,
          (CStarMatrix.ofMatrix.symm (reducedLeft (CStarMatrix.pureState ψ)) *
            (Γ μ)ᴴ * Γ ν).trace = if μ = ν then 1 else 0) := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hmin : ∀ M' (Γ' : Fin M' → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (hΓ' : ∑ ν, (Γ' ν)ᴴ * Γ' ν = 1),
      dfsChannel (1 / 2) hp0 hp1 = schrodingerKrausQuantumChannel Γ' hΓ' → 2 ≤ M' := by
    intro M' Γ' hΓ' hΦ'
    by_contra hlt
    rcases (by omega : M' = 0 ∨ M' = 1) with rfl | rfl
    · have h0 := congrArg (fun Z : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦ Z (0, 0) (0, 0)) hΓ'
      simp at h0
    · have hch := congrArg
        (fun Φ ↦ CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.stdBasis (1, 0) (1, 0)))) hΦ'
      rw [dfsChannel_stdBasis_one_zero (1 / 2) hp0 hp1, schrodingerKrausQuantumChannel_apply,
        Equiv.symm_apply_apply, Fin.sum_univ_one] at hch
      let Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        Γ' 0 * CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis ((1, 0) : Fin 2 × Fin 2) (1, 0)) *
          (Γ' 0)ᴴ
      have hY_elt (a b : Fin 2 × Fin 2) : Y a b = Γ' 0 a (1, 0) * star (Γ' 0 b (1, 0)) := by
        simp only [Y, CStarMatrix.stdBasis_def, Equiv.symm_apply_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single ((1, 0) : Fin 2 × Fin 2) (fun x _ hx ↦ by
            rw [Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hx], zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single ((1, 0) : Fin 2 × Fin 2) (fun j _ hj ↦ by simp [hj.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      have hY_val (p q : Fin 2 × Fin 2) :
          Y p q = (if (0, 1) = p ∧ (0, 1) = q then (1 / 2 : ℂ) else 0) +
            (if (1, 0) = p ∧ (1, 0) = q then ((1 - 1 / 2 : ℝ) : ℂ) else 0) := by
        simpa [Y, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
          CStarMatrix.stdBasis_apply] using
          congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦ M p q) hch.symm
      have hrank1 : Y (0, 1) (0, 1) * Y (1, 0) (1, 0) = Y (0, 1) (1, 0) * Y (1, 0) (0, 1) := by
        simp_rw [hY_elt]; ring
      simp only [hY_val] at hrank1; norm_num at hrank1
  have hρS : CStarMatrix.ofMatrix.symm (reducedLeft (CStarMatrix.pureState dfsExampleVec)) =
      (1 / 2 : ℂ) • (Matrix.single (0, 0) (0, 0) 1 + Matrix.single (1, 1) (1, 1) 1) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [inv_sqrt2_sq]
  have htr00 : (CStarMatrix.ofMatrix.symm (reducedLeft (CStarMatrix.pureState dfsExampleVec)) *
      (dfsKrausFamily (1 / 2) 0)ᴴ * dfsKrausFamily (1 / 2) 0).trace = (1 / 2 : ℂ) := by
    rw [hρS, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [dfsKrausFamily_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [mul_assoc, inv_sqrt2_sq]; norm_num
  have htr01 : (CStarMatrix.ofMatrix.symm (reducedLeft (CStarMatrix.pureState dfsExampleVec)) *
      (dfsKrausFamily (1 / 2) 0)ᴴ * dfsKrausFamily (1 / 2) 1).trace = (1 / 2 : ℂ) := by
    let K2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun i j ↦
      if i = (0, 1) ∧ j = (0, 1) then 1
      else if (i = (0, 0) ∧ j = (1, 1)) ∨ (i = (1, 1) ∧ j = (0, 0)) ∨
          (i = (1, 0) ∧ j = (1, 0)) then (Real.sqrt (1 / 2) : ℂ) else 0
    have h0 : dfsKrausFamily (1 / 2) 0 = dfsKraus1 (1 / 2) := by simp [dfsKrausFamily_apply]
    have h1 : dfsKrausFamily (1 / 2) 1 = K2 := by
      rw [dfsKrausFamily_apply]; split_ifs with h
      · exact absurd h (by decide)
      · ext i j; rw [dfsKraus2_apply, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]; rfl
    rw [hρS, h0, h1, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [K2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [mul_assoc, inv_sqrt2_sq]; norm_num
  refine ⟨⟨Fin 2 × Fin 2, Fin 2 × Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
      2, ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)], dfsSubspaceBasis, dfsSubspaceBasis,
      dfsExampleVec, dfsChannel (1 / 2) hp0 hp1, dfsChannel (1 / 2) hp0 hp1,
      2, dfsKrausFamily (1 / 2), dfsKrausFamily_complete hp0.le hp1.le,
      le_rfl, by simp, isUnitVec_dfsExampleVec, schmidtRank_dfsExampleVec,
      isSchmidtDecomp_dfsExampleVec, isEnvariancePair_dfsExample (1 / 2) hp0 hp1,
      isLiteralDFSOperation_dfsExample (1 / 2) hp0 hp1,
      dfsChannel_def (1 / 2) hp0 hp1, hmin, rfl, ⟨0, htr00⟩, ⟨0, 1, by decide, htr01⟩⟩,
    fun h ↦ absurd (h (Fin 2 × Fin 2) (Fin 2 × Fin 2) 2 le_rfl (by simp) dfsExampleVec
      isUnitVec_dfsExampleVec schmidtRank_dfsExampleVec _ _ _ isSchmidtDecomp_dfsExampleVec
      _ _ (isEnvariancePair_dfsExample (1 / 2) hp0 hp1) 2 (dfsKrausFamily (1 / 2))
      (dfsKrausFamily_complete hp0.le hp1.le) (dfsChannel_def (1 / 2) hp0 hp1) hmin) (by decide),
    fun h ↦ by
      have h1 := h _ _ 2 le_rfl (by simp) _ isUnitVec_dfsExampleVec schmidtRank_dfsExampleVec
        _ _ _ isSchmidtDecomp_dfsExampleVec _ _ (isEnvariancePair_dfsExample (1 / 2) hp0 hp1) 2 _
        (dfsKrausFamily_complete hp0.le hp1.le) (dfsChannel_def (1 / 2) hp0 hp1) hmin 0
      rw [htr00] at h1; norm_num at h1,
    fun h ↦ by
      have h0 := h _ _ 2 le_rfl (by simp) _ isUnitVec_dfsExampleVec schmidtRank_dfsExampleVec
        _ _ _ isSchmidtDecomp_dfsExampleVec _ _ (isEnvariancePair_dfsExample (1 / 2) hp0 hp1) 2 _
        (dfsKrausFamily_complete hp0.le hp1.le) (dfsChannel_def (1 / 2) hp0 hp1) hmin 0 1
      rw [htr01, ite_eq_right_iff.mpr (fun heq ↦ absurd heq (by decide))] at h0; norm_num at h0⟩

end ErrataRefutations

end Papers.arxiv_2503_10400
