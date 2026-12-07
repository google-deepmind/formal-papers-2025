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
public import Papers.arxiv_2503_10400.PreliminaryLemma

import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Quantum Data Processing and Mixed-State Correlation Invariance

Formalization of Section 2.3 Eq. `(344)` and Appendix A correlation invariance in
`arXiv:2503.10400v3` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
without external megatheorems:

1. Data processing inequalities for quantum mutual information `I` under left and right local
   channels (`quantumMutualInfo_intermediateLeft_le`, `quantumMutualInfo_intermediateRight_le`) via
   Stinespring dilation and Lieb–Ruskai strong subadditivity (`StrongSubadditivity`).
2. Data processing inequalities for classical correlations `J_{S → E}`
   (`classicalCorrelation_intermediateLeft_le`, `classicalCorrelation_intermediateRight_le`) via
   POVM refinement + entropy concavity (`sum_mul_vonNeumannEntropy_le`) on the left and
   classical-quantum block-diagonal mutual information DPI on the right.
3. Full mixed-state invariance of `I`, `J_{S → E}`, `J_{E → S}`, `D_{S → E}`, and `D_{E → S}`
   under bipartite envariance (`correlations_invariant_of_isEnvariancePair`), together with the
   pure-state specialization (`correlations_invariant_of_pure_isEnvariancePair`), a strictly mixed
   non-vacuity witness (`exists_mixed_isEnvariancePair_nonpure`), and the formal counterexample
   `counterexample_eq773_missing_partialTrace` for the missing partial trace in Eq. `(773)`.

## Main declarations

- `Papers.«arxiv-2503.10400».swapCStar`, `Papers.«arxiv-2503.10400».swapCStar_def`.
- `Papers.«arxiv-2503.10400».quantumMutualInfo_intermediateLeft_le`,
  `Papers.«arxiv-2503.10400».quantumMutualInfo_intermediateRight_le`.
- `Papers.«arxiv-2503.10400».classicalCorrelation_intermediateLeft_le`,
  `Papers.«arxiv-2503.10400».classicalCorrelation_intermediateRight_le`.
- `Papers.«arxiv-2503.10400».correlations_invariant_of_isEnvariancePair`,
  `Papers.«arxiv-2503.10400».correlations_invariant_of_pure_isEnvariancePair`,
  `Papers.«arxiv-2503.10400».exists_mixed_isEnvariancePair_nonpure`.
- `Papers.«arxiv-2503.10400».eq773LiteralPostState`,
  `Papers.«arxiv-2503.10400».eq773LiteralPostState_def`,
  `Papers.«arxiv-2503.10400».counterexample_eq773_missing_partialTrace`.

## Source correspondence

Corresponds to `outputFinal.tex` (`arXiv:2503.10400v3`):
Section 2.3 (lines 341–346, 366) and Appendix A (lines 740–778).

## Formalization notes

See `README.md#formalization-notes` §5. Appendix A Eq. `(773)` defines `ρ_{E | A_a}` without
the partial trace `Tr_S`; `counterexample_eq773_missing_partialTrace` exhibits a complete trivial
POVM `{I_S}` on the maximally entangled Bell state whose literal Eq. `(773)` matrix has entropy
`0` instead of `log 2`, contradicting `(postMeasurementState ρ 1).vonNeumannEntropy` and
`povmConditionalEntropy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10400

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

open QuantumInformation

/-! ### Section 1: Subsystem Swap and Mutual Information Data Processing -/

section SwapAndMutualInfoDPI

private lemma ofMatrix_symm_one {n : Type*} [DecidableEq n] :
    CStarMatrix.ofMatrix.symm (1 : CStarMatrix n n ℂ) = 1 := by
  ext a b; rfl

private lemma ofMatrix_symm_mul_rect {l m n : Type*} [Fintype m]
    (M : CStarMatrix l m ℂ) (N : CStarMatrix m n ℂ) :
    CStarMatrix.ofMatrix.symm (M * N) =
      CStarMatrix.ofMatrix.symm M * CStarMatrix.ofMatrix.symm N := by
  ext a b; simp [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, Matrix.mul_apply]

private lemma ofMatrix_symm_conjTranspose {m n : Type*} (M : CStarMatrix m n ℂ) :
    CStarMatrix.ofMatrix.symm M.conjTranspose = (CStarMatrix.ofMatrix.symm M)ᴴ := by
  ext a b; rfl

private lemma ofMatrix_symm_sum {ι m n : Type*} (s : Finset ι) (F : ι → CStarMatrix m n ℂ) :
    CStarMatrix.ofMatrix.symm (∑ i ∈ s, F i) = ∑ i ∈ s, CStarMatrix.ofMatrix.symm (F i) := by
  ext a b; simp [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]

private lemma kronecker_conjTranspose {m n p q : Type*} (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma swapMatrix_mul {s e : Type*} [Fintype s] [Fintype e]
    (M N : Matrix (s × e) (s × e) ℂ) :
    swapMatrix (M * N) = swapMatrix M * swapMatrix N := by
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  simp only [swapMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

private lemma swapMatrix_kronecker {s e : Type*} (A : Matrix s s ℂ) (B : Matrix e e ℂ) :
    swapMatrix (A ⊗ₖ B) = B ⊗ₖ A := by
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  simp [swapMatrix_apply, Matrix.kroneckerMap_apply, mul_comm]

private lemma swapMatrix_sum {ι s e : Type*} (t : Finset ι)
    (F : ι → Matrix (s × e) (s × e) ℂ) :
    swapMatrix (∑ i ∈ t, F i) = ∑ i ∈ t, swapMatrix (F i) := by
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩; simp [swapMatrix_apply, Matrix.sum_apply]

private lemma isDensityMatrix_intermediateLeft {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_S : QuantumChannel s s) :
    CStarMatrix.IsDensityMatrix ρ →
      CStarMatrix.IsDensityMatrix (intermediateLeft ρ Φ_S) := by
  rw [intermediateLeft_def]
  exact fun hρ ↦ (Φ_S.kronecker (QuantumChannel.id e)).map_isDensityMatrix hρ

private lemma isDensityMatrix_intermediateRight {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_E : QuantumChannel e e) :
    CStarMatrix.IsDensityMatrix ρ →
      CStarMatrix.IsDensityMatrix (intermediateRight ρ Φ_E) := by
  rw [intermediateRight_def]
  exact fun hρ ↦ ((QuantumChannel.id s).kronecker Φ_E).map_isDensityMatrix hρ

private lemma exists_schrodingerKraus_fin {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel n n) :
    ∃ (M : ℕ) (K : Fin M → Matrix n n ℂ), (∑ μ, (K μ)ᴴ * K μ = 1) ∧
      ∀ X : CStarMatrix n n ℂ, Φ X =
        CStarMatrix.ofMatrix (∑ μ, K μ * CStarMatrix.ofMatrix.symm X * (K μ)ᴴ) := by
  obtain ⟨K0, hK0⟩ := Φ.toCP.exists_schrodingerKraus
  let eqv := (Fintype.equivFin (n × n)).symm
  let K : Fin (Fintype.card (n × n)) → Matrix n n ℂ :=
    fun μ ↦ CStarMatrix.ofMatrix.symm (K0 (eqv μ))
  have htp0 : ∑ s : n × n, (K0 s).conjTranspose * K0 s = 1 :=
    (isTracePreserving_schrodingerKrausMap_iff K0).mp <| by
      rw [show (CStarMatrix.schrodingerKrausMap K0).toLinearMap = Φ.toCP.toLinearMap from
        LinearMap.ext fun A ↦ (hK0 A).symm]
      exact Φ.isTracePreserving
  have hK_sum : ∑ μ, (K μ)ᴴ * K μ = 1 := by
    have h1 := congrArg CStarMatrix.ofMatrix.symm htp0
    rw [ofMatrix_symm_sum] at h1
    rw [Fintype.sum_equiv eqv _ (fun s ↦ (CStarMatrix.ofMatrix.symm (K0 s))ᴴ *
        CStarMatrix.ofMatrix.symm (K0 s)) (fun _ ↦ rfl)]
    simpa only [ofMatrix_symm_mul_rect, ofMatrix_symm_conjTranspose, ofMatrix_symm_one] using h1
  refine ⟨Fintype.card (n × n), K, hK_sum, fun X ↦ CStarMatrix.ofMatrix.symm.injective ?_⟩
  rw [← QuantumChannel.toCP_apply, hK0 X, Equiv.symm_apply_apply, ofMatrix_symm_sum,
    Fintype.sum_equiv eqv _ (fun s ↦ CStarMatrix.ofMatrix.symm (K0 s) *
      CStarMatrix.ofMatrix.symm X * (CStarMatrix.ofMatrix.symm (K0 s))ᴴ) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ofMatrix_symm_mul_rect, ofMatrix_symm_mul_rect, ofMatrix_symm_conjTranspose]

private lemma intermediateLeft_eq_sum_kronecker {s e ι : Type*} [Fintype s] [Fintype e]
    [DecidableEq e] [Fintype ι] {Φ_S : QuantumChannel s s} (K : ι → Matrix s s ℂ)
    (hΦ : ∀ A : CStarMatrix s s ℂ,
      Φ_S A = CStarMatrix.ofMatrix (∑ μ, K μ * CStarMatrix.ofMatrix.symm A * (K μ)ᴴ))
    (ρ : CStarMatrix (s × e) (s × e) ℂ) :
    CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S) =
      ∑ μ : ι, (K μ ⊗ₖ (1 : Matrix e e ℂ)) * CStarMatrix.ofMatrix.symm ρ *
        ((K μ)ᴴ ⊗ₖ (1 : Matrix e e ℂ)) := by
  classical
  have hlin : (Φ_S.kronecker (QuantumChannel.id e)).toCP.toLinearMap =
      (CStarMatrix.schrodingerKrausMap
        fun μ : ι ↦ CStarMatrix.ofMatrix (K μ ⊗ₖ (1 : Matrix e e ℂ))).toLinearMap := by
    refine LinearMap.ext fun X ↦ ?_
    rw [CStarMatrix.matrix_eq_sum_stdBasis X, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, map_smul]; congr 1
    have hbasis : CStarMatrix.stdBasis p q =
        CStarMatrix.ofMatrix
          (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
      rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
    change (Φ_S.kronecker (QuantumChannel.id e)) (CStarMatrix.stdBasis p q) =
      CStarMatrix.schrodingerKrausMap
        (fun μ ↦ CStarMatrix.ofMatrix (K μ ⊗ₖ (1 : Matrix e e ℂ))) (CStarMatrix.stdBasis p q)
    rw [← QuantumChannel.toCP_apply, QuantumChannel.toCP_kronecker,
      CStarMatrix.schrodingerKrausMap_apply]
    conv_lhs => rw [hbasis, CompletelyPositiveMap.kronecker_ofMatrix_kronecker]
    simp only [QuantumChannel.toCP_apply, QuantumChannel.id_apply, Equiv.symm_apply_apply]
    have hS : CStarMatrix.ofMatrix.symm (Φ_S (CStarMatrix.ofMatrix (Matrix.single p.1 q.1 1))) =
        ∑ μ, K μ * Matrix.single p.1 q.1 (1 : ℂ) * (K μ)ᴴ := by
      rw [hΦ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hS, hbasis]
    apply CStarMatrix.ofMatrix.symm.injective
    rw [ofMatrix_symm_sum, Equiv.symm_apply_apply]
    have hsum : (∑ μ : ι, K μ * Matrix.single p.1 q.1 (1 : ℂ) * (K μ)ᴴ) ⊗ₖ
          Matrix.single p.2 q.2 (1 : ℂ) =
        ∑ μ : ι, (K μ * Matrix.single p.1 q.1 (1 : ℂ) * (K μ)ᴴ) ⊗ₖ
          Matrix.single p.2 q.2 (1 : ℂ) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp [Matrix.sum_apply, Finset.sum_mul]
    rw [hsum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [ofMatrix_symm_mul_rect, ofMatrix_symm_mul_rect, ofMatrix_symm_conjTranspose,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, kronecker_conjTranspose,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  have hρ_eq : CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S) =
      CStarMatrix.ofMatrix.symm (CStarMatrix.schrodingerKrausMap
        (fun μ : ι ↦ CStarMatrix.ofMatrix (K μ ⊗ₖ (1 : Matrix e e ℂ))) ρ) := by
    rw [intermediateLeft_def, ← QuantumChannel.toCP_apply]
    exact congrArg (fun f : CStarMatrix (s × e) (s × e) ℂ →ₗ[ℂ]
      CStarMatrix (s × e) (s × e) ℂ ↦ CStarMatrix.ofMatrix.symm (f ρ)) hlin
  rw [hρ_eq, CStarMatrix.schrodingerKrausMap_apply, ofMatrix_symm_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [ofMatrix_symm_mul_rect, ofMatrix_symm_mul_rect, ofMatrix_symm_conjTranspose,
    Equiv.symm_apply_apply, kronecker_conjTranspose, Matrix.conjTranspose_one]

/-- Subsystem-swap operation on `CStarMatrix (s × e) (s × e) ℂ`. -/
def swapCStar {s e : Type*} (X : CStarMatrix (s × e) (s × e) ℂ) :
    CStarMatrix (e × s) (e × s) ℂ :=
  CStarMatrix.ofMatrix (swapMatrix (CStarMatrix.ofMatrix.symm X))

/-- Definitional unfolding of `swapCStar`. -/
theorem swapCStar_def {s e : Type*} (X : CStarMatrix (s × e) (s × e) ℂ) :
    swapCStar X = CStarMatrix.ofMatrix (swapMatrix (CStarMatrix.ofMatrix.symm X)) := by rfl

private lemma swapCStar_kronecker {s e : Type*} [Fintype s] [Fintype e]
    (Φ_S : QuantumChannel s s) (Φ_E : QuantumChannel e e) (X : CStarMatrix (s × e) (s × e) ℂ) :
    swapCStar ((Φ_S.kronecker Φ_E) X) = (Φ_E.kronecker Φ_S) (swapCStar X) := by
  classical
  have hadd (A B : CStarMatrix (s × e) (s × e) ℂ) :
      swapCStar (A + B) = swapCStar A + swapCStar B := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [swapCStar_def]
  have hsmul (c : ℂ) (A : CStarMatrix (s × e) (s × e) ℂ) :
      swapCStar (c • A) = c • swapCStar A := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [swapCStar_def]
  have hsum (t : Finset (s × e)) (f : s × e → CStarMatrix (s × e) (s × e) ℂ) :
      swapCStar (∑ i ∈ t, f i) = ∑ i ∈ t, swapCStar (f i) := by
    induction t using Finset.induction_on with
    | empty => ext ⟨_, _⟩ ⟨_, _⟩; simp [swapCStar_def]
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  have hstd (p q : s × e) : swapCStar (CStarMatrix.stdBasis p q) =
      CStarMatrix.stdBasis (p.2, p.1) (q.2, q.1) := by
    rcases p with ⟨pa, pb⟩; rcases q with ⟨qa, qb⟩
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    simp only [swapCStar_def, CStarMatrix.ofMatrix_apply, swapMatrix_apply,
      CStarMatrix.ofMatrix_symm_apply, CStarMatrix.stdBasis_apply, Prod.mk.injEq]
    split_ifs <;> first | rfl | exact False.elim (by tauto)
  conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis X]
  conv_rhs => rw [CStarMatrix.matrix_eq_sum_stdBasis X]
  simp only [map_sum, map_smul, hsum, hsmul, hstd]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  rw [← QuantumChannel.toCP_apply, QuantumChannel.toCP_kronecker,
    CompletelyPositiveMap.kronecker_stdBasis, ← QuantumChannel.toCP_apply,
    QuantumChannel.toCP_kronecker, CompletelyPositiveMap.kronecker_stdBasis]
  simp only [QuantumChannel.toCP_apply]
  apply CStarMatrix.ofMatrix.symm.injective
  simp only [swapCStar_def, Equiv.symm_apply_apply, swapMatrix_kronecker]

private lemma swapMatrix_intermediateRight {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_E : QuantumChannel e e) :
    swapMatrix (CStarMatrix.ofMatrix.symm (intermediateRight ρ Φ_E)) =
      CStarMatrix.ofMatrix.symm (intermediateLeft (swapCStar ρ) Φ_E) := by
  have h := congrArg CStarMatrix.ofMatrix.symm
    (swapCStar_kronecker (QuantumChannel.id s) Φ_E ρ)
  simpa [swapCStar_def, intermediateRight_def, intermediateLeft_def] using h

private lemma swapMatrix_intermediateLeft {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_S : QuantumChannel s s) :
    swapMatrix (CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S)) =
      CStarMatrix.ofMatrix.symm (intermediateRight (swapCStar ρ) Φ_S) := by
  have h := congrArg CStarMatrix.ofMatrix.symm
    (swapCStar_kronecker Φ_S (QuantumChannel.id e) ρ)
  simpa [swapCStar_def, intermediateRight_def, intermediateLeft_def] using h

private lemma isEnvariancePair_swapCStar {s e : Type*} [Fintype s] [Fintype e]
    {ρ : CStarMatrix (s × e) (s × e) ℂ} {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair ρ Φ_S Φ_E) :
    IsEnvariancePair (swapCStar ρ) Φ_E Φ_S := by
  rw [isEnvariancePair_iff, ← swapCStar_kronecker, isEnvariancePair_iff.mp henv]

private lemma isDensityMatrix_swapCStar {s e : Type*} [Fintype s] [Fintype e]
    {ρ : CStarMatrix (s × e) (s × e) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (swapCStar ρ) := by
  rw [CStarMatrix.isDensityMatrix_def] at hρ ⊢
  simpa only [swapCStar_def, Equiv.symm_apply_apply, swapMatrix_def] using
    (Matrix.isDensityMatrix_submatrix_equiv (Equiv.prodComm e s)).mpr hρ

private lemma intermediateRight_eq_sum_kronecker {s e ι : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [Fintype ι] {Φ_E : QuantumChannel e e}
    (L : ι → Matrix e e ℂ)
    (hΦ : ∀ B : CStarMatrix e e ℂ,
      Φ_E B = CStarMatrix.ofMatrix (∑ μ, L μ * CStarMatrix.ofMatrix.symm B * (L μ)ᴴ))
    (ρ : CStarMatrix (s × e) (s × e) ℂ) :
    CStarMatrix.ofMatrix.symm (intermediateRight ρ Φ_E) =
      ∑ μ : ι, ((1 : Matrix s s ℂ) ⊗ₖ L μ) * CStarMatrix.ofMatrix.symm ρ *
        ((1 : Matrix s s ℂ) ⊗ₖ (L μ)ᴴ) := by
  have h1 := congrArg swapMatrix (intermediateLeft_eq_sum_kronecker L hΦ (swapCStar ρ))
  rw [← swapMatrix_intermediateRight, swapMatrix_swapMatrix] at h1
  rw [h1, swapMatrix_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [swapMatrix_mul, swapMatrix_mul, swapMatrix_kronecker, swapMatrix_kronecker,
    show swapMatrix (CStarMatrix.ofMatrix.symm (swapCStar ρ)) = CStarMatrix.ofMatrix.symm ρ by
      simp [swapCStar_def]]

/-- **Quantum Mutual Information Data Processing Inequality (Left Channel)**: for any bipartite
density matrix `ρ` and CPTP map `Φ_S`, `I((Φ_S ⊗ I_E)(ρ)) ≤ I(ρ)`. -/
theorem quantumMutualInfo_intermediateLeft_le {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {ρ : CStarMatrix (s × e) (s × e) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) (Φ_S : QuantumChannel s s) :
    (CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S)).quantumMutualInfo ≤
      (CStarMatrix.ofMatrix.symm ρ).quantumMutualInfo := by
  let ρm := CStarMatrix.ofMatrix.symm ρ
  let σm := CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S)
  have hρm : ρm.IsDensityMatrix := (CStarMatrix.isDensityMatrix_def ρ).mp hρ
  obtain ⟨M, K, hK_sum, hΦS⟩ := exists_schrodingerKraus_fin Φ_S
  let W : Matrix (Fin M × s) s ℂ := Matrix.of fun p j ↦ K p.1 p.2 j
  have hW : Wᴴ * W = 1 := by
    ext j₁ j₂
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix s s ℂ ↦ M j₁ j₂) hK_sum
  let V : Matrix (Fin M × s × e) (s × e) ℂ :=
    Matrix.of fun p q ↦ if p.2.2 = q.2 then K p.1 p.2.1 q.1 else 0
  have hV : Vᴴ * V = 1 := by
    ext ⟨j₁, l₁⟩ ⟨j₂, l₂⟩
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hl : l₁ = l₂
    · subst hl
      have hW' := congrArg (fun M : Matrix s s ℂ ↦ M j₁ j₂) hW
      simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fintype.sum_prod_type, Matrix.one_apply] at hW'
      rw [Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_eq_single l₁ (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simpa only [↓reduceIte, and_true] using hW'
    · simp only [hl, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hk : k = l₁
          · subst hk; simp [hl]
          · simp [hk]
  let ρABC : Matrix (Fin M × s × e) (Fin M × s × e) ℂ := V * ρm * Vᴴ
  have hρABC : ρABC.IsDensityMatrix := hρm.conj_of_conjTranspose_mul_self hV
  have hssa := hρABC.strongSubadditivity
  have h1 : ρABC.vonNeumannEntropy = ρm.vonNeumannEntropy :=
    Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hV ρm
  have h2 : ρABC.partialTraceLeft = σm := by
    rw [show σm = CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S) from rfl,
      intermediateLeft_eq_sum_kronecker K hΦS ρ]
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [ρABC, Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      V, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.kronecker_apply,
      Matrix.one_apply]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hlhs :
        (∑ x : s, ∑ y : e, (∑ a' : s, ∑ b' : e,
            (if k₁ = b' then K μ i₁ a' else 0) * ρm (a', b') (x, y)) *
            star (if k₂ = y then K μ i₂ x else 0)) =
          ∑ x : s, (∑ a' : s, K μ i₁ a' * ρm (a', k₁) (x, k₂)) * star (K μ i₂ x) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single k₂ (fun y _ hy ↦ Finset.sum_eq_zero fun x _ ↦ by simp [hy.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_eq_single k₁ (fun b' _ hb' ↦ by simp [hb'.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hrhs :
        (∑ x : s, ∑ y : e, (∑ a' : s, ∑ b' : e,
            (K μ i₁ a' * if k₁ = b' then (1 : ℂ) else 0) * ρm (a', b') (x, y)) *
            (star (K μ i₂ x) * if y = k₂ then (1 : ℂ) else 0)) =
          ∑ x : s, (∑ a' : s, K μ i₁ a' * ρm (a', k₁) (x, k₂)) * star (K μ i₂ x) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single k₂ (fun y _ hy ↦ Finset.sum_eq_zero fun x _ ↦ by simp [hy])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [↓reduceIte, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_eq_single k₁ (fun b' _ hb' ↦ by simp [hb'.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    exact hlhs.trans hrhs.symm
  have h3 : (ρABC.submatrix (Equiv.prodAssoc (Fin M) s e)
      (Equiv.prodAssoc (Fin M) s e)).partialTraceRight = W * ρm.partialTraceRight * Wᴴ := by
    ext ⟨μ₁, i₁⟩ ⟨μ₂, i₂⟩
    simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
      ρABC, Matrix.mul_apply, Matrix.conjTranspose_apply, V, W, Matrix.of_apply,
      Fintype.sum_prod_type]
    have hstep (k : e) :
        (∑ x : s, ∑ y : e, (∑ a' : s, ∑ b' : e,
            (if k = b' then K μ₁ i₁ a' else 0) * ρm (a', b') (x, y)) *
            star (if k = y then K μ₂ i₂ x else 0)) =
          ∑ x : s, (∑ a' : s, K μ₁ i₁ a' * ρm (a', k) (x, k)) * star (K μ₂ i₂ x) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single k (fun y _ hy ↦ Finset.sum_eq_zero fun x _ ↦ by simp [hy.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_eq_single k (fun b' _ hb' ↦ by simp [hb'.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul]
    refine congrArg (· * star (K μ₂ i₂ x)) ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a' _ ↦ (Finset.mul_sum _ _ _).symm
  have h4 : ((ρABC.submatrix (Equiv.prodAssoc (Fin M) s e)
      (Equiv.prodAssoc (Fin M) s e)).partialTraceRight).vonNeumannEntropy =
      ρm.partialTraceRight.vonNeumannEntropy := by
    rw [h3, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW]
  have h5 : σm.partialTraceLeft = ρm.partialTraceLeft := by
    rw [show σm = CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S) from rfl,
      ← ofMatrix_symm_reducedRight, reducedRight_intermediateLeft ρ Φ_S, ofMatrix_symm_reducedRight]
  rw [h1, h2, h4] at hssa
  rw [Matrix.quantumMutualInfo_def, Matrix.quantumMutualInfo_def, h5]
  linarith

/-- **Quantum Mutual Information Data Processing Inequality (Right Channel)**: for any bipartite
density matrix `ρ` and CPTP map `Φ_E`, `I((I_S ⊗ Φ_E)(ρ)) ≤ I(ρ)`. -/
theorem quantumMutualInfo_intermediateRight_le {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {ρ : CStarMatrix (s × e) (s × e) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) (Φ_E : QuantumChannel e e) :
    (CStarMatrix.ofMatrix.symm (intermediateRight ρ Φ_E)).quantumMutualInfo ≤
      (CStarMatrix.ofMatrix.symm ρ).quantumMutualInfo := by
  have hle := quantumMutualInfo_intermediateLeft_le (isDensityMatrix_swapCStar hρ) Φ_E
  rw [show CStarMatrix.ofMatrix.symm (swapCStar ρ) =
    swapMatrix (CStarMatrix.ofMatrix.symm ρ) from by simp [swapCStar_def],
    quantumMutualInfo_swapMatrix, ← swapMatrix_intermediateRight,
    quantumMutualInfo_swapMatrix] at hle
  exact hle

end SwapAndMutualInfoDPI

/-! ### Section 2: Classical Correlation DPI and General Mixed-State Eq. `(344)` -/

section MixedCorrelationInvariance

private def blockDiag {ι e : Type*} [DecidableEq ι] (B : ι → Matrix e e ℂ) :
    Matrix (ι × e) (ι × e) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0

private lemma blockDiag_isHermitian {ι e : Type*} [DecidableEq ι] {B : ι → Matrix e e ℂ}
    (hB : ∀ a, (B a).IsHermitian) : (blockDiag B).IsHermitian := by
  ext ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, blockDiag, Matrix.of_apply]
  by_cases ha : a₁ = a₂
  · subst ha; simp only [↓reduceIte]
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix e e ℂ ↦ M j₁ j₂) (hB a₁).eq
  · simp [ha, Ne.symm ha]

private lemma blockDiag_posSemidef {ι e : Type*} [Finite ι] [Finite e] [DecidableEq ι]
    {B : ι → Matrix e e ℂ} (hB : ∀ a, (B a).PosSemidef) : (blockDiag B).PosSemidef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite e
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (blockDiag_isHermitian fun a ↦ (hB a).1) ?_
  intro x
  have hdot : star x ⬝ᵥ blockDiag B *ᵥ x =
      ∑ a : ι, star (fun j ↦ x (a, j)) ⬝ᵥ (B a *ᵥ fun j ↦ x (a, j)) := by
    simp only [dotProduct, Matrix.mulVec, blockDiag, Matrix.of_apply, Pi.star_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hdot]
  exact Finset.sum_nonneg fun a _ ↦ (hB a).dotProduct_mulVec_nonneg (fun j ↦ x (a, j))

private lemma blockDiag_trace {ι e : Type*} [Fintype ι] [Fintype e] [DecidableEq ι]
    (B : ι → Matrix e e ℂ) :
    (blockDiag B).trace = ∑ a : ι, (B a).trace := by
  simp [Matrix.trace, Fintype.sum_prod_type, blockDiag]

private lemma blockDiag_partialTraceRight {ι e : Type*} [Fintype e] [DecidableEq ι]
    (B : ι → Matrix e e ℂ) :
    (blockDiag B).partialTraceRight = Matrix.diagonal fun a ↦ (B a).trace := by
  ext a₁ a₂
  simp only [Matrix.partialTraceRight_apply, blockDiag, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases ha : a₁ = a₂ <;> simp [ha, Matrix.trace]

private lemma blockDiag_partialTraceLeft {ι e : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Matrix e e ℂ) :
    (blockDiag B).partialTraceLeft = ∑ a : ι, B a := by
  ext j₁ j₂; simp [Matrix.partialTraceLeft_apply, blockDiag, Matrix.sum_apply]

private lemma blockDiag_sum {ι κ e : Type*} [DecidableEq ι] (t : Finset κ)
    (F : κ → ι → Matrix e e ℂ) :
    (∑ μ ∈ t, blockDiag (F μ)) = blockDiag fun a ↦ ∑ μ ∈ t, F μ a := by
  ext ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
  simp only [Matrix.sum_apply, blockDiag, Matrix.of_apply]
  by_cases ha : a₁ = a₂ <;> simp [ha]

private lemma vonNeumannEntropy_diagonal_real {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) :
    (Matrix.diagonal fun a : α ↦ (d a : ℂ)).vonNeumannEntropy = ∑ a : α, Real.negMulLog (d a) := by
  let D : Matrix α α ℂ := Matrix.diagonal fun a ↦ (d a : ℂ)
  change D.vonNeumannEntropy = _
  have hD : D.IsHermitian := by
    ext i j; by_cases h : i = j <;> [simp [D, h]; simp [D, h, Ne.symm h]]
  have h_cfc (a : α) : cfc Real.negMulLog D a a = ((Real.negMulLog (d a) : ℝ) : ℂ) := by
    let E : Matrix α α ℂ := Matrix.single a a 1
    let S : Matrix α α ℂ := algebraMap ℝ (Matrix α α ℂ) (d a)
    have hS : S.IsHermitian := by
      ext i j
      simp only [S, Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, Complex.real_smul]
      by_cases h : i = j <;> [simp [h]; simp [h, Ne.symm h]]
    have hcomm : D * E = E * S := by
      ext i j
      simp only [D, E, S, Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.single_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
      rw [Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases hi : i = a
      · rw [hi]
        by_cases hj : j = a
        · rw [hj]; simp
        · simp [Ne.symm hj]
      · simp [hi, Ne.symm hi]
    have hmul := congrArg (fun M : Matrix α α ℂ ↦ M a a)
      (hD.cfc_mul_eq_mul_cfc hS hcomm Real.negMulLog)
    dsimp only [S] at hmul
    rw [cfc_algebraMap, Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single a (fun k _ hk ↦ by simp [E, hk.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single a (fun k _ hk ↦ by simp [E, hk.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at hmul
    simpa [E, Matrix.single_apply, Complex.real_smul] using hmul
  rw [Matrix.vonNeumannEntropy_def, Matrix.trace]
  simp only [Matrix.diag_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [h_cfc a]

private lemma vonNeumannEntropy_blockDiag {ι e : Type*} [Fintype ι] [Fintype e] [DecidableEq ι]
    [DecidableEq e] {B : ι → Matrix e e ℂ} (hB : ∀ a, (B a).IsHermitian) :
    (blockDiag B).vonNeumannEntropy = ∑ a : ι, (B a).vonNeumannEntropy := by
  let U : Matrix (ι × e) (ι × e) ℂ := blockDiag fun a ↦ ((hB a).eigenvectorUnitary : Matrix e e ℂ)
  let d : ι × e → ℝ := fun p ↦ (hB p.1).eigenvalues p.2
  let D : Matrix (ι × e) (ι × e) ℂ := Matrix.diagonal fun p ↦ (d p : ℂ)
  have hU_conj : Uᴴ * U = 1 := by
    ext ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, blockDiag, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [Finset.sum_eq_single a₁ (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hu := congrArg (fun M : Matrix e e ℂ ↦ M j₁ j₂)
        (Unitary.coe_star_mul_self (hB a₁).eigenvectorUnitary)
      simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply, ↓reduceIte, true_and] using hu
    · simp only [ha, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        split_ifs with h1 h2 <;> simp_all
  have hUDU : U * D * Uᴴ = blockDiag B := by
    ext ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, U, D,
      blockDiag, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Fintype.sum_prod_type]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [Finset.sum_eq_single a₁ (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [hx.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      have hsp := congrArg (fun M : Matrix e e ℂ ↦ M j₁ j₂) (hB a₁).spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at hsp
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Function.comp_apply] at hsp
      simpa only [RCLike.ofReal_eq_complex_ofReal] using hsp.symm
    · simp only [ha, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        split_ifs with h1 h2 <;> simp_all
  rw [← hUDU, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hU_conj,
    vonNeumannEntropy_diagonal_real d, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ ((hB a).vonNeumannEntropy_eq_sum_negMulLog).symm

private def unnormPost {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    (ρm : Matrix (s × e) (s × e) ℂ) (A : Matrix s s ℂ) : Matrix e e ℂ :=
  Matrix.partialTraceLeft ((A ⊗ₖ (1 : Matrix e e ℂ)) * ρm * (Aᴴ ⊗ₖ (1 : Matrix e e ℂ)))

private lemma unnormPost_apply {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    (ρm : Matrix (s × e) (s × e) ℂ) (A : Matrix s s ℂ) (j₁ j₂ : e) :
    unnormPost ρm A j₁ j₂ =
      ∑ i : s, ∑ a' : s, ∑ x : s, A i a' * ρm (a', j₁) (x, j₂) * star (A i x) := by
  simp only [unnormPost, Matrix.partialTraceLeft_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single j₂ (fun y _ hy ↦ Finset.sum_eq_zero fun x _ ↦ by simp [hy])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, mul_one]
  have hrow (x : s) :
      (∑ a' : s, ∑ b' : e, (A i a' * if j₁ = b' then 1 else 0) * ρm (a', b') (x, j₂)) =
        ∑ a' : s, A i a' * ρm (a', j₁) (x, j₂) := by
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.sum_eq_single j₁ (fun b' _ hb' ↦ by simp [hb'.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  simp_rw [hrow, Finset.sum_mul]
  exact Finset.sum_comm

private lemma unnormPost_posSemidef {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    {ρm : Matrix (s × e) (s × e) ℂ} (hρm : ρm.IsDensityMatrix) (A : Matrix s s ℂ) :
    (unnormPost ρm A).PosSemidef := by
  have hconj : (A ⊗ₖ (1 : Matrix e e ℂ))ᴴ = Aᴴ ⊗ₖ (1 : Matrix e e ℂ) := by
    rw [kronecker_conjTranspose, Matrix.conjTranspose_one]
  rw [unnormPost, ← hconj]
  exact (hρm.posSemidef.mul_mul_conjTranspose_same _).partialTraceLeft

private lemma unnormPost_trace {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    {ρm : Matrix (s × e) (s × e) ℂ} (hρm : ρm.IsDensityMatrix) (A : Matrix s s ℂ) :
    (unnormPost ρm A).trace = (povmOutcomeProb ρm A : ℂ) := by
  have hpsd := unnormPost_posSemidef hρm A
  have htr_re : (Complex.re (unnormPost ρm A).trace : ℂ) = (unnormPost ρm A).trace := by
    apply Complex.conj_eq_iff_re.mp
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, hpsd.isHermitian.eq]
  have htr_eq : (unnormPost ρm A).trace = (((Aᴴ * A) ⊗ₖ (1 : Matrix e e ℂ)) * ρm).trace := by
    rw [unnormPost, Matrix.trace_partialTraceLeft, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [← htr_re, htr_eq, povmOutcomeProb_def]

private lemma unnormPost_eq_smul_postMeasurementState {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq e] {ρm : Matrix (s × e) (s × e) ℂ} (hρm : ρm.IsDensityMatrix) (A : Matrix s s ℂ) :
    unnormPost ρm A = povmOutcomeProb ρm A • postMeasurementState ρm A := by
  by_cases hp : povmOutcomeProb ρm A = 0
  · have hzero : unnormPost ρm A = 0 := by
      refine (unnormPost_posSemidef hρm A).re_trace_eq_zero_iff.mp ?_
      simp [unnormPost_trace hρm A, hp]
    rw [hzero, hp, zero_smul]
  · ext i j
    simp only [postMeasurementState_def, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp), one_mul, unnormPost]

private lemma vonNeumannEntropy_unnormPost {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    {ρm : Matrix (s × e) (s × e) ℂ} (hρm : ρm.IsDensityMatrix) (A : Matrix s s ℂ) :
    (unnormPost ρm A).vonNeumannEntropy =
      povmOutcomeProb ρm A * (postMeasurementState ρm A).vonNeumannEntropy +
        Real.negMulLog (povmOutcomeProb ρm A) := by
  by_cases hp : povmOutcomeProb ρm A = 0
  · have hzero : unnormPost ρm A = 0 := by
      refine (unnormPost_posSemidef hρm A).re_trace_eq_zero_iff.mp ?_
      simp [unnormPost_trace hρm A, hp]
    simp [hzero, hp]
  · have hpos : 0 < povmOutcomeProb ρm A :=
      lt_of_le_of_ne (povmOutcomeProb_nonneg hρm A) (Ne.symm hp)
    have hpost := isDensityMatrix_postMeasurementState hρm hpos
    rw [unnormPost_eq_smul_postMeasurementState hρm A,
      hpost.isHermitian.vonNeumannEntropy_smul (povmOutcomeProb ρm A), hpost.re_trace, mul_one]

private lemma sum_unnormPost_eq_partialTraceLeft {s e ι : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] [Fintype ι] (ρm : Matrix (s × e) (s × e) ℂ)
    {A : ι → Matrix s s ℂ} (hA : ∑ a : ι, (A a)ᴴ * A a = 1) :
    ∑ a : ι, unnormPost ρm (A a) = ρm.partialTraceLeft := by
  ext j₁ j₂
  rw [Matrix.sum_apply, Matrix.partialTraceLeft_apply]
  simp_rw [unnormPost_apply]
  have hcomp (x a' : s) :
      (∑ a : ι, ∑ i : s, star (A a i x) * A a i a') = if x = a' then (1 : ℂ) else 0 := by
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix s s ℂ ↦ M x a') hA
  calc ∑ a : ι, ∑ i : s, ∑ a' : s, ∑ x : s, A a i a' * ρm (a', j₁) (x, j₂) * star (A a i x)
      = ∑ a : ι, ∑ a' : s, ∑ i : s, ∑ x : s,
          A a i a' * ρm (a', j₁) (x, j₂) * star (A a i x) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a' : s, ∑ a : ι, ∑ i : s, ∑ x : s,
          A a i a' * ρm (a', j₁) (x, j₂) * star (A a i x) := Finset.sum_comm
    _ = ∑ a' : s, ∑ x : s, (∑ a : ι, ∑ i : s, star (A a i x) * A a i a') *
          ρm (a', j₁) (x, j₂) := by
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        calc ∑ a : ι, ∑ i : s, ∑ x : s, A a i a' * ρm (a', j₁) (x, j₂) * star (A a i x)
            = ∑ a : ι, ∑ x : s, ∑ i : s, A a i a' * ρm (a', j₁) (x, j₂) * star (A a i x) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ x : s, ∑ a : ι, ∑ i : s, A a i a' * ρm (a', j₁) (x, j₂) * star (A a i x) :=
              Finset.sum_comm
          _ = ∑ x : s, (∑ a : ι, ∑ i : s, star (A a i x) * A a i a') *
                ρm (a', j₁) (x, j₂) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ a' : s, ρm (a', j₁) (a', j₂) := by
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        simp_rw [hcomp]
        rw [Finset.sum_eq_single a' (fun x _ hx ↦ by simp [hx])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp

private lemma isDensityMatrix_blockDiag_unnormPost {s e ι : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] [Fintype ι] [DecidableEq ι] {ρm : Matrix (s × e) (s × e) ℂ}
    (hρm : ρm.IsDensityMatrix) {A : ι → Matrix s s ℂ} (hA : ∑ a, (A a)ᴴ * A a = 1) :
    (blockDiag fun a ↦ unnormPost ρm (A a)).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr
    ⟨blockDiag_posSemidef fun a ↦ unnormPost_posSemidef hρm (A a), ?_⟩
  rw [blockDiag_trace]
  simp_rw [unnormPost_trace hρm, ← Complex.ofReal_sum, sum_povmOutcomeProb_eq_one hρm hA,
    Complex.ofReal_one]

private lemma quantumMutualInfo_cqMatrix {s e ι : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] [Fintype ι] [DecidableEq ι] {ρm : Matrix (s × e) (s × e) ℂ}
    (hρm : ρm.IsDensityMatrix) {A : ι → Matrix s s ℂ} (hA : ∑ a, (A a)ᴴ * A a = 1) :
    (blockDiag fun a ↦ unnormPost ρm (A a)).quantumMutualInfo =
      ρm.partialTraceLeft.vonNeumannEntropy - povmConditionalEntropy ρm A := by
  rw [Matrix.quantumMutualInfo_def, blockDiag_partialTraceRight, blockDiag_partialTraceLeft,
    sum_unnormPost_eq_partialTraceLeft ρm hA,
    vonNeumannEntropy_blockDiag fun a ↦ (unnormPost_posSemidef hρm (A a)).isHermitian]
  simp_rw [unnormPost_trace hρm, vonNeumannEntropy_diagonal_real, vonNeumannEntropy_unnormPost hρm,
    Finset.sum_add_distrib, ← povmConditionalEntropy_def]
  ring

private lemma partialTraceLeft_sum {s e ι : Type*} [Fintype s] (t : Finset ι)
    (F : ι → Matrix (s × e) (s × e) ℂ) :
    (∑ μ ∈ t, F μ).partialTraceLeft = ∑ μ ∈ t, (F μ).partialTraceLeft := by
  ext j₁ j₂; simp only [Matrix.partialTraceLeft_apply, Matrix.sum_apply]; exact Finset.sum_comm

private lemma partialTraceLeft_one_kronecker_mul {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] (L : Matrix e e ℂ) (M : Matrix (s × e) (s × e) ℂ) :
    (((1 : Matrix s s ℂ) ⊗ₖ L) * M * ((1 : Matrix s s ℂ) ⊗ₖ Lᴴ)).partialTraceLeft =
      L * M.partialTraceLeft * Lᴴ := by
  ext j₁ j₂
  simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hterm (i : s) :
      (∑ x : s, ∑ y : e,
        (∑ a : s, ∑ b : e, (if i = a then (1 : ℂ) else 0) * L j₁ b * M (a, b) (x, y)) *
          ((if x = i then (1 : ℂ) else 0) * star (L j₂ y))) =
        ∑ k₁ : e, ∑ k₂ : e, L j₁ k₁ * M (i, k₁) (i, k₂) * star (L j₂ k₂) := by
    rw [Finset.sum_eq_single i (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, one_mul]
    have hinner (y : e) :
        (∑ a : s, ∑ b : e, (if i = a then (1 : ℂ) else 0) * L j₁ b * M (a, b) (i, y)) =
          ∑ b : e, L j₁ b * M (i, b) (i, y) := by
      rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    simp_rw [hinner, Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [hterm]
  calc ∑ i : s, ∑ k₁ : e, ∑ k₂ : e, L j₁ k₁ * M (i, k₁) (i, k₂) * star (L j₂ k₂)
      = ∑ k₁ : e, ∑ i : s, ∑ k₂ : e, L j₁ k₁ * M (i, k₁) (i, k₂) * star (L j₂ k₂) :=
        Finset.sum_comm
    _ = ∑ k₁ : e, ∑ k₂ : e, ∑ i : s, L j₁ k₁ * M (i, k₁) (i, k₂) * star (L j₂ k₂) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k₂ : e, ∑ k₁ : e, ∑ i : s, L j₁ k₁ * M (i, k₁) (i, k₂) * star (L j₂ k₂) :=
        Finset.sum_comm
    _ = ∑ k₂ : e, (∑ k₁ : e, L j₁ k₁ * ∑ i : s, M (i, k₁) (i, k₂)) * star (L j₂ k₂) := by
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]

private lemma one_kronecker_mul_blockDiag {ι e : Type*} [Fintype ι] [Fintype e] [DecidableEq ι]
    (L : Matrix e e ℂ) (B : ι → Matrix e e ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ L) * blockDiag B * ((1 : Matrix ι ι ℂ) ⊗ₖ Lᴴ) =
      blockDiag fun a ↦ L * B a * Lᴴ := by
  ext ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.one_apply, blockDiag, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₂ (fun b _ hb ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hb])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, one_mul]
  have hinner (k : e) :
      (∑ x : ι, ∑ y : e, ((if a₁ = x then (1 : ℂ) else 0) * L j₁ y) *
          (if x = a₂ then B x y k else 0)) =
        if a₁ = a₂ then ∑ y : e, L j₁ y * B a₁ y k else 0 := by
    rw [Finset.sum_eq_single a₁ (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, one_mul]
    by_cases ha : a₁ = a₂ <;> simp [ha]
  simp_rw [hinner]
  by_cases ha : a₁ = a₂
  · subst ha; simp [Finset.sum_mul]
  · simp [ha]

private lemma intermediateRight_blockDiag {ι e : Type*} [Fintype ι] [Fintype e] [DecidableEq ι]
    (B : ι → Matrix e e ℂ) (Φ_E : QuantumChannel e e) :
    CStarMatrix.ofMatrix.symm (intermediateRight (CStarMatrix.ofMatrix (blockDiag B)) Φ_E) =
      blockDiag fun a ↦ CStarMatrix.ofMatrix.symm (Φ_E (CStarMatrix.ofMatrix (B a))) := by
  classical
  obtain ⟨M, L, _, hΦE⟩ := exists_schrodingerKraus_fin Φ_E
  rw [intermediateRight_eq_sum_kronecker L hΦE, Equiv.symm_apply_apply]
  simp_rw [one_kronecker_mul_blockDiag, blockDiag_sum, hΦE, Equiv.symm_apply_apply]

private lemma unnormPost_intermediateRight {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_E : QuantumChannel e e) (A : Matrix s s ℂ) :
    unnormPost (CStarMatrix.ofMatrix.symm (intermediateRight ρ Φ_E)) A =
      CStarMatrix.ofMatrix.symm
        (Φ_E (CStarMatrix.ofMatrix (unnormPost (CStarMatrix.ofMatrix.symm ρ) A))) := by
  classical
  obtain ⟨M, L, _, hΦE⟩ := exists_schrodingerKraus_fin Φ_E
  let ρm := CStarMatrix.ofMatrix.symm ρ
  have hsum_mul :
      (A ⊗ₖ (1 : Matrix e e ℂ)) *
          (∑ μ : Fin M, ((1 : Matrix s s ℂ) ⊗ₖ L μ) * ρm * ((1 : Matrix s s ℂ) ⊗ₖ (L μ)ᴴ)) *
          (Aᴴ ⊗ₖ (1 : Matrix e e ℂ)) =
        ∑ μ : Fin M, ((1 : Matrix s s ℂ) ⊗ₖ L μ) *
          ((A ⊗ₖ (1 : Matrix e e ℂ)) * ρm * (Aᴴ ⊗ₖ (1 : Matrix e e ℂ))) *
          ((1 : Matrix s s ℂ) ⊗ₖ (L μ)ᴴ) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hL : (A ⊗ₖ (1 : Matrix e e ℂ)) * ((1 : Matrix s s ℂ) ⊗ₖ L μ) =
        ((1 : Matrix s s ℂ) ⊗ₖ L μ) * (A ⊗ₖ (1 : Matrix e e ℂ)) := by
      calc (A ⊗ₖ (1 : Matrix e e ℂ)) * ((1 : Matrix s s ℂ) ⊗ₖ L μ)
          = (A * 1) ⊗ₖ ((1 : Matrix e e ℂ) * L μ) := (Matrix.mul_kronecker_mul _ _ _ _).symm
        _ = (1 * A) ⊗ₖ (L μ * 1) := by simp
        _ = ((1 : Matrix s s ℂ) ⊗ₖ L μ) * (A ⊗ₖ (1 : Matrix e e ℂ)) :=
            Matrix.mul_kronecker_mul _ _ _ _
    have hR : ((1 : Matrix s s ℂ) ⊗ₖ (L μ)ᴴ) * (Aᴴ ⊗ₖ (1 : Matrix e e ℂ)) =
        (Aᴴ ⊗ₖ (1 : Matrix e e ℂ)) * ((1 : Matrix s s ℂ) ⊗ₖ (L μ)ᴴ) := by
      calc ((1 : Matrix s s ℂ) ⊗ₖ (L μ)ᴴ) * (Aᴴ ⊗ₖ (1 : Matrix e e ℂ))
          = (1 * Aᴴ) ⊗ₖ ((L μ)ᴴ * 1) := (Matrix.mul_kronecker_mul _ _ _ _).symm
        _ = (Aᴴ * 1) ⊗ₖ ((1 : Matrix e e ℂ) * (L μ)ᴴ) := by simp
        _ = (Aᴴ ⊗ₖ (1 : Matrix e e ℂ)) * ((1 : Matrix s s ℂ) ⊗ₖ (L μ)ᴴ) :=
            Matrix.mul_kronecker_mul _ _ _ _
    calc (A ⊗ₖ (1 : Matrix e e ℂ)) * (((1 : Matrix s s ℂ) ⊗ₖ L μ) * ρm *
            ((1 : Matrix s s ℂ) ⊗ₖ (L μ)ᴴ)) * (Aᴴ ⊗ₖ (1 : Matrix e e ℂ))
        = ((A ⊗ₖ (1 : Matrix e e ℂ)) * ((1 : Matrix s s ℂ) ⊗ₖ L μ)) * ρm *
            (((1 : Matrix s s ℂ) ⊗ₖ (L μ)ᴴ) * (Aᴴ ⊗ₖ (1 : Matrix e e ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix s s ℂ) ⊗ₖ L μ) *
            ((A ⊗ₖ (1 : Matrix e e ℂ)) * ρm * (Aᴴ ⊗ₖ (1 : Matrix e e ℂ))) *
            ((1 : Matrix s s ℂ) ⊗ₖ (L μ)ᴴ) := by
          rw [hL, hR]; simp only [Matrix.mul_assoc]
  rw [unnormPost, intermediateRight_eq_sum_kronecker L hΦE, show CStarMatrix.ofMatrix.symm ρ = ρm
    from rfl, hsum_mul, partialTraceLeft_sum]
  simp_rw [partialTraceLeft_one_kronecker_mul]
  rw [hΦE, Equiv.symm_apply_apply]
  rfl

private lemma trivial_povm_mem {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s]
    [DecidableEq e] (ρm : Matrix (s × e) (s × e) ℂ) :
    povmConditionalEntropy ρm (fun _ : Fin 1 ↦ (1 : Matrix s s ℂ)) ∈
      { x : ℝ | ∃ (m : ℕ) (A : Fin m → Matrix s s ℂ),
        (∑ a, (A a)ᴴ * A a = 1) ∧ x = povmConditionalEntropy ρm A } :=
  ⟨1, fun _ ↦ 1, by simp, rfl⟩

/-- **Classical Correlation Data Processing Inequality (Left Channel)**: for any bipartite
density matrix `ρ` and CPTP map `Φ_S`, `J_{S → E}((Φ_S ⊗ I_E)(ρ)) ≤ J_{S → E}(ρ)`. -/
theorem classicalCorrelation_intermediateLeft_le {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {ρ : CStarMatrix (s × e) (s × e) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) (Φ_S : QuantumChannel s s) :
    classicalCorrelation (CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S)) ≤
      classicalCorrelation (CStarMatrix.ofMatrix.symm ρ) := by
  let ρm := CStarMatrix.ofMatrix.symm ρ
  let σ := intermediateLeft ρ Φ_S
  let σm := CStarMatrix.ofMatrix.symm σ
  have hρm : ρm.IsDensityMatrix := (CStarMatrix.isDensityMatrix_def ρ).mp hρ
  have hσm : σm.IsDensityMatrix :=
    (CStarMatrix.isDensityMatrix_def σ).mp (isDensityMatrix_intermediateLeft ρ Φ_S hρ)
  obtain ⟨M, K, hK_sum, hΦS⟩ := exists_schrodingerKraus_fin Φ_S
  have h_inf_le : ∀ x ∈ { x : ℝ | ∃ (m : ℕ) (A : Fin m → Matrix s s ℂ),
      (∑ a, (A a)ᴴ * A a = 1) ∧ x = povmConditionalEntropy σm A },
      sInf { y : ℝ | ∃ (k : ℕ) (B : Fin k → Matrix s s ℂ),
        (∑ b, (B b)ᴴ * B b = 1) ∧ y = povmConditionalEntropy ρm B } ≤ x := by
    rintro x ⟨m, A, hA, rfl⟩
    let B : Fin (m * M) → Matrix s s ℂ := fun idx ↦
      let p := finProdFinEquiv.symm idx
      A p.1 * K p.2
    have hB : ∑ idx : Fin (m * M), (B idx)ᴴ * B idx = 1 := by
      rw [Equiv.sum_comp finProdFinEquiv.symm
        (fun p : Fin m × Fin M ↦ (A p.1 * K p.2)ᴴ * (A p.1 * K p.2)),
        Fintype.sum_prod_type, Finset.sum_comm]
      calc ∑ μ : Fin M, ∑ a : Fin m, (A a * K μ)ᴴ * (A a * K μ)
          = ∑ μ : Fin M, (K μ)ᴴ * (∑ a : Fin m, (A a)ᴴ * A a) * K μ := by
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by simp [hA, hK_sum]
    have hunnorm (a : Fin m) :
        unnormPost σm (A a) = ∑ μ : Fin M, unnormPost ρm (A a * K μ) := by
      have hmul :
          (A a ⊗ₖ (1 : Matrix e e ℂ)) *
              (∑ μ : Fin M, (K μ ⊗ₖ (1 : Matrix e e ℂ)) * ρm * ((K μ)ᴴ ⊗ₖ (1 : Matrix e e ℂ))) *
              ((A a)ᴴ ⊗ₖ (1 : Matrix e e ℂ)) =
            ∑ μ : Fin M, ((A a * K μ) ⊗ₖ (1 : Matrix e e ℂ)) * ρm *
              ((A a * K μ)ᴴ ⊗ₖ (1 : Matrix e e ℂ)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        have hL : (A a ⊗ₖ (1 : Matrix e e ℂ)) * (K μ ⊗ₖ (1 : Matrix e e ℂ)) =
            (A a * K μ) ⊗ₖ (1 : Matrix e e ℂ) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        have hR : ((K μ)ᴴ ⊗ₖ (1 : Matrix e e ℂ)) * ((A a)ᴴ ⊗ₖ (1 : Matrix e e ℂ)) =
            (A a * K μ)ᴴ ⊗ₖ (1 : Matrix e e ℂ) := by
          rw [Matrix.conjTranspose_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        calc (A a ⊗ₖ (1 : Matrix e e ℂ)) *
                ((K μ ⊗ₖ (1 : Matrix e e ℂ)) * ρm * ((K μ)ᴴ ⊗ₖ (1 : Matrix e e ℂ))) *
                ((A a)ᴴ ⊗ₖ (1 : Matrix e e ℂ))
            = ((A a ⊗ₖ (1 : Matrix e e ℂ)) * (K μ ⊗ₖ (1 : Matrix e e ℂ))) * ρm *
                (((K μ)ᴴ ⊗ₖ (1 : Matrix e e ℂ)) * ((A a)ᴴ ⊗ₖ (1 : Matrix e e ℂ))) := by
              simp only [Matrix.mul_assoc]
          _ = ((A a * K μ) ⊗ₖ (1 : Matrix e e ℂ)) * ρm *
                ((A a * K μ)ᴴ ⊗ₖ (1 : Matrix e e ℂ)) := by rw [hL, hR]
      rw [unnormPost, show σm = CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S) from rfl,
        intermediateLeft_eq_sum_kronecker K hΦS ρ, hmul, partialTraceLeft_sum]
      rfl
    have hterm (a : Fin m) :
        ∑ μ : Fin M, povmOutcomeProb ρm (A a * K μ) *
            (postMeasurementState ρm (A a * K μ)).vonNeumannEntropy ≤
          povmOutcomeProb σm (A a) * (postMeasurementState σm (A a)).vonNeumannEntropy := by
      have hp_eq : povmOutcomeProb σm (A a) = ∑ μ : Fin M, povmOutcomeProb ρm (A a * K μ) := by
        have htr := congrArg Matrix.trace (hunnorm a)
        rw [Matrix.trace_sum, unnormPost_trace hσm] at htr
        simp_rw [unnormPost_trace hρm, ← Complex.ofReal_sum] at htr
        exact Complex.ofReal_inj.mp htr
      by_cases hp0 : povmOutcomeProb σm (A a) = 0
      · have hq0 : ∀ μ ∈ Finset.univ, povmOutcomeProb ρm (A a * K μ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦ povmOutcomeProb_nonneg hρm _).mp
            (hp_eq.symm.trans hp0)
        rw [hp0, zero_mul]
        exact le_of_eq (Finset.sum_eq_zero fun μ hμ ↦ by simp [hq0 μ hμ])
      · have hp : 0 < povmOutcomeProb σm (A a) :=
          lt_of_le_of_ne (povmOutcomeProb_nonneg hσm (A a)) (Ne.symm hp0)
        let w : Fin M → ℝ := fun μ ↦ povmOutcomeProb ρm (A a * K μ) / povmOutcomeProb σm (A a)
        let τ : Fin M → Matrix e e ℂ := fun μ ↦ postMeasurementState ρm (A a * K μ)
        have hw0 : ∀ μ ∈ Finset.univ, 0 ≤ w μ := fun μ _ ↦
          div_nonneg (povmOutcomeProb_nonneg hρm _) hp.le
        have hw1 : ∑ μ ∈ Finset.univ, w μ = 1 := by
          rw [← Finset.sum_div, ← hp_eq, div_self hp0]
        have hτ : ∀ μ ∈ Finset.univ, (τ μ).PosSemidef := fun μ _ ↦ by
          by_cases hq : povmOutcomeProb ρm (A a * K μ) = 0
          · have hzero : unnormPost ρm (A a * K μ) = 0 := by
              refine (unnormPost_posSemidef hρm _).re_trace_eq_zero_iff.mp ?_
              simp [unnormPost_trace hρm, hq]
            dsimp only [τ]
            rw [postMeasurementState_def]
            change ((povmOutcomeProb ρm (A a * K μ) : ℂ)⁻¹ • unnormPost ρm (A a * K μ)).PosSemidef
            rw [hzero, smul_zero]; exact Matrix.PosSemidef.zero
          · exact (isDensityMatrix_postMeasurementState hρm
              (lt_of_le_of_ne (povmOutcomeProb_nonneg hρm _) (Ne.symm hq))).posSemidef
        have hsum_τ : ∑ μ ∈ Finset.univ, w μ • τ μ = postMeasurementState σm (A a) := by
          have hterm_smul (μ : Fin M) :
              w μ • τ μ = (povmOutcomeProb σm (A a))⁻¹ • unnormPost ρm (A a * K μ) := by
            rw [show w μ = (povmOutcomeProb σm (A a))⁻¹ * povmOutcomeProb ρm (A a * K μ) from
              div_eq_inv_mul _ _, mul_smul, ← unnormPost_eq_smul_postMeasurementState hρm]
          simp_rw [hterm_smul, ← Finset.smul_sum, ← hunnorm a]
          ext i j
          simp [postMeasurementState_def, unnormPost, Complex.real_smul]
        have hconc := Matrix.sum_mul_vonNeumannEntropy_le Finset.univ hw0 hw1 hτ
        rw [hsum_τ] at hconc
        have hmul := mul_le_mul_of_nonneg_left hconc hp.le
        rw [Finset.mul_sum] at hmul
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun μ _ ↦ ?_)) hmul
        dsimp only [w, τ]
        rw [← mul_assoc, mul_div_cancel₀ _ hp0]
    have hcond_le : povmConditionalEntropy ρm B ≤ povmConditionalEntropy σm A := by
      rw [povmConditionalEntropy_def, Equiv.sum_comp finProdFinEquiv.symm
        (fun p : Fin m × Fin M ↦ povmOutcomeProb ρm (A p.1 * K p.2) *
          (postMeasurementState ρm (A p.1 * K p.2)).vonNeumannEntropy),
        Fintype.sum_prod_type, povmConditionalEntropy_def]
      exact Finset.sum_le_sum fun a _ ↦ hterm a
    have hbdd : BddBelow { y : ℝ | ∃ (k : ℕ) (B : Fin k → Matrix s s ℂ),
        (∑ b, (B b)ᴴ * B b = 1) ∧ y = povmConditionalEntropy ρm B } := by
      refine ⟨0, fun y hy ↦ ?_⟩
      rcases hy with ⟨k, C, _, rfl⟩
      exact povmConditionalEntropy_nonneg hρm C
    exact le_trans (csInf_le hbdd ⟨m * M, B, hB, rfl⟩) hcond_le
  have hsInf_le := le_csInf ⟨_, trivial_povm_mem σm⟩ h_inf_le
  rw [classicalCorrelation_def, classicalCorrelation_def,
    show σm.partialTraceLeft = ρm.partialTraceLeft by
      rw [show σm = CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S) from rfl,
        ← ofMatrix_symm_reducedRight, reducedRight_intermediateLeft ρ Φ_S,
        ofMatrix_symm_reducedRight]]
  linarith

/-- **Classical Correlation Data Processing Inequality (Right Channel)**: for any bipartite
density matrix `ρ` and CPTP map `Φ_E`, `J_{S → E}((I_S ⊗ Φ_E)(ρ)) ≤ J_{S → E}(ρ)`. -/
theorem classicalCorrelation_intermediateRight_le {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {ρ : CStarMatrix (s × e) (s × e) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) (Φ_E : QuantumChannel e e) :
    classicalCorrelation (CStarMatrix.ofMatrix.symm (intermediateRight ρ Φ_E)) ≤
      classicalCorrelation (CStarMatrix.ofMatrix.symm ρ) := by
  let ρm := CStarMatrix.ofMatrix.symm ρ
  let ω := intermediateRight ρ Φ_E
  let ωm := CStarMatrix.ofMatrix.symm ω
  have hρm : ρm.IsDensityMatrix := (CStarMatrix.isDensityMatrix_def ρ).mp hρ
  have hωm : ωm.IsDensityMatrix :=
    (CStarMatrix.isDensityMatrix_def ω).mp (isDensityMatrix_intermediateRight ρ Φ_E hρ)
  have h_le_cond : ∀ x ∈ { x : ℝ | ∃ (m : ℕ) (A : Fin m → Matrix s s ℂ),
      (∑ a, (A a)ᴴ * A a = 1) ∧ x = povmConditionalEntropy ωm A },
      ωm.partialTraceLeft.vonNeumannEntropy - classicalCorrelation ρm ≤ x := by
    rintro x ⟨m, A, hA, rfl⟩
    let τ : CStarMatrix (Fin m × e) (Fin m × e) ℂ :=
      CStarMatrix.ofMatrix (blockDiag fun a ↦ unnormPost ρm (A a))
    have hτ : CStarMatrix.IsDensityMatrix τ :=
      (CStarMatrix.isDensityMatrix_def τ).mpr <| by
        simpa [τ] using isDensityMatrix_blockDiag_unnormPost hρm hA
    have hdpi := quantumMutualInfo_intermediateRight_le hτ Φ_E
    have hL : CStarMatrix.ofMatrix.symm (intermediateRight τ Φ_E) =
        blockDiag fun a ↦ unnormPost ωm (A a) := by
      dsimp only [τ, ωm, ω, ρm]
      rw [intermediateRight_blockDiag]
      congr 1; funext a
      exact (unnormPost_intermediateRight ρ Φ_E (A a)).symm
    rw [hL, show CStarMatrix.ofMatrix.symm τ = blockDiag fun a ↦ unnormPost ρm (A a) from
      Equiv.symm_apply_apply _ _, quantumMutualInfo_cqMatrix hωm hA,
      quantumMutualInfo_cqMatrix hρm hA] at hdpi
    have hbdd : BddBelow { y : ℝ | ∃ (k : ℕ) (B : Fin k → Matrix s s ℂ),
        (∑ b, (B b)ᴴ * B b = 1) ∧ y = povmConditionalEntropy ρm B } := by
      refine ⟨0, fun y hy ↦ ?_⟩
      rcases hy with ⟨k, C, _, rfl⟩
      exact povmConditionalEntropy_nonneg hρm C
    have hinf : sInf { y : ℝ | ∃ (k : ℕ) (B : Fin k → Matrix s s ℂ),
        (∑ b, (B b)ᴴ * B b = 1) ∧ y = povmConditionalEntropy ρm B } ≤
        povmConditionalEntropy ρm A :=
      csInf_le hbdd ⟨m, A, hA, rfl⟩
    rw [classicalCorrelation_def]
    linarith
  have hsInf_le := le_csInf ⟨_, trivial_povm_mem ωm⟩ h_le_cond
  rw [classicalCorrelation_def]
  linarith

private lemma intermediateRight_intermediateLeft_eq_of_isEnvariancePair {s e : Type*} [Fintype s]
    [Fintype e] {ρ : CStarMatrix (s × e) (s × e) ℂ} {Φ_S : QuantumChannel s s}
    {Φ_E : QuantumChannel e e} (henv : IsEnvariancePair ρ Φ_S Φ_E) :
    intermediateRight (intermediateLeft ρ Φ_S) Φ_E = ρ := by
  have hcomp : ((QuantumChannel.id s).kronecker Φ_E).comp (Φ_S.kronecker (QuantumChannel.id e)) =
      Φ_S.kronecker Φ_E := by
    refine QuantumChannel.ext fun X ↦ ?_
    change (((CompletelyPositiveMap.id (CStarMatrix s s ℂ)).kronecker Φ_E.toCP).comp
        (Φ_S.toCP.kronecker (CompletelyPositiveMap.id (CStarMatrix e e ℂ)))) X =
      (Φ_S.toCP.kronecker Φ_E.toCP) X
    rw [← CompletelyPositiveMap.kronecker_comp]
    have hL : (CompletelyPositiveMap.id (CStarMatrix s s ℂ)).comp Φ_S.toCP = Φ_S.toCP :=
      CompletelyPositiveMap.ext fun _ ↦ rfl
    have hR : Φ_E.toCP.comp (CompletelyPositiveMap.id (CStarMatrix e e ℂ)) = Φ_E.toCP :=
      CompletelyPositiveMap.ext fun _ ↦ rfl
    rw [hL, hR]
  rw [intermediateRight_def, intermediateLeft_def, ← QuantumChannel.comp_apply, hcomp,
    isEnvariancePair_iff.mp henv]

private lemma intermediateLeft_intermediateRight_eq_of_isEnvariancePair {s e : Type*} [Fintype s]
    [Fintype e] {ρ : CStarMatrix (s × e) (s × e) ℂ} {Φ_S : QuantumChannel s s}
    {Φ_E : QuantumChannel e e} (henv : IsEnvariancePair ρ Φ_S Φ_E) :
    intermediateLeft (intermediateRight ρ Φ_E) Φ_S = ρ := by
  rw [intermediateLeft_def, intermediateRight_def, ← QuantumChannel.comp_apply,
    kronecker_comp_id_left_right, isEnvariancePair_iff.mp henv]

/-- **General mixed-state correlation invariance (Eq. `(344)`)**: for any bipartite density
matrix `ρ` (`CStarMatrix.IsDensityMatrix ρ`) and any envariance pair `(Φ_S, Φ_E)`, the
intermediate channels `(Φ_S ⊗ I_E)` and `(I_S ⊗ Φ_E)` preserve quantum mutual information `I`,
both classical correlations `J_{S → E}` and `J_{E → S}`, and both quantum discords `D_{S → E}` and
`D_{E → S}`. -/
theorem correlations_invariant_of_isEnvariancePair {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {ρ : CStarMatrix (s × e) (s × e) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair ρ Φ_S Φ_E) :
    let σm := CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S)
    let ωm := CStarMatrix.ofMatrix.symm (intermediateRight ρ Φ_E)
    let ρm := CStarMatrix.ofMatrix.symm ρ
    σm.quantumMutualInfo = ρm.quantumMutualInfo ∧
    ωm.quantumMutualInfo = ρm.quantumMutualInfo ∧
    classicalCorrelation σm = classicalCorrelation ρm ∧
    classicalCorrelation ωm = classicalCorrelation ρm ∧
    classicalCorrelationRight σm = classicalCorrelationRight ρm ∧
    classicalCorrelationRight ωm = classicalCorrelationRight ρm ∧
    quantumDiscord σm = quantumDiscord ρm ∧
    quantumDiscord ωm = quantumDiscord ρm ∧
    quantumDiscordRight σm = quantumDiscordRight ρm ∧
    quantumDiscordRight ωm = quantumDiscordRight ρm := by
  have hσ := isDensityMatrix_intermediateLeft ρ Φ_S hρ
  have hω := isDensityMatrix_intermediateRight ρ Φ_E hρ
  have hIσ : (CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S)).quantumMutualInfo =
      (CStarMatrix.ofMatrix.symm ρ).quantumMutualInfo := by
    refine le_antisymm (quantumMutualInfo_intermediateLeft_le hρ Φ_S) ?_
    have hback := quantumMutualInfo_intermediateRight_le hσ Φ_E
    rwa [intermediateRight_intermediateLeft_eq_of_isEnvariancePair henv] at hback
  have hIω : (CStarMatrix.ofMatrix.symm (intermediateRight ρ Φ_E)).quantumMutualInfo =
      (CStarMatrix.ofMatrix.symm ρ).quantumMutualInfo := by
    refine le_antisymm (quantumMutualInfo_intermediateRight_le hρ Φ_E) ?_
    have hback := quantumMutualInfo_intermediateLeft_le hω Φ_S
    rwa [intermediateLeft_intermediateRight_eq_of_isEnvariancePair henv] at hback
  have hJσ : classicalCorrelation (CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S)) =
      classicalCorrelation (CStarMatrix.ofMatrix.symm ρ) := by
    refine le_antisymm (classicalCorrelation_intermediateLeft_le hρ Φ_S) ?_
    have hback := classicalCorrelation_intermediateRight_le hσ Φ_E
    rwa [intermediateRight_intermediateLeft_eq_of_isEnvariancePair henv] at hback
  have hJω : classicalCorrelation (CStarMatrix.ofMatrix.symm (intermediateRight ρ Φ_E)) =
      classicalCorrelation (CStarMatrix.ofMatrix.symm ρ) := by
    refine le_antisymm (classicalCorrelation_intermediateRight_le hρ Φ_E) ?_
    have hback := classicalCorrelation_intermediateLeft_le hω Φ_S
    rwa [intermediateLeft_intermediateRight_eq_of_isEnvariancePair henv] at hback
  have hswap_env := isEnvariancePair_swapCStar henv
  have hswap_dm := isDensityMatrix_swapCStar hρ
  have hswap_σ := isDensityMatrix_intermediateRight (swapCStar ρ) Φ_S hswap_dm
  have hswap_ω := isDensityMatrix_intermediateLeft (swapCStar ρ) Φ_E hswap_dm
  have hJRσ : classicalCorrelationRight (CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S)) =
      classicalCorrelationRight (CStarMatrix.ofMatrix.symm ρ) := by
    rw [classicalCorrelationRight_eq_classicalCorrelation_swapMatrix,
      classicalCorrelationRight_eq_classicalCorrelation_swapMatrix, swapMatrix_intermediateLeft,
      show swapMatrix (CStarMatrix.ofMatrix.symm ρ) =
        CStarMatrix.ofMatrix.symm (swapCStar ρ) from by simp [swapCStar]]
    refine le_antisymm (classicalCorrelation_intermediateRight_le hswap_dm Φ_S) ?_
    have hback := classicalCorrelation_intermediateLeft_le hswap_σ Φ_E
    rwa [intermediateLeft_intermediateRight_eq_of_isEnvariancePair hswap_env] at hback
  have hJRω : classicalCorrelationRight (CStarMatrix.ofMatrix.symm (intermediateRight ρ Φ_E)) =
      classicalCorrelationRight (CStarMatrix.ofMatrix.symm ρ) := by
    rw [classicalCorrelationRight_eq_classicalCorrelation_swapMatrix,
      classicalCorrelationRight_eq_classicalCorrelation_swapMatrix, swapMatrix_intermediateRight,
      show swapMatrix (CStarMatrix.ofMatrix.symm ρ) =
        CStarMatrix.ofMatrix.symm (swapCStar ρ) from by simp [swapCStar]]
    refine le_antisymm (classicalCorrelation_intermediateLeft_le hswap_dm Φ_E) ?_
    have hback := classicalCorrelation_intermediateRight_le hswap_ω Φ_S
    rwa [intermediateRight_intermediateLeft_eq_of_isEnvariancePair hswap_env] at hback
  refine ⟨hIσ, hIω, hJσ, hJω, hJRσ, hJRω, ?_, ?_, ?_, ?_⟩
  · rw [quantumDiscord_def, quantumDiscord_def, hIσ, hJσ]
  · rw [quantumDiscord_def, quantumDiscord_def, hIω, hJω]
  · rw [quantumDiscordRight_def, quantumDiscordRight_def, hIσ, hJRσ]
  · rw [quantumDiscordRight_def, quantumDiscordRight_def, hIω, hJRω]

/-- **Pure-state correlation invariance (Eq. `(344)` specialization)**: corollary of
`correlations_invariant_of_isEnvariancePair` for pure states `|ψ⟩⟨ψ|` across all five correlation
measures (`I`, `J_{S → E}`, `J_{E → S}`, `D_{S → E}`, `D_{E → S}`). -/
theorem correlations_invariant_of_pure_isEnvariancePair {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {ψ : s × e → ℂ} (hψ : IsUnitVec ψ)
    {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E) :
    let ρ := Matrix.pureVecDensity ψ
    let σ := CStarMatrix.ofMatrix.symm (intermediateLeft (CStarMatrix.pureState ψ) Φ_S)
    let ω := CStarMatrix.ofMatrix.symm (intermediateRight (CStarMatrix.pureState ψ) Φ_E)
    σ.quantumMutualInfo = ρ.quantumMutualInfo ∧
    ω.quantumMutualInfo = ρ.quantumMutualInfo ∧
    classicalCorrelation σ = classicalCorrelation ρ ∧
    classicalCorrelation ω = classicalCorrelation ρ ∧
    classicalCorrelationRight σ = classicalCorrelationRight ρ ∧
    classicalCorrelationRight ω = classicalCorrelationRight ρ ∧
    quantumDiscord σ = quantumDiscord ρ ∧
    quantumDiscord ω = quantumDiscord ρ ∧
    quantumDiscordRight σ = quantumDiscordRight ρ ∧
    quantumDiscordRight ω = quantumDiscordRight ρ := by
  have hρ : CStarMatrix.IsDensityMatrix (CStarMatrix.pureState ψ) :=
    (CStarMatrix.isDensityMatrix_def _).mpr <| by
      rw [ofMatrix_symm_pureState]; exact hψ.isDensityMatrix_pureVecDensity
  simpa only [ofMatrix_symm_pureState] using
    correlations_invariant_of_isEnvariancePair hρ henv

/-- **Non-vacuity mixed-state witness**: a strictly mixed correlated state `ρ = (1/2)(|00⟩⟨00| +
|11⟩⟨11|)` (`purity = 1/2`) paired with non-identity local Pauli-X channels `(Φ, Φ)` satisfies
`IsEnvariancePair` with nontrivial intermediate states `σ ≠ ρ`, `ω ≠ ρ` and invariant correlations
(by `correlations_invariant_of_isEnvariancePair`). -/
theorem exists_mixed_isEnvariancePair_nonpure :
    ∃ (ρ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (Φ_S Φ_E : QuantumChannel (Fin 2) (Fin 2)),
      CStarMatrix.IsDensityMatrix ρ ∧
      (CStarMatrix.ofMatrix.symm ρ).purity = 1 / 2 ∧
      (∀ ψ : Fin 2 × Fin 2 → ℂ, IsUnitVec ψ → ρ ≠ CStarMatrix.pureState ψ) ∧
      Φ_S ≠ QuantumChannel.id (Fin 2) ∧
      Φ_E ≠ QuantumChannel.id (Fin 2) ∧
      intermediateLeft ρ Φ_S ≠ ρ ∧
      intermediateRight ρ Φ_E ≠ ρ ∧
      IsEnvariancePair ρ Φ_S Φ_E ∧
      (CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S)).quantumMutualInfo =
        (CStarMatrix.ofMatrix.symm ρ).quantumMutualInfo ∧
      classicalCorrelation (CStarMatrix.ofMatrix.symm (intermediateLeft ρ Φ_S)) =
        classicalCorrelation (CStarMatrix.ofMatrix.symm ρ) ∧
      quantumDiscord (CStarMatrix.ofMatrix.symm (intermediateRight ρ Φ_E)) =
        quantumDiscord (CStarMatrix.ofMatrix.symm ρ) := by
  let d : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then ((2 : ℝ)⁻¹ : ℂ) else 0
  let ρm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.diagonal d
  let ρ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := CStarMatrix.ofMatrix ρm
  have hρm : ρm.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.diagonal fun p ↦ ?_, ?_⟩
    · by_cases h : p.1 = p.2 <;> simp [d, h]
    · simp only [ρm, Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two, d]
      norm_num
  have hρ : CStarMatrix.IsDensityMatrix ρ := (CStarMatrix.isDensityMatrix_def ρ).mpr hρm
  have hpur : (CStarMatrix.ofMatrix.symm ρ).purity = 1 / 2 := by
    rw [Equiv.symm_apply_apply, Matrix.purity_def, Matrix.trace]
    simp only [ρm, Matrix.diagonal_mul_diagonal, Matrix.diag_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, d]
    norm_num
  have hnot_pure : ∀ ψ : Fin 2 × Fin 2 → ℂ, IsUnitVec ψ → ρ ≠ CStarMatrix.pureState ψ := by
    intro ψ hψ heq
    have h1 := congrArg (fun X ↦ (CStarMatrix.ofMatrix.symm X).purity) heq
    rw [hpur, ofMatrix_symm_pureState,
      Matrix.purity_pureVecDensity_of_norm_eq_one (isUnitVec_iff.mp hψ)] at h1
    norm_num at h1
  let swapMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then (1 : ℂ) else 0
  have hswap_mul : swapMat * star swapMat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply, Matrix.star_apply]
  let swapU : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨swapMat, Matrix.mem_unitaryGroup_iff.mpr hswap_mul⟩
  let Φ : QuantumChannel (Fin 2) (Fin 2) := unitaryQuantumChannel swapU
  have hΦ_ne : Φ ≠ QuantumChannel.id (Fin 2) := fun h ↦ by
    have hval := congrArg (fun Λ : QuantumChannel _ _ ↦ Λ (CStarMatrix.stdBasis 0 0) 0 0) h
    have hL : Φ (CStarMatrix.stdBasis 0 0) 0 0 = 0 := by
      simp [Φ, unitaryQuantumChannel_apply, swapU, swapMat, CStarMatrix.ofMatrix_apply,
        Matrix.mul_apply, CStarMatrix.stdBasis_def, Matrix.single_apply]
    have hR : QuantumChannel.id (Fin 2) (CStarMatrix.stdBasis 0 0) 0 0 = 1 := by
      simp [QuantumChannel.id_apply, CStarMatrix.stdBasis_def]
    rw [hL, hR] at hval; exact zero_ne_one hval
  have hΦ_unit : ∀ X : CStarMatrix (Fin 2) (Fin 2) ℂ,
      Φ X = CStarMatrix.ofMatrix (∑ _ : Unit, swapMat * CStarMatrix.ofMatrix.symm X * swapMatᴴ) :=
    fun X ↦ by
      rw [Fintype.sum_unique]; apply CStarMatrix.ofMatrix.symm.injective
      change CStarMatrix.ofMatrix.symm (unitaryQuantumChannel swapU X) = _
      rw [unitaryQuantumChannel_apply]
  have henv : IsEnvariancePair ρ Φ Φ := by
    rw [isEnvariancePair_iff, ← kronecker_comp_id_left_right, QuantumChannel.comp_apply,
      ← intermediateRight_def, ← intermediateLeft_def]
    apply CStarMatrix.ofMatrix.symm.injective
    rw [intermediateLeft_eq_sum_kronecker (fun _ : Unit ↦ swapMat) hΦ_unit, Fintype.sum_unique,
      intermediateRight_eq_sum_kronecker (fun _ : Unit ↦ swapMat) hΦ_unit, Fintype.sum_unique,
      Equiv.symm_apply_apply]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [ρm, d, swapMat, Matrix.mul_apply, Fintype.sum_prod_type]
  have hσ_ne : intermediateLeft ρ Φ ≠ ρ := fun h ↦ by
    have h1 := congrArg (fun X : CStarMatrix _ _ ℂ ↦ CStarMatrix.ofMatrix.symm X (0, 0) (0, 0)) h
    rw [intermediateLeft_eq_sum_kronecker (fun _ : Unit ↦ swapMat) hΦ_unit, Fintype.sum_unique,
      Equiv.symm_apply_apply] at h1
    simp [ρm, d, swapMat, Matrix.mul_apply, Fintype.sum_prod_type] at h1
  have hω_ne : intermediateRight ρ Φ ≠ ρ := fun h ↦ by
    have h1 := congrArg (fun X : CStarMatrix _ _ ℂ ↦ CStarMatrix.ofMatrix.symm X (0, 0) (0, 0)) h
    rw [intermediateRight_eq_sum_kronecker (fun _ : Unit ↦ swapMat) hΦ_unit, Fintype.sum_unique,
      Equiv.symm_apply_apply] at h1
    simp [ρm, d, swapMat, Matrix.mul_apply, Fintype.sum_prod_type] at h1
  obtain ⟨hIσ, _, hJσ, _, _, _, _, hDω, _, _⟩ := correlations_invariant_of_isEnvariancePair hρ henv
  exact ⟨ρ, Φ, Φ, hρ, hpur, hnot_pure, hΦ_ne, hΦ_ne, hσ_ne, hω_ne, henv, hIσ, hJσ, hDω⟩

end MixedCorrelationInvariance

/-! ### Section 3: Counterexample for Missing Partial Trace in Eq. `(773)` -/

section Eq773Counterexample

/-- Literal untraced formula `(A ⊗ I_E) ρ (A† ⊗ I_E) / p_a` printed in Appendix A Eq. `(773)` of
`outputFinal.tex:773`, which omits the partial trace `Tr_S` over subsystem `S`. -/
def eq773LiteralPostState {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    (ρ : Matrix (s × e) (s × e) ℂ) (A : Matrix s s ℂ) : Matrix (s × e) (s × e) ℂ :=
  (povmOutcomeProb ρ A : ℂ)⁻¹ •
    ((A ⊗ₖ (1 : Matrix e e ℂ)) * ρ * (Aᴴ ⊗ₖ (1 : Matrix e e ℂ)))

/-- Definitional unfolding of `eq773LiteralPostState`. -/
theorem eq773LiteralPostState_def {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    (ρ : Matrix (s × e) (s × e) ℂ) (A : Matrix s s ℂ) :
    eq773LiteralPostState ρ A =
      (povmOutcomeProb ρ A : ℂ)⁻¹ •
        ((A ⊗ₖ (1 : Matrix e e ℂ)) * ρ * (Aᴴ ⊗ₖ (1 : Matrix e e ℂ))) := by rfl

/-- **Formal counterexample to literal Appendix A Eq. `(773)`**: on the maximally entangled
two-qubit Bell state `ρ = |Φ⁺⟩⟨Φ⁺|` (`ρ.IsDensityMatrix`) and the complete trivial single-outcome
POVM `{I_S}` (`A 0 = 1`), the literal untraced operator `eq773LiteralPostState ρ (A 0)` equals `ρ`
(with entropy `0`), whereas the true reduced conditional state `postMeasurementState ρ (A 0)` on
subsystem `E` has entropy `log 2` (`povmConditionalEntropy ρ A = log 2 ≠ 0`). -/
theorem counterexample_eq773_missing_partialTrace :
    let ρ := Matrix.pureVecDensity Matrix.bellState
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    ρ.IsDensityMatrix ∧
    (∑ a : Fin 1, (A a)ᴴ * A a = 1) ∧
    povmOutcomeProb ρ (A 0) = 1 ∧
    eq773LiteralPostState ρ (A 0) = ρ ∧
    (eq773LiteralPostState ρ (A 0)).vonNeumannEntropy = 0 ∧
    (postMeasurementState ρ (A 0)).vonNeumannEntropy = Real.log 2 ∧
    (∑ a : Fin 1, povmOutcomeProb ρ (A a) * (eq773LiteralPostState ρ (A a)).vonNeumannEntropy) ≠
      povmConditionalEntropy ρ A ∧
    (eq773LiteralPostState ρ (A 0)).vonNeumannEntropy ≠
      (postMeasurementState ρ (A 0)).vonNeumannEntropy := by
  let ρ := Matrix.pureVecDensity Matrix.bellState
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  have hρ : ρ.IsDensityMatrix := Matrix.isDensityMatrix_pureVecDensity_bellState
  have hA : ∑ a : Fin 1, (A a)ᴴ * A a = 1 := by simp [A]
  have hp : povmOutcomeProb ρ (A 0) = 1 := by
    rw [povmOutcomeProb_eq_trace_reduced]
    simp [A, hρ.trace]
  have heq : eq773LiteralPostState ρ (A 0) = ρ := by
    rw [eq773LiteralPostState_def, hp]
    simp [A]
  have hlit_ent : (eq773LiteralPostState ρ (A 0)).vonNeumannEntropy = 0 := by
    rw [heq]; exact Matrix.vonNeumannEntropy_pureVecDensity Matrix.sum_norm_sq_bellState
  have hpost_ent : (postMeasurementState ρ (A 0)).vonNeumannEntropy = Real.log 2 := by
    have hpost : postMeasurementState ρ (A 0) = ρ.partialTraceLeft := by
      rw [postMeasurementState_def, hp]
      simp [A]
    rw [hpost]
    simp only [ρ, Matrix.partialTraceLeft_pureVecDensity_bellState,
      ← Matrix.partialTraceRight_pureVecDensity_bellState,
      Matrix.vonNeumannEntropy_partialTraceRight_bellState]
  have hlog_ne : (0 : ℝ) ≠ Real.log 2 := (Real.log_pos one_lt_two).ne
  refine ⟨hρ, hA, hp, heq, hlit_ent, hpost_ent, ?_, ?_⟩
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      povmConditionalEntropy_def]
    rw [hp, hlit_ent, hpost_ent, mul_zero, one_mul]
    exact hlog_ne
  · rw [hlit_ent, hpost_ent]; exact hlog_ne

end Eq773Counterexample

end Papers.arxiv_2503_10400
