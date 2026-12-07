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

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Preliminary Lemma and POVM Primitives

Formalization of Sections 2.2–2.3 and Appendices A–B of `arXiv:2503.10400v3` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), without external megatheorems:

1. Marginal reduced states and fixed-point equations (`eq:reduced`, `eq:fixedpoint`, and marginal
   invariance of the intermediate states `σ` and `ω`).
2. Pure-state Kraus extremality (`pureState_eq_sum_pureState_iff`) and a direct linear-algebraic
   proof of Lemma 1 (`lemma1`, `lemma1_intermediateLeft_pure`, `lemma1_intermediateRight_pure`).
3. Appendix A POVM probabilities, post-measurement states, conditional entropy nonnegativity, and
   pure-state classical correlations and quantum discord (`J_{S → E}`, `J_{E → S}`, `D_{S → E}`,
   `D_{E → S}`). General mixed-state correlation invariance (Eq. `(344)`) via data processing
   inequalities is proved in `Papers.«arxiv-2503.10400».CorrelationInvariance`.

## Main declarations

- `Papers.«arxiv-2503.10400».reducedLeft_kronecker`,
  `Papers.«arxiv-2503.10400».reducedRight_kronecker`,
  `Papers.«arxiv-2503.10400».reducedLeft_fixed_of_isEnvariancePair`,
  `Papers.«arxiv-2503.10400».reducedRight_fixed_of_isEnvariancePair`,
  `Papers.«arxiv-2503.10400».reducedLeft_intermediateLeft`,
  `Papers.«arxiv-2503.10400».reducedRight_intermediateLeft`,
  `Papers.«arxiv-2503.10400».reducedLeft_intermediateRight`,
  `Papers.«arxiv-2503.10400».reducedRight_intermediateRight`.
- `Papers.«arxiv-2503.10400».pureState_eq_sum_pureState_iff`,
  `Papers.«arxiv-2503.10400».lemma1_intermediateLeft_pure`,
  `Papers.«arxiv-2503.10400».lemma1_intermediateRight_pure`,
  `Papers.«arxiv-2503.10400».lemma1`.
- `Papers.«arxiv-2503.10400».povmOutcomeProb_eq_trace_reduced`,
  `Papers.«arxiv-2503.10400».povmOutcomeProb_nonneg`,
  `Papers.«arxiv-2503.10400».sum_povmOutcomeProb_eq_one`,
  `Papers.«arxiv-2503.10400».isDensityMatrix_postMeasurementState`,
  `Papers.«arxiv-2503.10400».povmConditionalEntropy_nonneg`,
  `Papers.«arxiv-2503.10400».classicalCorrelation_pureVecDensity`,
  `Papers.«arxiv-2503.10400».quantumDiscord_pureVecDensity`,
  `Papers.«arxiv-2503.10400».classicalCorrelationRight_pureVecDensity`,
  `Papers.«arxiv-2503.10400».quantumDiscordRight_pureVecDensity`,
  `Papers.«arxiv-2503.10400».exists_pure_isEnvariancePair_bellState`.

## Source correspondence

Corresponds to `outputFinal.tex` (`arXiv:2503.10400v3`):
Sections 2.2–2.3 (lines 306–367), Appendix A (lines 740–780), and Appendix B (lines 783–811).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10400

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

open QuantumInformation

/-! ### Section 1: Reduced States and Fixed-Point Equations -/

section ReducedAndFixedPoint

/-- Underlying matrix of `reducedLeft ρ` is `(CStarMatrix.ofMatrix.symm ρ).partialTraceRight`. -/
@[simp]
theorem ofMatrix_symm_reducedLeft {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) :
    CStarMatrix.ofMatrix.symm (reducedLeft ρ) =
      (CStarMatrix.ofMatrix.symm ρ).partialTraceRight := by
  rw [reducedLeft_def, CStarMatrix.partialTraceRightCP_def, Equiv.symm_apply_apply]

/-- Underlying matrix of `reducedRight ρ` is `(CStarMatrix.ofMatrix.symm ρ).partialTraceLeft`. -/
@[simp]
theorem ofMatrix_symm_reducedRight {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) :
    CStarMatrix.ofMatrix.symm (reducedRight ρ) =
      (CStarMatrix.ofMatrix.symm ρ).partialTraceLeft := by
  rw [reducedRight_def, CStarMatrix.partialTraceLeftCP_def, Equiv.symm_apply_apply]

/-- Tracing out the environment after `Φ_S ⊗ Φ_E` yields `Φ_S (reducedLeft ρ)`. -/
theorem reducedLeft_kronecker {s₁ s₂ e₁ e₂ : Type*}
    [Fintype s₁] [Fintype s₂] [Fintype e₁] [Fintype e₂]
    (Φ_S : QuantumChannel s₁ s₂) (Φ_E : QuantumChannel e₁ e₂)
    (ρ : CStarMatrix (s₁ × e₁) (s₁ × e₁) ℂ) :
    reducedLeft ((Φ_S.kronecker Φ_E) ρ) = Φ_S (reducedLeft ρ) := by
  rw [reducedLeft_def, ← QuantumChannel.partialTraceRight_apply, ← QuantumChannel.comp_apply,
    QuantumChannel.partialTraceRight_comp_kronecker, QuantumChannel.comp_apply,
    QuantumChannel.partialTraceRight_apply, reducedLeft_def]

/-- Tracing out the system after `Φ_S ⊗ Φ_E` yields `Φ_E (reducedRight ρ)`. -/
theorem reducedRight_kronecker {s₁ s₂ e₁ e₂ : Type*}
    [Fintype s₁] [Fintype s₂] [Fintype e₁] [Fintype e₂]
    (Φ_S : QuantumChannel s₁ s₂) (Φ_E : QuantumChannel e₁ e₂)
    (ρ : CStarMatrix (s₁ × e₁) (s₁ × e₁) ℂ) :
    reducedRight ((Φ_S.kronecker Φ_E) ρ) = Φ_E (reducedRight ρ) := by
  rw [reducedRight_def, ← QuantumChannel.partialTraceLeft_apply, ← QuantumChannel.comp_apply,
    QuantumChannel.partialTraceLeft_comp_kronecker, QuantumChannel.comp_apply,
    QuantumChannel.partialTraceLeft_apply, reducedRight_def]

/-- Under envariance, `reducedLeft ρ` is a fixed point of `Φ_S` (Eq. `(328)`). -/
theorem reducedLeft_fixed_of_isEnvariancePair {s e : Type*} [Fintype s] [Fintype e]
    {ρ : CStarMatrix (s × e) (s × e) ℂ} {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair ρ Φ_S Φ_E) :
    Φ_S (reducedLeft ρ) = reducedLeft ρ := by
  rw [← reducedLeft_kronecker Φ_S Φ_E ρ, isEnvariancePair_iff.mp henv]

/-- Under envariance, `reducedRight ρ` is a fixed point of `Φ_E` (Eq. `(329)`). -/
theorem reducedRight_fixed_of_isEnvariancePair {s e : Type*} [Fintype s] [Fintype e]
    {ρ : CStarMatrix (s × e) (s × e) ℂ} {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair ρ Φ_S Φ_E) :
    Φ_E (reducedRight ρ) = reducedRight ρ := by
  rw [← reducedRight_kronecker Φ_S Φ_E ρ, isEnvariancePair_iff.mp henv]

/-- Under envariance, `σ = intermediateLeft ρ Φ_S` has left marginal `reducedLeft ρ`. -/
theorem reducedLeft_intermediateLeft {s e : Type*} [Fintype s] [Fintype e]
    {ρ : CStarMatrix (s × e) (s × e) ℂ} {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair ρ Φ_S Φ_E) :
    reducedLeft (intermediateLeft ρ Φ_S) = reducedLeft ρ := by
  rw [intermediateLeft_def, reducedLeft_kronecker, reducedLeft_fixed_of_isEnvariancePair henv]

/-- The left intermediate state `σ = (Φ_S ⊗ I_E)(ρ)` preserves `reducedRight ρ`. -/
theorem reducedRight_intermediateLeft {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_S : QuantumChannel s s) :
    reducedRight (intermediateLeft ρ Φ_S) = reducedRight ρ := by
  rw [intermediateLeft_def, reducedRight_kronecker, QuantumChannel.id_apply]

/-- The right intermediate state `ω = (I_S ⊗ Φ_E)(ρ)` preserves `reducedLeft ρ`. -/
theorem reducedLeft_intermediateRight {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_E : QuantumChannel e e) :
    reducedLeft (intermediateRight ρ Φ_E) = reducedLeft ρ := by
  rw [intermediateRight_def, reducedLeft_kronecker, QuantumChannel.id_apply]

/-- Under envariance, `ω = intermediateRight ρ Φ_E` has right marginal `reducedRight ρ`. -/
theorem reducedRight_intermediateRight {s e : Type*} [Fintype s] [Fintype e]
    {ρ : CStarMatrix (s × e) (s × e) ℂ} {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair ρ Φ_S Φ_E) :
    reducedRight (intermediateRight ρ Φ_E) = reducedRight ρ := by
  rw [intermediateRight_def, reducedRight_kronecker, reducedRight_fixed_of_isEnvariancePair henv]

end ReducedAndFixedPoint

/-! ### Section 2: Pure-State Kraus Extremality and Proof of Lemma 1 -/

section PureStateAndLemma1

private lemma pureState_smul {n : Type*} (c : ℂ) (v : n → ℂ) :
    CStarMatrix.pureState (c • v) = ((‖c‖ ^ 2 : ℝ) : ℂ) • CStarMatrix.pureState v := by
  ext i j
  simp only [CStarMatrix.pureState_apply, Pi.smul_apply, smul_eq_mul, CStarMatrix.smul_apply]
  have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [star_mul', ← hc]; ring

private lemma pureState_quadForm {n : Type*} [Fintype n] (w u : n → ℂ) :
    (∑ i : n, ∑ j : n, star (w i) * CStarMatrix.pureState u i j * w j) =
      ((‖∑ i : n, star (w i) * u i‖ ^ 2 : ℝ) : ℂ) := by
  have hsplit : (∑ i : n, ∑ j : n, star (w i) * (u i * star (u j)) * w j) =
      (∑ i : n, star (w i) * u i) * ∑ j : n, star (u j) * w j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hconj : (∑ j : n, star (u j) * w j) = star (∑ i : n, star (w i) * u i) := by
    simp [star_mul', mul_comm]
  simp only [CStarMatrix.pureState_apply]
  rw [hsplit, hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Pure-state extremality**: a finite sum `∑ μ, |v_μ⟩⟨v_μ|` equals a normalized pure state
`|ψ⟩⟨ψ|` if and only if each `v_μ` is a scalar multiple `α_μ • ψ` with `∑ μ, ‖α_μ‖^2 = 1`. -/
theorem pureState_eq_sum_pureState_iff {ι n : Type*} [Fintype ι] [Fintype n]
    {ψ : n → ℂ} (hψ : IsUnitVec ψ) (v : ι → n → ℂ) :
    (∑ μ : ι, CStarMatrix.pureState (v μ) = CStarMatrix.pureState ψ) ↔
      ∃ α : ι → ℂ, (∀ μ, v μ = α μ • ψ) ∧ ∑ μ : ι, ‖α μ‖ ^ 2 = 1 := by
  constructor
  · intro hsum
    let α : ι → ℂ := fun μ ↦ ∑ i : n, star (ψ i) * v μ i
    have hv_eq : ∀ μ : ι, v μ = α μ • ψ := fun μ ↦ by
      let w : n → ℂ := v μ - α μ • ψ
      have hψ_unit : ∑ i : n, star (ψ i) * ψ i = 1 := by
        simpa [mul_comm] using hψ.sum_mul_star
      have h_ortho : ∑ i : n, star (ψ i) * w i = 0 := by
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
        have hmul : ∑ i : n, star (ψ i) * (α μ * ψ i) = α μ * ∑ i : n, star (ψ i) * ψ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hmul, hψ_unit, mul_one, sub_self]
      have h_ortho_conj : ∑ i : n, star (w i) * ψ i = 0 := by
        have hstar : star (∑ i : n, star (ψ i) * w i) = 0 := by rw [h_ortho, star_zero]
        simpa [star_mul', mul_comm] using hstar
      have hquad_sum : (∑ ν : ι, ‖∑ i : n, star (w i) * v ν i‖ ^ 2) = 0 := by
        have heq := congrArg
          (fun M : CStarMatrix n n ℂ ↦ ∑ i : n, ∑ j : n, star (w i) * M i j * w j) hsum
        have hlhs :
            (∑ i : n, ∑ j : n, star (w i) * (∑ ν : ι, CStarMatrix.pureState (v ν)) i j * w j) =
              ∑ ν : ι, ((‖∑ i : n, star (w i) * v ν i‖ ^ 2 : ℝ) : ℂ) := by
          calc ∑ i : n, ∑ j : n, star (w i) * (∑ ν : ι, CStarMatrix.pureState (v ν)) i j * w j
              = ∑ i : n, ∑ j : n, ∑ ν : ι,
                  star (w i) * CStarMatrix.pureState (v ν) i j * w j := by
                simp_rw [CStarMatrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
            _ = ∑ i : n, ∑ ν : ι, ∑ j : n,
                  star (w i) * CStarMatrix.pureState (v ν) i j * w j :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            _ = ∑ ν : ι, ∑ i : n, ∑ j : n,
                  star (w i) * CStarMatrix.pureState (v ν) i j * w j := Finset.sum_comm
            _ = ∑ ν : ι, ((‖∑ i : n, star (w i) * v ν i‖ ^ 2 : ℝ) : ℂ) :=
                Finset.sum_congr rfl fun ν _ ↦ pureState_quadForm w (v ν)
        rw [hlhs, pureState_quadForm w ψ, h_ortho_conj, norm_zero, sq, mul_zero,
          Complex.ofReal_zero, ← Complex.ofReal_sum] at heq
        exact Complex.ofReal_eq_zero.mp heq
      have h_wv : ∑ i : n, star (w i) * v μ i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun ν _ ↦ sq_nonneg _)).mp
          hquad_sum μ (Finset.mem_univ μ)))
      have hw_norm_sq : ∑ i : n, ‖w i‖ ^ 2 = 0 := by
        have hcomp : ((∑ i : n, ‖w i‖ ^ 2 : ℝ) : ℂ) = 0 := by
          have hterm (i : n) : ((‖w i‖ ^ 2 : ℝ) : ℂ) = star (w i) * w i := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp_rw [Complex.ofReal_sum, hterm]
          calc ∑ i : n, star (w i) * w i
              = ∑ i : n, (star (w i) * v μ i - α μ * (star (w i) * ψ i)) :=
                Finset.sum_congr rfl fun i _ ↦ by
                  simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
            _ = (∑ i : n, star (w i) * v μ i) - α μ * ∑ i : n, star (w i) * ψ i := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            _ = 0 := by rw [h_wv, h_ortho_conj, mul_zero, sub_zero]
        exact Complex.ofReal_eq_zero.mp hcomp
      ext i
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp
          hw_norm_sq i (Finset.mem_univ i))))
    refine ⟨α, hv_eq, ?_⟩
    have htr := congrArg CStarMatrix.trace hsum
    rw [CStarMatrix.trace_sum, CStarMatrix.trace_pureState, hψ.sum_mul_star] at htr
    have hlhs : (∑ μ : ι, CStarMatrix.trace (CStarMatrix.pureState (v μ))) =
        ((∑ μ : ι, ‖α μ‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hv_eq, pureState_smul, CStarMatrix.trace_smul, smul_eq_mul,
        CStarMatrix.trace_pureState, hψ.sum_mul_star, mul_one, Complex.ofReal_sum]
    rw [hlhs] at htr
    exact Complex.ofReal_inj.mp htr
  · rintro ⟨α, hv_eq, hα⟩
    calc ∑ μ : ι, CStarMatrix.pureState (v μ)
        = ∑ μ : ι, ((‖α μ‖ ^ 2 : ℝ) : ℂ) • CStarMatrix.pureState ψ :=
          Finset.sum_congr rfl fun μ _ ↦ by rw [hv_eq μ, pureState_smul]
      _ = ((∑ μ : ι, ‖α μ‖ ^ 2 : ℝ) : ℂ) • CStarMatrix.pureState ψ := by
          rw [← Finset.sum_smul, Complex.ofReal_sum]
      _ = CStarMatrix.pureState ψ := by rw [hα, Complex.ofReal_one, one_smul]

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

private lemma mul_pureVecDensity_mul_conjTranspose {m n : Type*} [Fintype n]
    (M : Matrix m n ℂ) (v : n → ℂ) :
    M * Matrix.pureVecDensity v * Mᴴ = Matrix.pureVecDensity (M *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.pureVecDensity_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct]
  calc ∑ k : n, (∑ l : n, M i l * (v l * star (v k))) * star (M j k)
      = ∑ k : n, (∑ l : n, M i l * v l) * (star (v k) * star (M j k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = (∑ l : n, M i l * v l) * star (∑ k : n, M j k * v k) := by
        rw [← Finset.mul_sum]; simp [star_mul', mul_comm]

private lemma kronecker_schrodingerKraus_pureState {ι κ s e : Type*}
    [Fintype ι] [Fintype κ] [Fintype s] [Fintype e]
    (Φ_S : QuantumChannel s s) (Φ_E : QuantumChannel e e)
    (Km : ι → Matrix s s ℂ) (Lm : κ → Matrix e e ℂ)
    (hS : ∀ A, Φ_S A =
      ∑ μ, CStarMatrix.ofMatrix (Km μ) * A * (CStarMatrix.ofMatrix (Km μ)).conjTranspose)
    (hE : ∀ B, Φ_E B =
      ∑ ν, CStarMatrix.ofMatrix (Lm ν) * B * (CStarMatrix.ofMatrix (Lm ν)).conjTranspose)
    (ψ : s × e → ℂ) :
    (Φ_S.kronecker Φ_E) (CStarMatrix.pureState ψ) =
      ∑ p : ι × κ, CStarMatrix.pureState ((Km p.1 ⊗ₖ Lm p.2) *ᵥ ψ) := by
  classical
  let L₁ := (Φ_S.kronecker Φ_E).toCP.toLinearMap
  let L₂ := (CStarMatrix.schrodingerKrausMap fun p : ι × κ ↦
    CStarMatrix.ofMatrix (Km p.1 ⊗ₖ Lm p.2)).toLinearMap
  have hL : L₁ = L₂ := by
    refine LinearMap.ext fun X ↦ ?_
    rw [CStarMatrix.matrix_eq_sum_stdBasis X, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, map_smul]
    congr 1
    have hbasis : CStarMatrix.stdBasis p q =
        CStarMatrix.ofMatrix
          (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
      rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
    have hS' : CStarMatrix.ofMatrix.symm (Φ_S (CStarMatrix.stdBasis p.1 q.1)) =
        ∑ μ : ι, Km μ * Matrix.single p.1 q.1 (1 : ℂ) * (Km μ)ᴴ := by
      rw [hS, ofMatrix_symm_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by
        simp only [ofMatrix_symm_mul_rect, ofMatrix_symm_conjTranspose, Equiv.symm_apply_apply,
          CStarMatrix.stdBasis_def]
    have hE' : CStarMatrix.ofMatrix.symm (Φ_E (CStarMatrix.stdBasis p.2 q.2)) =
        ∑ ν : κ, Lm ν * Matrix.single p.2 q.2 (1 : ℂ) * (Lm ν)ᴴ := by
      rw [hE, ofMatrix_symm_sum]
      exact Finset.sum_congr rfl fun ν _ ↦ by
        simp only [ofMatrix_symm_mul_rect, ofMatrix_symm_conjTranspose, Equiv.symm_apply_apply,
          CStarMatrix.stdBasis_def]
    have hprod :
        (CStarMatrix.ofMatrix.symm (Φ_S (CStarMatrix.stdBasis p.1 q.1))) ⊗ₖ
            (CStarMatrix.ofMatrix.symm (Φ_E (CStarMatrix.stdBasis p.2 q.2))) =
          ∑ r : ι × κ, (Km r.1 ⊗ₖ Lm r.2) *
            (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) *
            (Km r.1 ⊗ₖ Lm r.2)ᴴ := by
      rw [hS', hE']
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.kronecker_apply, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [mul_mul_mul_comm, Finset.sum_mul_sum, star_mul']
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    change (Φ_S.kronecker Φ_E) (CStarMatrix.stdBasis p q) =
      CStarMatrix.schrodingerKrausMap
        (fun r : ι × κ ↦ CStarMatrix.ofMatrix (Km r.1 ⊗ₖ Lm r.2)) (CStarMatrix.stdBasis p q)
    rw [← QuantumChannel.toCP_apply, QuantumChannel.toCP_kronecker,
      CStarMatrix.schrodingerKrausMap_apply]
    conv_lhs => rw [hbasis, CompletelyPositiveMap.kronecker_ofMatrix_kronecker]
    rw [show CStarMatrix.ofMatrix (Matrix.single p.1 q.1 (1 : ℂ)) = CStarMatrix.stdBasis p.1 q.1
      from CStarMatrix.stdBasis_def p.1 q.1 |>.symm]
    rw [show CStarMatrix.ofMatrix (Matrix.single p.2 q.2 (1 : ℂ)) = CStarMatrix.stdBasis p.2 q.2
      from CStarMatrix.stdBasis_def p.2 q.2 |>.symm]
    simp only [QuantumChannel.toCP_apply]
    rw [hprod]
    apply CStarMatrix.ofMatrix.symm.injective
    simp only [ofMatrix_symm_sum, ofMatrix_symm_mul_rect, ofMatrix_symm_conjTranspose,
      Equiv.symm_apply_apply]
    rw [hbasis, Equiv.symm_apply_apply]
  have hψ := congrArg (fun f : CStarMatrix (s × e) (s × e) ℂ →ₗ[ℂ]
      CStarMatrix (s × e) (s × e) ℂ ↦ f (CStarMatrix.pureState ψ)) hL
  change (Φ_S.kronecker Φ_E) (CStarMatrix.pureState ψ) =
    CStarMatrix.schrodingerKrausMap
      (fun p : ι × κ ↦ CStarMatrix.ofMatrix (Km p.1 ⊗ₖ Lm p.2)) (CStarMatrix.pureState ψ) at hψ
  rw [hψ, CStarMatrix.schrodingerKrausMap_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  apply CStarMatrix.ofMatrix.symm.injective
  rw [ofMatrix_symm_mul_rect, ofMatrix_symm_mul_rect, ofMatrix_symm_conjTranspose,
    Equiv.symm_apply_apply, ofMatrix_symm_pureState, ofMatrix_symm_pureState,
    mul_pureVecDensity_mul_conjTranspose]

private lemma left_mul_eq_smul_of_kraus_eq_smul {s e ι κ : Type*} [Fintype s] [Fintype e]
    (Ψ : Matrix s e ℂ) (K : ι → Matrix s s ℂ) (M : κ → Matrix e e ℂ) (α : ι × κ → ℂ)
    (h : ∀ μ ν, K μ * Ψ * M ν = α (μ, ν) • Ψ) (hα : ∃ p, α p ≠ 0) :
    ∃ (μ₀ : ι) (c : ι → ℂ), ∀ μ, K μ * Ψ = c μ • (K μ₀ * Ψ) := by
  classical
  obtain ⟨⟨μ₀, ν₀⟩, hα₀⟩ := hα
  let B : Matrix s e ℂ := Ψ * M ν₀
  have hle : LinearMap.range B.mulVecLin ≤ LinearMap.range Ψ.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact ⟨M ν₀ *ᵥ x, by simp [B, Matrix.mulVec_mulVec]⟩
  have h0 : K μ₀ * B = α (μ₀, ν₀) • Ψ := by simpa [B, Matrix.mul_assoc] using h μ₀ ν₀
  have hΨ_eq : Ψ = ((α (μ₀, ν₀))⁻¹ • K μ₀) * B := by
    rw [Matrix.smul_mul, h0, smul_smul, inv_mul_cancel₀ hα₀, one_smul]
  have hfin : Module.finrank ℂ (LinearMap.range Ψ.mulVecLin) ≤
      Module.finrank ℂ (LinearMap.range B.mulVecLin) := by
    have hcomp : Ψ.mulVecLin = ((α (μ₀, ν₀))⁻¹ • K μ₀).mulVecLin.comp B.mulVecLin := by
      ext x j
      conv_lhs => rw [hΨ_eq]
      simp
    rw [hcomp, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have hrange := Submodule.eq_of_le_of_finrank_le hle hfin
  let c : ι → ℂ := fun μ ↦ α (μ, ν₀) / α (μ₀, ν₀)
  refine ⟨μ₀, c, fun μ ↦ ?_⟩
  have hμB : K μ * B = c μ • (K μ₀ * B) := by
    calc K μ * B = α (μ, ν₀) • Ψ := by simpa [B, Matrix.mul_assoc] using h μ ν₀
      _ = c μ • (K μ₀ * B) := by simp [c, div_mul_cancel₀ _ hα₀, h0, smul_smul]
  ext i j
  have hcol : Ψ *ᵥ Pi.single j (1 : ℂ) ∈ LinearMap.range B.mulVecLin := by
    rw [hrange]; exact ⟨Pi.single j 1, rfl⟩
  obtain ⟨x, hx⟩ := hcol
  have hx' : B *ᵥ x = Ψ *ᵥ Pi.single j (1 : ℂ) := hx
  have hvec : (K μ * Ψ) *ᵥ Pi.single j (1 : ℂ) =
      (c μ • (K μ₀ * Ψ)) *ᵥ Pi.single j (1 : ℂ) := by
    calc (K μ * Ψ) *ᵥ Pi.single j (1 : ℂ)
        = K μ *ᵥ (B *ᵥ x) := by rw [← Matrix.mulVec_mulVec, ← hx']
      _ = (K μ * B) *ᵥ x := Matrix.mulVec_mulVec _ _ _
      _ = c μ • ((K μ₀ * B) *ᵥ x) := by rw [hμB, Matrix.smul_mulVec]
      _ = c μ • (K μ₀ *ᵥ (Ψ *ᵥ Pi.single j 1)) := by rw [← Matrix.mulVec_mulVec, hx']
      _ = (c μ • (K μ₀ * Ψ)) *ᵥ Pi.single j (1 : ℂ) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec]
  simpa [Matrix.mulVec_single] using congrFun hvec i

private lemma bipartiteMatrix_smul {s e : Type*} (c : ℂ) (ψ : s × e → ℂ) :
    bipartiteMatrix (c • ψ) = c • bipartiteMatrix ψ := by
  ext i j; simp [bipartiteMatrix_apply]

private lemma id_eq_schrodingerKraus_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : CStarMatrix n n ℂ) :
    QuantumChannel.id n A = ∑ _ : Unit, CStarMatrix.ofMatrix (1 : Matrix n n ℂ) * A *
      (CStarMatrix.ofMatrix (1 : Matrix n n ℂ)).conjTranspose := by
  have h1 : CStarMatrix.ofMatrix (1 : Matrix n n ℂ) = 1 := by ext a b; rfl
  have h1c : (1 : CStarMatrix n n ℂ).conjTranspose = 1 := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [ofMatrix_symm_conjTranspose, ← h1, Equiv.symm_apply_apply, Matrix.conjTranspose_one]
  rw [h1, h1c]; simp [QuantumChannel.id_apply]

private lemma eq_pureState_of_kraus_collinear {ι s e : Type*} [Fintype ι] [Fintype s] [Fintype e]
    (σ : CStarMatrix (s × e) (s × e) ℂ) (htr : CStarMatrix.trace σ = 1)
    (w : s × e → ℂ) (c : ι → ℂ) (hσ : σ = ∑ μ : ι, CStarMatrix.pureState (c μ • w)) :
    ∃ φ : s × e → ℂ, IsUnitVec φ ∧ σ = CStarMatrix.pureState φ := by
  let r : ℝ := ∑ μ : ι, ‖c μ‖ ^ 2
  have hσ_smul : σ = ((r : ℝ) : ℂ) • CStarMatrix.pureState w := by
    rw [hσ]
    calc ∑ μ : ι, CStarMatrix.pureState (c μ • w)
        = ∑ μ : ι, ((‖c μ‖ ^ 2 : ℝ) : ℂ) • CStarMatrix.pureState w :=
          Finset.sum_congr rfl fun μ _ ↦ pureState_smul (c μ) w
      _ = ((r : ℝ) : ℂ) • CStarMatrix.pureState w := by
          rw [← Finset.sum_smul, Complex.ofReal_sum]
  let φ : s × e → ℂ := (Real.sqrt r : ℂ) • w
  have hnorm : ‖(Real.sqrt r : ℂ)‖ ^ 2 = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r),
      Real.sq_sqrt (Finset.sum_nonneg fun μ _ ↦ sq_nonneg _)]
  have hφ_eq : CStarMatrix.pureState φ = σ := by rw [hσ_smul, pureState_smul, hnorm]
  have htrφ := congrArg CStarMatrix.trace hφ_eq
  rw [CStarMatrix.trace_pureState, htr] at htrφ
  have hsum_norm : ((∑ p : s × e, ‖φ p‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have hterm (p : s × e) : ((‖φ p‖ ^ 2 : ℝ) : ℂ) = φ p * star (φ p) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [Complex.ofReal_sum, hterm]; exact htrφ
  exact ⟨φ, isUnitVec_iff.mpr (Complex.ofReal_inj.mp hsum_norm), hφ_eq.symm⟩

private lemma exists_kraus_bipartiteMatrix_eq_smul {s e : Type*} [Fintype s] [Fintype e]
    {ψ : s × e → ℂ} (hψ : IsUnitVec ψ) {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E) :
    ∃ (Km : s × s → Matrix s s ℂ) (Lm : e × e → Matrix e e ℂ) (α : (s × s) × (e × e) → ℂ),
      (∀ A, Φ_S A =
        ∑ μ, CStarMatrix.ofMatrix (Km μ) * A * (CStarMatrix.ofMatrix (Km μ)).conjTranspose) ∧
      (∀ B, Φ_E B =
        ∑ ν, CStarMatrix.ofMatrix (Lm ν) * B * (CStarMatrix.ofMatrix (Lm ν)).conjTranspose) ∧
      (∀ μ ν, Km μ * bipartiteMatrix ψ * (Lm ν)ᵀ = α (μ, ν) • bipartiteMatrix ψ) ∧
      (∃ p, α p ≠ 0) := by
  obtain ⟨K, hK⟩ := Φ_S.toCP.exists_schrodingerKraus
  obtain ⟨L, hL⟩ := Φ_E.toCP.exists_schrodingerKraus
  let Km : s × s → Matrix s s ℂ := fun μ ↦ CStarMatrix.ofMatrix.symm (K μ)
  let Lm : e × e → Matrix e e ℂ := fun ν ↦ CStarMatrix.ofMatrix.symm (L ν)
  have hS : ∀ A, Φ_S A =
      ∑ μ, CStarMatrix.ofMatrix (Km μ) * A * (CStarMatrix.ofMatrix (Km μ)).conjTranspose :=
    fun A ↦ by simpa [QuantumChannel.toCP_apply, Km] using hK A
  have hE : ∀ B, Φ_E B =
      ∑ ν, CStarMatrix.ofMatrix (Lm ν) * B * (CStarMatrix.ofMatrix (Lm ν)).conjTranspose :=
    fun B ↦ by simpa [QuantumChannel.toCP_apply, Lm] using hL B
  have hsum : ∑ p : (s × s) × (e × e), CStarMatrix.pureState ((Km p.1 ⊗ₖ Lm p.2) *ᵥ ψ) =
      CStarMatrix.pureState ψ := by
    rw [← kronecker_schrodingerKraus_pureState Φ_S Φ_E Km Lm hS hE ψ]
    exact isEnvariancePair_iff.mp henv
  obtain ⟨α, hα_eq, hα_sum⟩ := (pureState_eq_sum_pureState_iff hψ _).mp hsum
  have hα_ne : ∃ p, α p ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have : ∑ p : (s × s) × (e × e), ‖α p‖ ^ 2 = 0 := by simp [hzero]
    rw [this] at hα_sum
    exact zero_ne_one hα_sum
  have hkraus : ∀ μ ν, Km μ * bipartiteMatrix ψ * (Lm ν)ᵀ = α (μ, ν) • bipartiteMatrix ψ :=
    fun μ ν ↦ by
      simpa [bipartiteMatrix_kronecker_mulVec, bipartiteMatrix_smul] using
        congrArg bipartiteMatrix (hα_eq (μ, ν))
  exact ⟨Km, Lm, α, hS, hE, hkraus, hα_ne⟩

/-- **Lemma 1 (left half)**: for a pure bipartite state `|ψ⟩⟨ψ|` and any envariance pair
`(Φ_S, Φ_E)`, the intermediate state `σ = (Φ_S ⊗ I_E)(|ψ⟩⟨ψ|)` is pure. -/
theorem lemma1_intermediateLeft_pure {s e : Type*} [Fintype s] [Fintype e]
    {ψ : s × e → ℂ} (hψ : IsUnitVec ψ)
    {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E) :
    ∃ φ : s × e → ℂ, IsUnitVec φ ∧
      intermediateLeft (CStarMatrix.pureState ψ) Φ_S = CStarMatrix.pureState φ := by
  classical
  obtain ⟨Km, Lm, α, hS, _, hkraus, hα_ne⟩ := exists_kraus_bipartiteMatrix_eq_smul hψ henv
  obtain ⟨μ₀, c, hc⟩ := left_mul_eq_smul_of_kraus_eq_smul
    (bipartiteMatrix ψ) Km (fun ν ↦ (Lm ν)ᵀ) α hkraus hα_ne
  let w : s × e → ℂ := (Km μ₀ ⊗ₖ (1 : Matrix e e ℂ)) *ᵥ ψ
  have hσ_exp : intermediateLeft (CStarMatrix.pureState ψ) Φ_S =
      ∑ μ : s × s, CStarMatrix.pureState (c μ • w) := by
    rw [intermediateLeft_def,
      kronecker_schrodingerKraus_pureState Φ_S (QuantumChannel.id e) Km
        (fun _ : Unit ↦ (1 : Matrix e e ℂ)) hS id_eq_schrodingerKraus_one ψ,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    refine Finset.sum_congr rfl fun μ _ ↦ congrArg CStarMatrix.pureState ?_
    have hb : bipartiteMatrix ((Km μ ⊗ₖ (1 : Matrix e e ℂ)) *ᵥ ψ) =
        bipartiteMatrix (c μ • w) := by
      rw [bipartiteMatrix_kronecker_mulVec, Matrix.transpose_one, Matrix.mul_one, hc μ,
        bipartiteMatrix_smul, bipartiteMatrix_kronecker_mulVec, Matrix.transpose_one,
        Matrix.mul_one]
    ext ⟨i, j⟩
    simpa [bipartiteMatrix_apply] using congrArg (fun M : Matrix s e ℂ ↦ M i j) hb
  have htr : CStarMatrix.trace (intermediateLeft (CStarMatrix.pureState ψ) Φ_S) = 1 := by
    rw [intermediateLeft_def, QuantumChannel.trace_map, CStarMatrix.trace_pureState,
      hψ.sum_mul_star]
  exact eq_pureState_of_kraus_collinear _ htr w c hσ_exp

/-- **Lemma 1 (right half)**: for a pure bipartite state `|ψ⟩⟨ψ|` and any envariance pair
`(Φ_S, Φ_E)`, the intermediate state `ω = (I_S ⊗ Φ_E)(|ψ⟩⟨ψ|)` is pure. -/
theorem lemma1_intermediateRight_pure {s e : Type*} [Fintype s] [Fintype e]
    {ψ : s × e → ℂ} (hψ : IsUnitVec ψ)
    {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E) :
    ∃ φ : s × e → ℂ, IsUnitVec φ ∧
      intermediateRight (CStarMatrix.pureState ψ) Φ_E = CStarMatrix.pureState φ := by
  classical
  obtain ⟨Km, Lm, α, _, hE, hkraus, ⟨⟨μ₁, ν₁⟩, hα_ne⟩⟩ :=
    exists_kraus_bipartiteMatrix_eq_smul hψ henv
  have hkraus' : ∀ ν μ,
      Lm ν * (bipartiteMatrix ψ)ᵀ * (Km μ)ᵀ = α (μ, ν) • (bipartiteMatrix ψ)ᵀ := fun ν μ ↦ by
    simpa [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.mul_assoc] using
      congrArg Matrix.transpose (hkraus μ ν)
  obtain ⟨ν₀, d, hd⟩ := left_mul_eq_smul_of_kraus_eq_smul
    (bipartiteMatrix ψ)ᵀ Lm (fun μ ↦ (Km μ)ᵀ) (fun p ↦ α (p.2, p.1)) hkraus' ⟨(ν₁, μ₁), hα_ne⟩
  let w : s × e → ℂ := ((1 : Matrix s s ℂ) ⊗ₖ Lm ν₀) *ᵥ ψ
  have hω_exp : intermediateRight (CStarMatrix.pureState ψ) Φ_E =
      ∑ ν : e × e, CStarMatrix.pureState (d ν • w) := by
    rw [intermediateRight_def,
      kronecker_schrodingerKraus_pureState (QuantumChannel.id s) Φ_E
        (fun _ : Unit ↦ (1 : Matrix s s ℂ)) Lm id_eq_schrodingerKraus_one hE ψ,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    refine Finset.sum_congr rfl fun ν _ ↦ congrArg CStarMatrix.pureState ?_
    have htr_eq : bipartiteMatrix ψ * (Lm ν)ᵀ = d ν • (bipartiteMatrix ψ * (Lm ν₀)ᵀ) := by
      simpa [Matrix.transpose_mul, Matrix.transpose_smul] using congrArg Matrix.transpose (hd ν)
    have hb : bipartiteMatrix (((1 : Matrix s s ℂ) ⊗ₖ Lm ν) *ᵥ ψ) =
        bipartiteMatrix (d ν • w) := by
      rw [bipartiteMatrix_kronecker_mulVec, Matrix.one_mul, htr_eq, bipartiteMatrix_smul,
        bipartiteMatrix_kronecker_mulVec, Matrix.one_mul]
    ext ⟨i, j⟩
    simpa [bipartiteMatrix_apply] using congrArg (fun M : Matrix s e ℂ ↦ M i j) hb
  have htr : CStarMatrix.trace (intermediateRight (CStarMatrix.pureState ψ) Φ_E) = 1 := by
    rw [intermediateRight_def, QuantumChannel.trace_map, CStarMatrix.trace_pureState,
      hψ.sum_mul_star]
  exact eq_pureState_of_kraus_collinear _ htr w d hω_exp

private lemma pureState_mul_self_of_isUnitVec {n : Type*} [Fintype n] {φ : n → ℂ}
    (hφ : IsUnitVec φ) :
    CStarMatrix.pureState φ * CStarMatrix.pureState φ = CStarMatrix.pureState φ := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul, ofMatrix_symm_pureState]
  exact Matrix.pureVecDensity_mul_self_of_norm_eq_one (isUnitVec_iff.mp hφ)

/-- **Lemma 1 (`lemma1`, Eq. `(357)` & `(807)`–`(810)`)**: for a pure bipartite state `|ψ⟩⟨ψ|`
and any envariance pair `(Φ_S, Φ_E)`, both intermediate states `σ = (Φ_S ⊗ I_E)(|ψ⟩⟨ψ|)` and
`ω = (I_S ⊗ Φ_E)(|ψ⟩⟨ψ|)` are pure, satisfy `σ * σ = σ` and `ω * ω = ω`, have purity `1`, and
have von Neumann entropy `0`. -/
theorem lemma1 {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e]
    {ψ : s × e → ℂ} (hψ : IsUnitVec ψ)
    {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (henv : IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E) :
    let σ := intermediateLeft (CStarMatrix.pureState ψ) Φ_S
    let ω := intermediateRight (CStarMatrix.pureState ψ) Φ_E
    (∃ φ_σ : s × e → ℂ, IsUnitVec φ_σ ∧ σ = CStarMatrix.pureState φ_σ) ∧
    (∃ φ_ω : s × e → ℂ, IsUnitVec φ_ω ∧ ω = CStarMatrix.pureState φ_ω) ∧
    σ * σ = σ ∧ ω * ω = ω ∧
    (CStarMatrix.ofMatrix.symm σ).purity = 1 ∧
    (CStarMatrix.ofMatrix.symm ω).purity = 1 ∧
    (CStarMatrix.ofMatrix.symm σ).vonNeumannEntropy = 0 ∧
    (CStarMatrix.ofMatrix.symm ω).vonNeumannEntropy = 0 := by
  obtain ⟨φ_σ, hφ_σ, hσ_eq⟩ := lemma1_intermediateLeft_pure hψ henv
  obtain ⟨φ_ω, hφ_ω, hω_eq⟩ := lemma1_intermediateRight_pure hψ henv
  refine ⟨⟨φ_σ, hφ_σ, hσ_eq⟩, ⟨φ_ω, hφ_ω, hω_eq⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hσ_eq]; exact pureState_mul_self_of_isUnitVec hφ_σ
  · rw [hω_eq]; exact pureState_mul_self_of_isUnitVec hφ_ω
  · rw [hσ_eq, ofMatrix_symm_pureState]
    exact Matrix.purity_pureVecDensity_of_norm_eq_one (isUnitVec_iff.mp hφ_σ)
  · rw [hω_eq, ofMatrix_symm_pureState]
    exact Matrix.purity_pureVecDensity_of_norm_eq_one (isUnitVec_iff.mp hφ_ω)
  · rw [hσ_eq, ofMatrix_symm_pureState]
    exact Matrix.vonNeumannEntropy_pureVecDensity (isUnitVec_iff.mp hφ_σ)
  · rw [hω_eq, ofMatrix_symm_pureState]
    exact Matrix.vonNeumannEntropy_pureVecDensity (isUnitVec_iff.mp hφ_ω)

end PureStateAndLemma1

/-! ### Section 3: Appendix A Correlations and Pure-State Correlation Invariance -/

section AppendixACorrelations

/-- The POVM measurement probability `p_a = Tr[(A† A ⊗ I_E) ρ]` equals `Tr[A† A ρ_S]` (Eq.
`(769)`). -/
theorem povmOutcomeProb_eq_trace_reduced {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    (ρ : Matrix (s × e) (s × e) ℂ) (A : Matrix s s ℂ) :
    povmOutcomeProb ρ A = Complex.re ((Aᴴ * A) * ρ.partialTraceRight).trace := by
  rw [povmOutcomeProb_def, ← Matrix.trace_partialTraceRight (((Aᴴ * A) ⊗ₖ (1 : Matrix e e ℂ)) * ρ),
    Matrix.partialTraceRight_kronecker_one_mul]

/-- Every POVM outcome probability on a density matrix is nonnegative. -/
theorem povmOutcomeProb_nonneg {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    {ρ : Matrix (s × e) (s × e) ℂ} (hρ : ρ.IsDensityMatrix) (A : Matrix s s ℂ) :
    0 ≤ povmOutcomeProb ρ A := by
  rw [povmOutcomeProb_eq_trace_reduced]
  have hAA : (0 : CStarMatrix s s ℂ) ≤ CStarMatrix.ofMatrix (Aᴴ * A) := by
    rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
    exact Matrix.posSemidef_conjTranspose_mul_self A
  have hred : (0 : CStarMatrix s s ℂ) ≤ CStarMatrix.ofMatrix ρ.partialTraceRight := by
    rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
    exact hρ.posSemidef.partialTraceRight
  have htr := CStarMatrix.trace_mul_nonneg hAA hred
  have hmul : CStarMatrix.ofMatrix (Aᴴ * A) * CStarMatrix.ofMatrix ρ.partialTraceRight =
      CStarMatrix.ofMatrix ((Aᴴ * A) * ρ.partialTraceRight) := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  rw [hmul, CStarMatrix.trace_ofMatrix] at htr
  exact (Complex.nonneg_iff.mp htr).1

/-- For a complete POVM `∑ a, A_a† A_a = 1` on a density matrix `ρ`, outcome probabilities sum to
`1`. -/
theorem sum_povmOutcomeProb_eq_one {s e ι : Type*} [Fintype s] [Fintype e] [DecidableEq s]
    [DecidableEq e] [Fintype ι] {ρ : Matrix (s × e) (s × e) ℂ} (hρ : ρ.IsDensityMatrix)
    {A : ι → Matrix s s ℂ} (hA : ∑ a : ι, (A a)ᴴ * A a = 1) :
    ∑ a : ι, povmOutcomeProb ρ (A a) = 1 := by
  simp_rw [povmOutcomeProb_eq_trace_reduced, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Finset.sum_mul, hA, Matrix.one_mul, Matrix.trace_partialTraceRight, hρ.trace, Complex.one_re]

private lemma kronecker_conjTranspose {m n p q : Type*} (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

/-- For a nonzero-probability outcome `0 < povmOutcomeProb ρ A`, the post-measurement conditional
state `postMeasurementState ρ A` is a density matrix. -/
theorem isDensityMatrix_postMeasurementState {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq e] {ρ : Matrix (s × e) (s × e) ℂ} (hρ : ρ.IsDensityMatrix)
    {A : Matrix s s ℂ} (hp : 0 < povmOutcomeProb ρ A) :
    (postMeasurementState ρ A).IsDensityMatrix := by
  let B : Matrix (s × e) (s × e) ℂ := A ⊗ₖ (1 : Matrix e e ℂ)
  let M : Matrix (s × e) (s × e) ℂ := B * ρ * Bᴴ
  have hBconj : Bᴴ = Aᴴ ⊗ₖ (1 : Matrix e e ℂ) := by
    rw [kronecker_conjTranspose, Matrix.conjTranspose_one]
  have hM_psd : M.PosSemidef := hρ.posSemidef.mul_mul_conjTranspose_same B
  have hpost_eq : postMeasurementState ρ A =
      ((povmOutcomeProb ρ A)⁻¹ : ℝ) • M.partialTraceLeft := by
    rw [postMeasurementState_def, ← hBconj]
    change (povmOutcomeProb ρ A : ℂ)⁻¹ • M.partialTraceLeft = _
    ext p q; simp [Complex.real_smul]
  have hM_tr : M.trace = ((Aᴴ * A) ⊗ₖ (1 : Matrix e e ℂ) * ρ).trace := by
    have hBB : Bᴴ * B = (Aᴴ * A) ⊗ₖ (1 : Matrix e e ℂ) := by
      simp only [B, hBconj]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    calc M.trace = (B * ρ * Bᴴ).trace := rfl
      _ = (Bᴴ * (B * ρ)).trace := Matrix.trace_mul_comm (B * ρ) Bᴴ
      _ = ((Aᴴ * A) ⊗ₖ (1 : Matrix e e ℂ) * ρ).trace := by rw [← Matrix.mul_assoc, hBB]
  have hM_tr_real : (Complex.re M.trace : ℂ) = M.trace := by
    apply Complex.conj_eq_iff_re.mp
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, hM_psd.isHermitian.eq]
  have hpost_tr : (postMeasurementState ρ A).trace = 1 := by
    rw [postMeasurementState_def, ← hBconj]
    change ((povmOutcomeProb ρ A : ℂ)⁻¹ • M.partialTraceLeft).trace = 1
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_partialTraceLeft, ← hM_tr_real, hM_tr,
      ← povmOutcomeProb_def]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')
  exact Matrix.isDensityMatrix_iff.mpr
    ⟨hpost_eq ▸ hM_psd.partialTraceLeft.smul (inv_nonneg.mpr hp.le), hpost_tr⟩

/-- Conditional post-measurement entropy `∑ a, p_a S(ρ_{E | A_a})` is nonnegative for any density
matrix `ρ`. -/
theorem povmConditionalEntropy_nonneg {s e ι : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    [Fintype ι] {ρ : Matrix (s × e) (s × e) ℂ} (hρ : ρ.IsDensityMatrix)
    (A : ι → Matrix s s ℂ) :
    0 ≤ povmConditionalEntropy ρ A := by
  rw [povmConditionalEntropy_def]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  by_cases hp : povmOutcomeProb ρ (A a) = 0
  · simp [hp]
  · have hpos : 0 < povmOutcomeProb ρ (A a) :=
      lt_of_le_of_ne (povmOutcomeProb_nonneg hρ (A a)) (Ne.symm hp)
    exact mul_nonneg hpos.le (isDensityMatrix_postMeasurementState hρ hpos).vonNeumannEntropy_nonneg

private lemma single_conjTranspose_mul_single {s : Type*} [Fintype s] [DecidableEq s] (i : s) :
    (Matrix.single i i (1 : ℂ))ᴴ * Matrix.single i i (1 : ℂ) = Matrix.single i i (1 : ℂ) := by
  ext a b
  by_cases ha : i = a <;> by_cases hb : i = b <;>
    simp [Matrix.mul_apply, Matrix.single_apply, ha, hb, ite_and]

private lemma partialTraceLeft_single_kronecker_one_pureVecDensity {s e : Type*}
    [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e] (i : s) (ψ : s × e → ℂ) :
    Matrix.partialTraceLeft
        ((Matrix.single i i (1 : ℂ) ⊗ₖ (1 : Matrix e e ℂ)) * Matrix.pureVecDensity ψ *
          ((Matrix.single i i (1 : ℂ))ᴴ ⊗ₖ (1 : Matrix e e ℂ))) =
      Matrix.pureVecDensity (fun b ↦ ψ (i, b)) := by
  have hMconj : (Matrix.single i i (1 : ℂ) ⊗ₖ (1 : Matrix e e ℂ))ᴴ =
      (Matrix.single i i (1 : ℂ))ᴴ ⊗ₖ (1 : Matrix e e ℂ) := by
    rw [kronecker_conjTranspose, Matrix.conjTranspose_one]
  rw [← hMconj, mul_pureVecDensity_mul_conjTranspose]
  have hMv (k : s) (b : e) :
      ((Matrix.single i i (1 : ℂ) ⊗ₖ (1 : Matrix e e ℂ)) *ᵥ ψ) (k, b) =
        if k = i then ψ (i, b) else 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.single_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hk : k = i
    · subst hk; simp
    · have hik : i ≠ k := fun h ↦ hk h.symm
      simp [hk, hik]
  ext b d
  simp only [Matrix.partialTraceLeft_apply, Matrix.pureVecDensity_apply]
  simp_rw [hMv]; simp

private lemma povmOutcomeProb_single_pureVecDensity {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] (i : s) (ψ : s × e → ℂ) :
    povmOutcomeProb (Matrix.pureVecDensity ψ) (Matrix.single i i (1 : ℂ)) =
      ∑ b : e, ‖ψ (i, b)‖ ^ 2 := by
  rw [povmOutcomeProb_eq_trace_reduced, single_conjTranspose_mul_single, Matrix.trace_mul_comm]
  have htr : ((Matrix.pureVecDensity ψ).partialTraceRight * Matrix.single i i (1 : ℂ)).trace =
      (Matrix.pureVecDensity ψ).partialTraceRight i i := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]
  rw [htr, Matrix.partialTraceRight_apply]
  simp only [Matrix.pureVecDensity_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- For any normalized bipartite pure state `|ψ⟩⟨ψ|`, classical correlations equal the marginal
entropy `S(ρ_E)`. -/
theorem classicalCorrelation_pureVecDensity {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {ψ : s × e → ℂ} (hψ : IsUnitVec ψ) :
    classicalCorrelation (Matrix.pureVecDensity ψ) =
      (Matrix.pureVecDensity ψ).partialTraceLeft.vonNeumannEntropy := by
  rw [classicalCorrelation_def]
  let S : Set ℝ := { x : ℝ | ∃ (m : ℕ) (A : Fin m → Matrix s s ℂ),
    (∑ a, (A a)ᴴ * A a = 1) ∧ x = povmConditionalEntropy (Matrix.pureVecDensity ψ) A }
  have h0_mem : (0 : ℝ) ∈ S := by
    let es := Fintype.equivFin s
    let A : Fin (Fintype.card s) → Matrix s s ℂ :=
      fun a ↦ Matrix.single (es.symm a) (es.symm a) (1 : ℂ)
    refine ⟨Fintype.card s, A, ?_, ?_⟩
    · simp_rw [show ∀ a, (A a)ᴴ * A a = Matrix.single (es.symm a) (es.symm a) (1 : ℂ)
        from fun a ↦ single_conjTranspose_mul_single (es.symm a)]
      rw [Fintype.sum_equiv es.symm _ (fun i ↦ Matrix.single i i (1 : ℂ)) (fun _ ↦ rfl)]
      ext p q
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · have h0 (x : s) : ¬ (x = p ∧ x = q) := fun h ↦ hpq (h.1.symm.trans h.2)
        simp [hpq, h0]
    · symm
      rw [povmConditionalEntropy_def]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      let i := es.symm a
      let v : e → ℂ := fun b ↦ ψ (i, b)
      have hp_eq : povmOutcomeProb (Matrix.pureVecDensity ψ) (A a) = ∑ b : e, ‖v b‖ ^ 2 :=
        povmOutcomeProb_single_pureVecDensity i ψ
      by_cases hp0 : povmOutcomeProb (Matrix.pureVecDensity ψ) (A a) = 0
      · simp [hp0]
      · have hp_pos : 0 < povmOutcomeProb (Matrix.pureVecDensity ψ) (A a) :=
          lt_of_le_of_ne (hp_eq ▸ Finset.sum_nonneg fun b _ ↦ sq_nonneg _) (Ne.symm hp0)
        let r_inv : ℝ := (Real.sqrt (povmOutcomeProb (Matrix.pureVecDensity ψ) (A a)))⁻¹
        let u : e → ℂ := (r_inv : ℂ) • v
        have hu_norm : ∑ b : e, ‖u b‖ ^ 2 = 1 := by
          have hscale : ∑ b : e, ‖u b‖ ^ 2 = r_inv ^ 2 * ∑ b : e, ‖v b‖ ^ 2 := by
            simp only [u, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
          rw [hscale, ← hp_eq]
          simp [r_inv, inv_pow, Real.sq_sqrt hp_pos.le, inv_mul_cancel₀ hp0]
        have hpost_eq : postMeasurementState (Matrix.pureVecDensity ψ) (A a) =
            Matrix.pureVecDensity u := by
          rw [postMeasurementState_def]
          change (povmOutcomeProb (Matrix.pureVecDensity ψ) (A a) : ℂ)⁻¹ •
              Matrix.partialTraceLeft ((Matrix.single i i (1 : ℂ) ⊗ₖ (1 : Matrix e e ℂ)) *
                Matrix.pureVecDensity ψ *
                ((Matrix.single i i (1 : ℂ))ᴴ ⊗ₖ (1 : Matrix e e ℂ))) =
            Matrix.pureVecDensity u
          rw [partialTraceLeft_single_kronecker_one_pureVecDensity]
          ext b d
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.pureVecDensity_apply, u,
            Pi.smul_apply, map_mul, Complex.star_def, Complex.conj_ofReal]
          have hsq : ((r_inv : ℂ) * (r_inv : ℂ)) =
              (povmOutcomeProb (Matrix.pureVecDensity ψ) (A a) : ℂ)⁻¹ := by
            have hr2 : r_inv * r_inv = (povmOutcomeProb (Matrix.pureVecDensity ψ) (A a))⁻¹ := by
              simp only [r_inv, ← mul_inv_rev, Real.mul_self_sqrt hp_pos.le]
            rw [← Complex.ofReal_mul, hr2, Complex.ofReal_inv]
          calc (povmOutcomeProb (Matrix.pureVecDensity ψ) (A a) : ℂ)⁻¹ *
                  (v b * (starRingEnd ℂ) (v d))
              = ((r_inv : ℂ) * (r_inv : ℂ)) * (v b * (starRingEnd ℂ) (v d)) := by rw [hsq]
            _ = (r_inv : ℂ) * v b * ((r_inv : ℂ) * (starRingEnd ℂ) (v d)) := by ring
        rw [hpost_eq, Matrix.vonNeumannEntropy_pureVecDensity hu_norm, mul_zero]
  have h_nonneg : ∀ x ∈ S, 0 ≤ x := by
    rintro x ⟨m, A, _, rfl⟩
    exact povmConditionalEntropy_nonneg hψ.isDensityMatrix_pureVecDensity A
  have hsInf : sInf S = 0 :=
    le_antisymm (csInf_le ⟨0, h_nonneg⟩ h0_mem) (le_csInf ⟨0, h0_mem⟩ h_nonneg)
  change (Matrix.pureVecDensity ψ).partialTraceLeft.vonNeumannEntropy - sInf S =
    (Matrix.pureVecDensity ψ).partialTraceLeft.vonNeumannEntropy
  rw [hsInf, sub_zero]

/-- For any normalized bipartite pure state `|ψ⟩⟨ψ|`, quantum discord equals the entanglement
entropy `S(ρ_S)`. -/
theorem quantumDiscord_pureVecDensity {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {ψ : s × e → ℂ} (hψ : IsUnitVec ψ) :
    quantumDiscord (Matrix.pureVecDensity ψ) =
      (Matrix.pureVecDensity ψ).partialTraceRight.vonNeumannEntropy := by
  rw [quantumDiscord_def, Matrix.quantumMutualInfo_pureVecDensity (isUnitVec_iff.mp hψ),
    classicalCorrelation_pureVecDensity hψ,
    ← Matrix.vonNeumannEntropy_partialTraceRight_pureVecDensity ψ]
  ring

/-- Right-to-left classical correlations `J_{E → S}` for any normalized bipartite pure state
`|ψ⟩⟨ψ|` equal the marginal entropy `S(ρ_S)`. -/
theorem classicalCorrelationRight_pureVecDensity {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {ψ : s × e → ℂ} (hψ : IsUnitVec ψ) :
    classicalCorrelationRight (Matrix.pureVecDensity ψ) =
      (Matrix.pureVecDensity ψ).partialTraceRight.vonNeumannEntropy := by
  let ψ' : e × s → ℂ := fun p ↦ ψ (p.2, p.1)
  have hψ' : IsUnitVec ψ' := isUnitVec_iff.mpr
    ((Equiv.sum_comp (Equiv.prodComm e s) (fun p ↦ ‖ψ p‖ ^ 2)).trans (isUnitVec_iff.mp hψ))
  have hswap : swapMatrix (Matrix.pureVecDensity ψ) = Matrix.pureVecDensity ψ' := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩; simp [ψ', Matrix.pureVecDensity_apply]
  rw [classicalCorrelationRight_eq_classicalCorrelation_swapMatrix, hswap,
    classicalCorrelation_pureVecDensity hψ', ← hswap, partialTraceLeft_swapMatrix]

/-- Right-to-left quantum discord `D_{E → S}` for any normalized bipartite pure state `|ψ⟩⟨ψ|`
equals the entanglement entropy `S(ρ_E)`. -/
theorem quantumDiscordRight_pureVecDensity {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {ψ : s × e → ℂ} (hψ : IsUnitVec ψ) :
    quantumDiscordRight (Matrix.pureVecDensity ψ) =
      (Matrix.pureVecDensity ψ).partialTraceLeft.vonNeumannEntropy := by
  rw [quantumDiscordRight_def, Matrix.quantumMutualInfo_pureVecDensity (isUnitVec_iff.mp hψ),
    classicalCorrelationRight_pureVecDensity hψ,
    Matrix.vonNeumannEntropy_partialTraceRight_pureVecDensity ψ]
  ring

end AppendixACorrelations

/-! ### Section 4: Non-Vacuity Bell-State Witness -/

section NonVacuity

/-- **Non-vacuity Bell-state witness**: the maximally entangled Bell state with local bit-flip
channels `(Φ, Φ)` forms a nontrivial pure-state envariance pair satisfying Lemma 1 and possessing
positive quantum discord `log 2`. -/
theorem exists_pure_isEnvariancePair_bellState :
    ∃ (ψ : Fin 2 × Fin 2 → ℂ) (Φ_S Φ_E : QuantumChannel (Fin 2) (Fin 2)),
      IsUnitVec ψ ∧
      Φ_S ≠ QuantumChannel.id (Fin 2) ∧
      Φ_E ≠ QuantumChannel.id (Fin 2) ∧
      IsEnvariancePair (CStarMatrix.pureState ψ) Φ_S Φ_E ∧
      (CStarMatrix.ofMatrix.symm (intermediateLeft (CStarMatrix.pureState ψ) Φ_S)).purity = 1 ∧
      (CStarMatrix.ofMatrix.symm (intermediateRight (CStarMatrix.pureState ψ) Φ_E)).purity = 1 ∧
      (CStarMatrix.ofMatrix.symm
        (intermediateLeft (CStarMatrix.pureState ψ) Φ_S)).vonNeumannEntropy = 0 ∧
      (CStarMatrix.ofMatrix.symm
        (intermediateRight (CStarMatrix.pureState ψ) Φ_E)).vonNeumannEntropy = 0 ∧
      quantumDiscord (Matrix.pureVecDensity ψ) = Real.log 2 := by
  let swapMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then (1 : ℂ) else 0
  have hswap_mul : swapMat * star swapMat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply, Matrix.star_apply]
  let swapU : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨swapMat, Matrix.mem_unitaryGroup_iff.mpr hswap_mul⟩
  let Φ : QuantumChannel (Fin 2) (Fin 2) := unitaryQuantumChannel swapU
  have hΦ_ne : Φ ≠ QuantumChannel.id (Fin 2) := by
    intro h
    have hval := congrArg (fun Λ : QuantumChannel (Fin 2) (Fin 2) ↦
      Λ (CStarMatrix.stdBasis 0 0) 0 0) h
    have hL : Φ (CStarMatrix.stdBasis 0 0) 0 0 = 0 := by
      simp [Φ, unitaryQuantumChannel_apply, swapU, swapMat, CStarMatrix.ofMatrix_apply,
        Matrix.mul_apply, CStarMatrix.stdBasis_def, Matrix.single_apply]
    have hR : QuantumChannel.id (Fin 2) (CStarMatrix.stdBasis 0 0) 0 0 = 1 := by
      simp [QuantumChannel.id_apply, CStarMatrix.stdBasis_def]
    rw [hL, hR] at hval
    exact zero_ne_one hval
  have hΦ_kraus : ∀ A : CStarMatrix (Fin 2) (Fin 2) ℂ, Φ A =
      ∑ _ : Unit, CStarMatrix.ofMatrix swapMat * A * (CStarMatrix.ofMatrix swapMat).conjTranspose :=
    fun A ↦ by
      rw [Fintype.sum_unique]
      simp only [Φ, unitaryQuantumChannel_apply, swapU]
      apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul, ofMatrix_symm_conjTranspose,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hbell_unit : IsUnitVec Matrix.bellState := isUnitVec_iff.mpr Matrix.sum_norm_sq_bellState
  have hvec : (swapMat ⊗ₖ swapMat) *ᵥ Matrix.bellState = Matrix.bellState := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [swapMat, Matrix.bellState_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have henv : IsEnvariancePair (CStarMatrix.pureState Matrix.bellState) Φ Φ := by
    rw [isEnvariancePair_iff,
      kronecker_schrodingerKraus_pureState Φ Φ (fun _ : Unit ↦ swapMat) (fun _ : Unit ↦ swapMat)
        hΦ_kraus hΦ_kraus Matrix.bellState,
      Fintype.sum_prod_type]
    simp [hvec]
  obtain ⟨_, _, _, _, hσ_pur, hω_pur, hσ_ent, hω_ent⟩ := lemma1 hbell_unit henv
  refine ⟨Matrix.bellState, Φ, Φ, hbell_unit, hΦ_ne, hΦ_ne,
    henv, hσ_pur, hω_pur, hσ_ent, hω_ent, ?_⟩
  rw [quantumDiscord_pureVecDensity hbell_unit,
    Matrix.vonNeumannEntropy_partialTraceRight_bellState]

end NonVacuity

end Papers.arxiv_2503_10400
