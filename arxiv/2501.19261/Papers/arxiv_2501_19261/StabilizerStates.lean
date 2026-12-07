module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v4), https://arxiv.org/abs/2501.19261v4, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import Papers.arxiv_2501_19261.PauliAlgebra
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Pure States, Entanglement Entropy, Anti-Flatness, Stabilizer Entropies, and Lipschitz Bounds

This module formalizes pure state density matrices on top of `Matrix.pureStateDensity`,
`Matrix.purity`, and `Matrix.linearEntropy` from `PaperLib.InformationTheory.QuantumEntropy`,
together with bipartite linear entanglement entropy, concurrence, entanglement 2-Rényi entropy,
reduced-density anti-flatness, Pauli tomography distributions, the 4-copy Pauli operator $Q$,
stabilizer purity, linear and 2-Rényi stabilizer entropies, Clifford invariance, vanishing on
stabilizer states, tensor-product additivity, and Hilbert–Schmidt and trace-norm Lipschitz bounds.

## Main declarations

- `Papers.arxiv_2501_19261.IsPureStateMatrix`,
  `Papers.arxiv_2501_19261.isPureStateMatrix_pureStateDensity`,
  `Papers.arxiv_2501_19261.IsPureStateMatrix.isDensityMatrix`,
  `Papers.arxiv_2501_19261.unitaryConj`,
  `Papers.arxiv_2501_19261.linearEntanglementEntropy`,
  `Papers.arxiv_2501_19261.concurrence`, `Papers.arxiv_2501_19261.entanglementRenyi2`,
  `Papers.arxiv_2501_19261.antiFlatness`:
  pure states, bipartite entanglement measures, anti-flatness, and local unitary invariance.
- `Papers.arxiv_2501_19261.abs_purity_sub_purity_le`,
  `Papers.arxiv_2501_19261.abs_linearEntanglementEntropy_sub_le`:
  Hilbert–Schmidt Lipschitz continuity of subsystem purity and $E_{\mathrm{lin}}$ with constant $2$.
- `Papers.arxiv_2501_19261.pauliTomography`, `Papers.arxiv_2501_19261.pauliQ`,
  `Papers.arxiv_2501_19261.stabilizerPurity`,
  `Papers.arxiv_2501_19261.linearStabilizerEntropy`,
  `Papers.arxiv_2501_19261.stabilizerRenyi2`,
  `Papers.arxiv_2501_19261.linearStabilizerEntropy_cliffordConj`,
  `Papers.arxiv_2501_19261.linearStabilizerEntropy_eq_zero_of_mem_stabilizerStates`,
  `Papers.arxiv_2501_19261.stabilizerRenyi2_bipartiteTensor`:
  Pauli tomography, 4-copy operator $Q$, stabilizer entropies, Clifford invariance, vanishing on
  stabilizer states, and tensor-product additivity.
- `Papers.arxiv_2501_19261.abs_two_pow_mul_trace_pauliQ_sub_le_four`,
  `Papers.arxiv_2501_19261.abs_two_pow_mul_trace_pauliQ_sub_le`,
  `Papers.arxiv_2501_19261.abs_linearStabilizerEntropy_sub_le`:
  Frobenius and Schatten-1 (trace-norm) Lipschitz bounds for $2^n \mathrm{Tr}(Q \psi^{\otimes 4})$
  and $M_{\mathrm{lin}}(\psi)$.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v4`):
  - Section 2.1, Eq. (2) and line 243: `linearEntanglementEntropy`,
    `concurrence`, `entanglementRenyi2`, local unitary invariance.
  - Section 2.2, Eqs. (6)–(7) (lines 276–285): `pauliTomography`, `pauliQ`, `stabilizerPurity`,
    `linearStabilizerEntropy`, `stabilizerRenyi2`, Clifford invariance, vanishing on stabilizer
    states, tensor-product additivity.
  - Section 2.3 (lines 303–305): `abs_purity_sub_purity_le`,
    `abs_linearEntanglementEntropy_sub_le`.
  - Section 4.1, Eqs. (37)–(38) (lines 671–677): `abs_two_pow_mul_trace_pauliQ_sub_le_four`,
    `abs_two_pow_mul_trace_pauliQ_sub_le`, `abs_linearStabilizerEntropy_sub_le`.
  - Section 6, Eq. (44) (lines 714–716): `antiFlatness`, `antiFlatness_kronecker_unitaryConj`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Pure States, Bipartite Linear Entanglement, and Anti-Flatness -/

/-- A matrix $\rho \in \mathrm{Mat}_{\iota \times \iota}(\mathbb{C})$ is a pure state density
matrix if it is Hermitian, idempotent ($\rho^2 = \rho$), and has unit trace
($\mathrm{Tr}(\rho) = 1$). -/
@[expose, nolint defsWithUnderscore]
def IsPureStateMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.IsHermitian ∧ ρ * ρ = ρ ∧ ρ.trace = 1

/-- Unfolding characterization of `IsPureStateMatrix`. -/
@[simp, grind =]
lemma isPureStateMatrix_iff {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    IsPureStateMatrix ρ ↔ ρ.IsHermitian ∧ ρ * ρ = ρ ∧ ρ.trace = 1 := by
  exact Iff.rfl

/-- Every pure state density matrix is a `Matrix.IsDensityMatrix`. -/
theorem IsPureStateMatrix.isDensityMatrix {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsPureStateMatrix ρ) :
    ρ.IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, hρ.2.2⟩
  have hsq : ρ = ρᴴ * ρ := by rw [hρ.1.eq, hρ.2.1]
  rw [hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self ρ

/-- For any unit vector $\psi$ ($\|\psi\| = 1$), `Matrix.pureStateDensity ψ` is a pure state
density matrix. -/
theorem isPureStateMatrix_pureStateDensity {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    IsPureStateMatrix (Matrix.pureStateDensity ψ) :=
  ⟨Matrix.pureStateDensity_isHermitian ψ,
    Matrix.pureStateDensity_mul_self_of_norm_eq_one hψ,
    by simp [Matrix.trace_pureStateDensity, hψ]⟩

/-- Every computational basis state $|x\rangle\langle x|$ satisfies `IsPureStateMatrix`. -/
theorem isPureStateMatrix_compBasisState {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) :
    IsPureStateMatrix (compBasisState x) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp [compBasisState_apply, and_comm]
  · ext i j
    simp [Matrix.mul_apply, compBasisState_apply, mul_ite, ite_and]
    split_ifs <;> rfl
  · simp [Matrix.trace, compBasisState_apply]

/-- Unitary conjugation $\rho \mapsto U \rho U^{\dagger}$ of a matrix $\rho$ by
$U \in \mathrm{U}(\iota)$. -/
@[expose, nolint defsWithUnderscore] def unitaryConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ

/-- Definitional unfolding of `unitaryConj`. -/
lemma unitaryConj_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    unitaryConj U ρ = (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ := by rfl

/-- Unitary conjugation preserves `IsPureStateMatrix`. -/
theorem IsPureStateMatrix.unitaryConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsPureStateMatrix ρ) (U : Matrix.unitaryGroup ι ℂ) :
    IsPureStateMatrix (unitaryConj U ρ) := by
  rcases hρ with ⟨hH, hIdem, hTr⟩
  have hU1 : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    change ((U.1 * ρ * U.1ᴴ)ᴴ) i j = (U.1 * ρ * U.1ᴴ) i j
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, mul_assoc]
  · calc
      (U.1 * ρ * U.1ᴴ) * (U.1 * ρ * U.1ᴴ)
          = U.1 * (ρ * (U.1ᴴ * U.1) * ρ) * U.1ᴴ := by simp only [mul_assoc]
      _ = U.1 * ρ * U.1ᴴ := by rw [hU1, mul_one, hIdem]
  · rw [unitaryConj_def, Matrix.trace_mul_cycle, hU1, one_mul, hTr]

/-- Every pure state density matrix has unit purity: $\mathrm{Pur}(\rho) = 1$. -/
theorem IsPureStateMatrix.purity_eq_one {m : Type*} [Fintype m]
    {ρ : Matrix m m ℂ} (hρ : IsPureStateMatrix ρ) :
    ρ.purity = 1 := by
  simp [hρ.2.1, hρ.2.2]

/-- Purity is invariant under unitary conjugation:
$\mathrm{Pur}(U \sigma U^{\dagger}) = \mathrm{Pur}(\sigma)$. -/
theorem purity_unitaryConj {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (σ : Matrix m m ℂ) :
    ((U : Matrix m m ℂ) * σ * (U : Matrix m m ℂ)ᴴ).purity = σ.purity := by
  have hU1 : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hsq : (U.1 * σ * U.1ᴴ) * (U.1 * σ * U.1ᴴ) = U.1 * (σ * σ) * U.1ᴴ := by
    calc
      (U.1 * σ * U.1ᴴ) * (U.1 * σ * U.1ᴴ)
          = U.1 * (σ * (U.1ᴴ * U.1) * σ) * U.1ᴴ := by simp only [mul_assoc]
      _ = U.1 * (σ * σ) * U.1ᴴ := by rw [hU1, mul_one]
  rw [Matrix.purity_def, hsq, Matrix.trace_mul_cycle, hU1, one_mul, Matrix.purity_def]

/-- The bipartite linear entanglement entropy
$E_{\mathrm{lin}}(\rho) = 1 - \mathrm{Pur}(\mathrm{Tr}_B(\rho)) =
1 - \mathrm{Re}\,\mathrm{Tr}((\mathrm{Tr}_B \rho)^2)$
of a bipartite state $\rho \in \mathrm{Mat}_{(m \times n) \times (m \times n)}(\mathbb{C})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearEntanglementEntropy {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) : ℝ :=
  ρ.partialTraceRight.linearEntropy

/-- Definitional unfolding of `linearEntanglementEntropy`. -/
lemma linearEntanglementEntropy_def {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) :
    linearEntanglementEntropy ρ = 1 - ρ.partialTraceRight.purity := by rfl

/-- The bipartite concurrence $\mathcal{C}_A(\rho) = \sqrt{2 E_{\mathrm{lin}}(\rho)}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def concurrence {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) : ℝ :=
  Real.sqrt (2 * linearEntanglementEntropy ρ)

/-- Definitional unfolding of `concurrence`. -/
lemma concurrence_def {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) :
    concurrence ρ = Real.sqrt (2 * linearEntanglementEntropy ρ) := by rfl

/-- The bipartite entanglement 2-Rényi entropy
$S_2(\rho_A) = -\log(1 - E_{\mathrm{lin}}(\rho)) = -\log(\mathrm{Pur}(\rho_A))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def entanglementRenyi2 {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) : ℝ :=
  -Real.log (1 - linearEntanglementEntropy ρ)

/-- Definitional unfolding of `entanglementRenyi2`. -/
lemma entanglementRenyi2_def {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) :
    entanglementRenyi2 ρ = -Real.log (1 - linearEntanglementEntropy ρ) := by rfl

/-- The reduced-density anti-flatness
$\mathcal{F}_A(\rho) = \mathrm{Re}\,\mathrm{Tr}(\rho_A^3) - (\mathrm{Re}\,\mathrm{Tr}(\rho_A^2))^2$
where $\rho_A = \mathrm{Tr}_B(\rho)$. -/
@[expose, nolint defsWithUnderscore]
def antiFlatness {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (ρ : Matrix (m × n) (m × n) ℂ) : ℝ :=
  (ρ.partialTraceRight ^ 3).trace.re - ((ρ.partialTraceRight ^ 2).trace.re) ^ 2

/-- Definitional unfolding of `antiFlatness`. -/
lemma antiFlatness_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (ρ : Matrix (m × n) (m × n) ℂ) :
    antiFlatness ρ =
      (ρ.partialTraceRight ^ 3).trace.re - ((ρ.partialTraceRight ^ 2).trace.re) ^ 2 := by rfl

/-- Partial trace over the second factor is invariant under unitary conjugation on the second
factor and equivariant under conjugation on the first factor:
$\mathrm{Tr}_B((U_A \otimes U_B) \rho (U_A \otimes U_B)^{\dagger}) =
U_A \mathrm{Tr}_B(\rho) U_A^{\dagger}$. -/
theorem partialTraceRight_kronecker_unitaryConj
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (UA : Matrix m m ℂ) (UB : Matrix.unitaryGroup n ℂ)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    (((UA ⊗ₖ (UB : Matrix n n ℂ)) * ρ *
      (UA ⊗ₖ (UB : Matrix n n ℂ))ᴴ)).partialTraceRight =
      UA * ρ.partialTraceRight * UAᴴ := by
  classical
  let U : Matrix n n ℂ := UB
  have hUB : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp UB.2
  have hsecond (Y : Matrix (m × n) (m × n) ℂ) :
      (((1 : Matrix m m ℂ) ⊗ₖ U) * Y *
        ((1 : Matrix m m ℂ) ⊗ₖ Uᴴ)).partialTraceRight =
        Y.partialTraceRight := by
    have hL (i a : m) (k x : n) :
        (((1 : Matrix m m ℂ) ⊗ₖ U) * Y) (i, k) (a, x) = ∑ y : n, U k y * Y (i, y) (a, x) := by
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    ext i j
    simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, hL, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    calc
      ∑ k : n, ∑ x : n, (∑ y : n, U k y * Y (i, y) (j, x)) * Uᴴ x k
          = ∑ x : n, ∑ y : n, Y (i, y) (j, x) * (∑ k : n, Uᴴ x k * U k y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ x : n, ∑ y : n, Y (i, y) (j, x) * (Uᴴ * U) x y := rfl
      _ = ∑ k : n, Y (i, k) (j, k) := by
        simp [hUB, Matrix.one_apply]
  have hsplit1 : UA ⊗ₖ U =
      (UA ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ U) := by
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have hsplit2 : (UA ⊗ₖ U)ᴴ =
      ((1 : Matrix m m ℂ) ⊗ₖ Uᴴ) * (UAᴴ ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  change ((UA ⊗ₖ U) * ρ * (UA ⊗ₖ U)ᴴ).partialTraceRight = UA * ρ.partialTraceRight * UAᴴ
  rw [hsplit2, hsplit1]
  have hassoc :
      (UA ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ U) * ρ *
        (((1 : Matrix m m ℂ) ⊗ₖ Uᴴ) * (UAᴴ ⊗ₖ (1 : Matrix n n ℂ))) =
      (UA ⊗ₖ (1 : Matrix n n ℂ)) *
        (((1 : Matrix m m ℂ) ⊗ₖ U) * ρ * ((1 : Matrix m m ℂ) ⊗ₖ Uᴴ)) *
        (UAᴴ ⊗ₖ (1 : Matrix n n ℂ)) := by
    simp only [mul_assoc]
  rw [hassoc, Matrix.partialTraceRight_mul_kronecker_one,
    Matrix.partialTraceRight_kronecker_one_mul, hsecond]

/-- Invariance of linear entanglement entropy under factorized local unitaries $U_A \otimes U_B$. -/
@[simp]
theorem linearEntanglementEntropy_kronecker_unitaryConj
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (UA : Matrix.unitaryGroup m ℂ) (UB : Matrix.unitaryGroup n ℂ)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    linearEntanglementEntropy
      (((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ)) * ρ *
        ((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ))ᴴ) =
      linearEntanglementEntropy ρ := by
  rw [linearEntanglementEntropy_def, partialTraceRight_kronecker_unitaryConj,
    purity_unitaryConj, linearEntanglementEntropy_def]

/-- Invariance of concurrence under factorized local unitaries $U_A \otimes U_B$. -/
@[simp]
theorem concurrence_kronecker_unitaryConj
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (UA : Matrix.unitaryGroup m ℂ) (UB : Matrix.unitaryGroup n ℂ)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    concurrence
      (((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ)) * ρ *
        ((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ))ᴴ) =
      concurrence ρ := by
  rw [concurrence_def, linearEntanglementEntropy_kronecker_unitaryConj, concurrence_def]

/-- Invariance of entanglement 2-Rényi entropy under factorized local unitaries
$U_A \otimes U_B$. -/
@[simp]
theorem entanglementRenyi2_kronecker_unitaryConj
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (UA : Matrix.unitaryGroup m ℂ) (UB : Matrix.unitaryGroup n ℂ)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    entanglementRenyi2
      (((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ)) * ρ *
        ((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ))ᴴ) =
      entanglementRenyi2 ρ := by
  rw [entanglementRenyi2_def, linearEntanglementEntropy_kronecker_unitaryConj,
    entanglementRenyi2_def]

/-- Invariance of reduced-density anti-flatness under factorized local unitaries
$U_A \otimes U_B$. -/
@[simp]
theorem antiFlatness_kronecker_unitaryConj
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (UA : Matrix.unitaryGroup m ℂ) (UB : Matrix.unitaryGroup n ℂ)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    antiFlatness
      (((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ)) * ρ *
        ((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ))ᴴ) =
      antiFlatness ρ := by
  have hUA : (UA : Matrix m m ℂ)ᴴ * (UA : Matrix m m ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp UA.2
  have hpow2 (σ : Matrix m m ℂ) :
      ((UA : Matrix m m ℂ) * σ * (UA : Matrix m m ℂ)ᴴ) ^ 2 =
        (UA : Matrix m m ℂ) * (σ ^ 2) * (UA : Matrix m m ℂ)ᴴ := by
    calc
      ((UA : Matrix m m ℂ) * σ * (UA : Matrix m m ℂ)ᴴ) ^ 2
          = (UA.1 * σ * UA.1ᴴ) * (UA.1 * σ * UA.1ᴴ) := sq _
      _ = UA.1 * (σ * (UA.1ᴴ * UA.1) * σ) * UA.1ᴴ := by simp only [mul_assoc]
      _ = UA.1 * (σ ^ 2) * UA.1ᴴ := by rw [hUA, mul_one, sq]
  have hpow3 (σ : Matrix m m ℂ) :
      ((UA : Matrix m m ℂ) * σ * (UA : Matrix m m ℂ)ᴴ) ^ 3 =
        (UA : Matrix m m ℂ) * (σ ^ 3) * (UA : Matrix m m ℂ)ᴴ := by
    calc
      ((UA : Matrix m m ℂ) * σ * (UA : Matrix m m ℂ)ᴴ) ^ 3
          = ((UA.1 * σ * UA.1ᴴ) ^ 2) * (UA.1 * σ * UA.1ᴴ) := pow_succ _ 2
      _ = (UA.1 * (σ ^ 2) * UA.1ᴴ) * (UA.1 * σ * UA.1ᴴ) := by rw [hpow2]
      _ = UA.1 * ((σ ^ 2) * (UA.1ᴴ * UA.1) * σ) * UA.1ᴴ := by simp only [mul_assoc]
      _ = UA.1 * (σ ^ 3) * UA.1ᴴ := by rw [hUA, mul_one, ← pow_succ]
  have htr (M : Matrix m m ℂ) :
      ((UA : Matrix m m ℂ) * M * (UA : Matrix m m ℂ)ᴴ).trace = M.trace := by
    rw [Matrix.trace_mul_cycle, hUA, one_mul]
  rw [antiFlatness_def, partialTraceRight_kronecker_unitaryConj, hpow3, hpow2, htr, htr,
    antiFlatness_def]

/-! ### Part 2: Hilbert–Schmidt Positivity, Cauchy–Schwarz, and Purity Lipschitz Bounds -/

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- For any matrix $X$, $\mathrm{Re}\,\mathrm{Tr}(X^{\dagger} X) \ge 0$. -/
theorem trace_conjTranspose_mul_self_re_nonneg {m : Type*} [Fintype m]
    (X : Matrix m m ℂ) :
    0 ≤ (Xᴴ * X).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  rw [re_star_mul_self]
  exact Complex.normSq_nonneg (X j i)

/-- If $\mathrm{Re}\,\mathrm{Tr}(X^{\dagger} X) = 0$, then $X = 0$. -/
theorem eq_zero_of_trace_conjTranspose_mul_self_re_eq_zero {m : Type*} [Fintype m]
    {X : Matrix m m ℂ} (hX : (Xᴴ * X).trace.re = 0) :
    X = 0 := by
  have hsum : ∑ i : m, ∑ j : m, Complex.normSq (X j i) = 0 := by
    have h0 := hX
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, re_star_mul_self] at h0
    exact h0
  ext j i
  have hi : ∑ j' : m, Complex.normSq (X j' i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ Complex.normSq_nonneg (X b a)).mp hsum i (Finset.mem_univ i)
  have hij : Complex.normSq (X j i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ Complex.normSq_nonneg (X b i)).mp hi j
      (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hij

/-- For any Hermitian matrix $H$, $\mathrm{Pur}(H) = \mathrm{Re}\,\mathrm{Tr}(H^2) \ge 0$. -/
theorem purity_nonneg_of_isHermitian {m : Type*} [Fintype m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    0 ≤ H.purity := by
  rw [Matrix.purity_def]
  have heq : H * H = Hᴴ * H := by rw [hH.eq]
  rw [heq]
  exact trace_conjTranspose_mul_self_re_nonneg H

/-- Cauchy–Schwarz inequality for the Hilbert–Schmidt trace inner product of Hermitian matrices:
$(\mathrm{Re}\,\mathrm{Tr}(A B))^2 \le
\mathrm{Re}\,\mathrm{Tr}(A^2)\,\mathrm{Re}\,\mathrm{Tr}(B^2)$. -/
theorem trace_mul_re_sq_le_of_isHermitian {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re) ^ 2 ≤ (A * A).trace.re * (B * B).trace.re := by
  have hquad (t : ℝ) :
      0 ≤ (A * A).trace.re - 2 * t * (A * B).trace.re + t ^ 2 * (B * B).trace.re := by
    have hH : (A - (t : ℂ) • B).IsHermitian := by
      ext i j
      simp [hA.apply, hB.apply]
    have hpos := purity_nonneg_of_isHermitian hH
    rw [Matrix.purity_def] at hpos
    change 0 ≤ ((A - (t : ℂ) • B) * (A - (t : ℂ) • B)).trace.re at hpos
    have hexp :
        ((A - (t : ℂ) • B) * (A - (t : ℂ) • B)).trace.re =
          (A * A).trace.re - 2 * t * (A * B).trace.re + t ^ 2 * (B * B).trace.re := by
      have hmul :
          (A - (t : ℂ) • B) * (A - (t : ℂ) • B) =
            A * A - (t : ℂ) • (A * B + B * A) + ((t : ℂ) * (t : ℂ)) • (B * B) := by
        rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, smul_add]
        abel
      rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_mul_comm B A]
      simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
      ring
    linarith
  have hBpos : 0 ≤ (B * B).trace.re := by
    have h := purity_nonneg_of_isHermitian hB
    rwa [Matrix.purity_def] at h
  by_cases hB0 : (B * B).trace.re = 0
  · rw [hB0, mul_zero]
    have hAB0 : (A * B).trace.re = 0 := by
      by_contra hne
      have ht := hquad (((A * A).trace.re + 1) / (2 * (A * B).trace.re))
      rw [hB0, mul_zero, add_zero] at ht
      have hcancel :
          2 * (((A * A).trace.re + 1) / (2 * (A * B).trace.re)) * (A * B).trace.re =
            (A * A).trace.re + 1 := by
        field_simp [hne]
      linarith
    rw [hAB0]; norm_num
  · have hBgt : 0 < (B * B).trace.re := lt_of_le_of_ne hBpos (Ne.symm hB0)
    have ht := hquad ((A * B).trace.re / (B * B).trace.re)
    have hmul := mul_le_mul_of_nonneg_right ht (le_of_lt hBgt)
    have hsimp :
        ((A * A).trace.re - 2 * ((A * B).trace.re / (B * B).trace.re) * (A * B).trace.re +
          ((A * B).trace.re / (B * B).trace.re) ^ 2 * (B * B).trace.re) * (B * B).trace.re =
        (A * A).trace.re * (B * B).trace.re - ((A * B).trace.re) ^ 2 := by
      field_simp [hB0]
      ring
    linarith

/-- Hilbert–Schmidt Lipschitz continuity of subsystem purity: for any two Hermitian matrices
$\sigma_1, \sigma_2$ with $\mathrm{Pur}(\sigma_1) \le 1$ and $\mathrm{Pur}(\sigma_2) \le 1$,
$|\mathrm{Pur}(\sigma_1) - \mathrm{Pur}(\sigma_2)| \le
2 \sqrt{\mathrm{Re}\,\mathrm{Tr}((\sigma_1 - \sigma_2)^2)}$. -/
theorem abs_purity_sub_purity_le {m : Type*} [Fintype m]
    {σ₁ σ₂ : Matrix m m ℂ} (h₁ : σ₁.IsHermitian) (h₂ : σ₂.IsHermitian)
    (hp₁ : σ₁.purity ≤ 1) (hp₂ : σ₂.purity ≤ 1) :
    |σ₁.purity - σ₂.purity| ≤ 2 * Real.sqrt (((σ₁ - σ₂) * (σ₁ - σ₂)).trace.re) := by
  have hsumH : (σ₁ + σ₂).IsHermitian := h₁.add h₂
  have hdiffH : (σ₁ - σ₂).IsHermitian := h₁.sub h₂
  have hcs := trace_mul_re_sq_le_of_isHermitian hsumH hdiffH
  have hprod :
      ((σ₁ + σ₂) * (σ₁ - σ₂)).trace.re = σ₁.purity - σ₂.purity := by
    have hexp : (σ₁ + σ₂) * (σ₁ - σ₂) = σ₁ * σ₁ - σ₂ * σ₂ + (σ₂ * σ₁ - σ₁ * σ₂) := by
      noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm σ₂ σ₁, sub_self, add_zero, Complex.sub_re,
      Matrix.purity_def, Matrix.purity_def]
    rfl
  have hpara :
      ((σ₁ + σ₂) * (σ₁ + σ₂)).trace.re + ((σ₁ - σ₂) * (σ₁ - σ₂)).trace.re =
        2 * σ₁.purity + 2 * σ₂.purity := by
    have hexp :
        (σ₁ + σ₂) * (σ₁ + σ₂) + (σ₁ - σ₂) * (σ₁ - σ₂) =
          (2 : ℂ) • (σ₁ * σ₁) + (2 : ℂ) • (σ₂ * σ₂) := by
      rw [two_smul, two_smul]
      noncomm_ring
    have htr := congrArg (fun M ↦ M.trace.re) hexp
    simpa [Matrix.trace_add, Matrix.trace_smul, Complex.add_re] using htr
  have hdiff_nonneg : 0 ≤ ((σ₁ - σ₂) * (σ₁ - σ₂)).trace.re := by
    have h := purity_nonneg_of_isHermitian hdiffH
    rwa [Matrix.purity_def] at h
  have hsum_le : ((σ₁ + σ₂) * (σ₁ + σ₂)).trace.re ≤ 4 := by
    linarith
  have hsq_le : (σ₁.purity - σ₂.purity) ^ 2 ≤ 4 * ((σ₁ - σ₂) * (σ₁ - σ₂)).trace.re := by
    rw [← hprod]
    exact hcs.trans (mul_le_mul_of_nonneg_right hsum_le hdiff_nonneg)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← Real.sqrt_sq_eq_abs]
  calc
    Real.sqrt ((σ₁.purity - σ₂.purity) ^ 2)
        ≤ Real.sqrt (4 * ((σ₁ - σ₂) * (σ₁ - σ₂)).trace.re) := Real.sqrt_le_sqrt hsq_le
    _ = 2 * Real.sqrt (((σ₁ - σ₂) * (σ₁ - σ₂)).trace.re) := by
      rw [Real.sqrt_mul (by norm_num), hsqrt4]

/-- Hilbert–Schmidt Lipschitz continuity of bipartite linear entanglement entropy: for any two
bipartite states $\rho_1, \rho_2$ whose reduced states $\rho_{1,A}, \rho_{2,A}$ are Hermitian with
purity at most $1$,
$|E_{\mathrm{lin}}(\rho_1) - E_{\mathrm{lin}}(\rho_2)| \le
2 \sqrt{\mathrm{Re}\,\mathrm{Tr}((\rho_{1,A} - \rho_{2,A})^2)}$. -/
theorem abs_linearEntanglementEntropy_sub_le {m n : Type*} [Fintype m] [Fintype n]
    {ρ₁ ρ₂ : Matrix (m × n) (m × n) ℂ}
    (h₁ : ρ₁.partialTraceRight.IsHermitian) (h₂ : ρ₂.partialTraceRight.IsHermitian)
    (hp₁ : ρ₁.partialTraceRight.purity ≤ 1) (hp₂ : ρ₂.partialTraceRight.purity ≤ 1) :
    |linearEntanglementEntropy ρ₁ - linearEntanglementEntropy ρ₂| ≤
      2 * Real.sqrt (((ρ₁.partialTraceRight - ρ₂.partialTraceRight) *
        (ρ₁.partialTraceRight - ρ₂.partialTraceRight)).trace.re) := by
  have hsub :
      linearEntanglementEntropy ρ₁ - linearEntanglementEntropy ρ₂ =
        -(ρ₁.partialTraceRight.purity - ρ₂.partialTraceRight.purity) := by
    rw [linearEntanglementEntropy_def, linearEntanglementEntropy_def]; ring
  rw [hsub, abs_neg]
  exact abs_purity_sub_purity_le h₁ h₂ hp₁ hp₂

/-! ### Part 3: Pauli Tomography, 4-Copy Operator $Q$, and Stabilizer Entropies -/

/-- The Pauli tomography weight
$\Xi_\alpha(\rho) = \frac{1}{2^n} (\mathrm{Re}\,\mathrm{Tr}(P_\alpha \rho))^2$ of an $n$-qubit
matrix $\rho$ at Pauli string label $\alpha \in \mathrm{PauliLabel}\,n$. -/
@[expose, nolint defsWithUnderscore] noncomputable def pauliTomography {n : ℕ}
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) (α : PauliLabel n) : ℝ :=
  ((pauliString α * ρ).trace.re) ^ 2 / (2 : ℝ) ^ n

/-- Definitional unfolding of `pauliTomography`. -/
lemma pauliTomography_def {n : ℕ}
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) (α : PauliLabel n) :
    pauliTomography ρ α = ((pauliString α * ρ).trace.re) ^ 2 / (2 : ℝ) ^ n := by rfl

/-- Every Pauli tomography weight is non-negative: $0 \le \Xi_\alpha(\rho)$. -/
theorem pauliTomography_nonneg {n : ℕ}
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) (α : PauliLabel n) :
    0 ≤ pauliTomography ρ α :=
  div_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) n)

/-- For any Hermitian matrix $\rho$, the Pauli expectation $\mathrm{Tr}(P_\alpha \rho)$ has zero
imaginary part. -/
theorem trace_pauliString_mul_im_of_isHermitian {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : ρ.IsHermitian) (α : PauliLabel n) :
    (pauliString α * ρ).trace.im = 0 := by
  have hconj : star (pauliString α * ρ).trace = (pauliString α * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq,
      pauliString_conjTranspose, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

/-- For any Hermitian matrix $\rho$, $\mathrm{Tr}(P_\alpha \rho) =
(\mathrm{Re}\,\mathrm{Tr}(P_\alpha \rho) : \mathbb{C})$. -/
theorem trace_pauliString_mul_eq_re_of_isHermitian {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : ρ.IsHermitian) (α : PauliLabel n) :
    (pauliString α * ρ).trace = ((pauliString α * ρ).trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [trace_pauliString_mul_im_of_isHermitian hρ α]

/-- For any Hermitian matrix $\rho$, the sum of its Pauli tomography weights equals its purity:
$\sum_\alpha \Xi_\alpha(\rho) = \mathrm{Pur}(\rho)$. -/
theorem sum_pauliTomography_eq_purity_of_isHermitian {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : ρ.IsHermitian) :
    ∑ α : PauliLabel n, pauliTomography ρ α = ρ.purity := by
  have hparseval := congrArg Complex.re (sum_trace_pauliString_mul_mul ρ ρ)
  have hEach (α : PauliLabel n) :
      ((pauliString α * ρ).trace * (pauliString α * ρ).trace).re =
        ((pauliString α * ρ).trace.re) ^ 2 := by
    rw [trace_pauliString_mul_eq_re_of_isHermitian hρ α]
    norm_cast
    ring
  simp only [Complex.re_sum, hEach] at hparseval
  have hR : (((2 : ℂ) ^ n * (ρ * ρ).trace).re) = (2 : ℝ) ^ n * ρ.purity := by
    have h2 : ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Matrix.purity_def]
    rfl
  rw [hR] at hparseval
  simp only [pauliTomography_def, ← Finset.sum_div, hparseval]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact mul_div_cancel_left₀ ρ.purity h2ne

/-- For any pure state density matrix $\rho$, the Pauli tomography weights $\Xi_\alpha(\rho)$ form
a normalized probability distribution on $\mathrm{PauliLabel}\,n$:
$\sum_\alpha \Xi_\alpha(\rho) = 1$. -/
theorem IsPureStateMatrix.sum_pauliTomography_eq_one {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    ∑ α : PauliLabel n, pauliTomography ρ α = 1 := by
  rw [sum_pauliTomography_eq_purity_of_isHermitian hρ.1, hρ.purity_eq_one]

/-- For any pure state density matrix $\rho$ and Pauli string $P_\alpha$,
$|\mathrm{Re}\,\mathrm{Tr}(P_\alpha \rho)| \le 1$. -/
theorem IsPureStateMatrix.abs_trace_pauliString_mul_re_le_one {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ)
    (α : PauliLabel n) :
    |(pauliString α * ρ).trace.re| ≤ 1 := by
  rcases hρ with ⟨hH, hIdem, hTr⟩
  have htr_conj (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
      (ρ * P * ρ).trace = (P * ρ).trace := by
    rw [Matrix.trace_mul_cycle, hIdem, Matrix.trace_mul_comm]
  have hminus : 0 ≤ (((1 - pauliString α) * ρ)ᴴ * ((1 - pauliString α) * ρ)).trace.re :=
    trace_conjTranspose_mul_self_re_nonneg _
  have hplus : 0 ≤ (((1 + pauliString α) * ρ)ᴴ * ((1 + pauliString α) * ρ)).trace.re :=
    trace_conjTranspose_mul_self_re_nonneg _
  have hcalc_minus :
      (((1 - pauliString α) * ρ)ᴴ * ((1 - pauliString α) * ρ)).trace =
        2 - 2 * (pauliString α * ρ).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      pauliString_conjTranspose, hH.eq]
    have hexp :
        ρ * (1 - pauliString α) * ((1 - pauliString α) * ρ) =
          (2 : ℂ) • (ρ * ρ) - (2 : ℂ) • (ρ * pauliString α * ρ) := by
      have hsq : (1 - pauliString α) * (1 - pauliString α) =
          (2 : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) - (2 : ℂ) • pauliString α := by
        calc
          (1 - pauliString α) * (1 - pauliString α)
              = 1 - pauliString α - pauliString α + pauliString α * pauliString α := by
            noncomm_ring
          _ = 1 + 1 - (pauliString α + pauliString α) := by
            rw [pauliString_mul_self]; abel
          _ = (2 : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) - (2 : ℂ) • pauliString α := by
            rw [two_smul, two_smul]
      calc
        ρ * (1 - pauliString α) * ((1 - pauliString α) * ρ)
            = ρ * ((1 - pauliString α) * (1 - pauliString α)) * ρ := by simp only [mul_assoc]
        _ = ρ * ((2 : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) -
              (2 : ℂ) • pauliString α) * ρ := by rw [hsq]
        _ = (2 : ℂ) • (ρ * ρ) - (2 : ℂ) • (ρ * pauliString α * ρ) := by
            simp [mul_sub, sub_mul]
    rw [hexp, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hIdem, hTr, htr_conj]
    simp
  have hcalc_plus :
      (((1 + pauliString α) * ρ)ᴴ * ((1 + pauliString α) * ρ)).trace =
        2 + 2 * (pauliString α * ρ).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      pauliString_conjTranspose, hH.eq]
    have hexp :
        ρ * (1 + pauliString α) * ((1 + pauliString α) * ρ) =
          (2 : ℂ) • (ρ * ρ) + (2 : ℂ) • (ρ * pauliString α * ρ) := by
      have hsq : (1 + pauliString α) * (1 + pauliString α) =
          (2 : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) + (2 : ℂ) • pauliString α := by
        calc
          (1 + pauliString α) * (1 + pauliString α)
              = 1 + pauliString α + pauliString α + pauliString α * pauliString α := by
            noncomm_ring
          _ = 1 + 1 + (pauliString α + pauliString α) := by
            rw [pauliString_mul_self]; abel
          _ = (2 : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) + (2 : ℂ) • pauliString α := by
            rw [two_smul, two_smul]
      calc
        ρ * (1 + pauliString α) * ((1 + pauliString α) * ρ)
            = ρ * ((1 + pauliString α) * (1 + pauliString α)) * ρ := by simp only [mul_assoc]
        _ = ρ * ((2 : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) +
              (2 : ℂ) • pauliString α) * ρ := by rw [hsq]
        _ = (2 : ℂ) • (ρ * ρ) + (2 : ℂ) • (ρ * pauliString α * ρ) := by
            simp [mul_add, add_mul]
    rw [hexp, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hIdem, hTr, htr_conj]
    simp
  rw [hcalc_minus] at hminus
  rw [hcalc_plus] at hplus
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hminus hplus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Papers.arxiv_2501_19261
end

public section

open scoped ComplexOrder Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2501_19261

/-- The 4-copy Pauli operator $Q = \frac{1}{d^2} \sum_{P \in \mathbb{P}_n} P^{\otimes 4}$ on
four copies of the $n$-qubit space ($d = 2^n$). -/
@[irreducible, nolint defsWithUnderscore] noncomputable def pauliQ (n : ℕ) :
    Matrix (Fin 4 → QubitIdx n) (Fin 4 → QubitIdx n) ℂ :=
  ((4 : ℂ) ^ n)⁻¹ • ∑ α : PauliLabel n, (pauliString α).kroneckerPower (Fin 4)

/-- Definitional unfolding of `pauliQ`. -/
lemma pauliQ_def (n : ℕ) :
    pauliQ n = ((4 : ℂ) ^ n)⁻¹ • ∑ α : PauliLabel n, (pauliString α).kroneckerPower (Fin 4) := by
  delta pauliQ; rfl

/-- Trace of $Q \rho^{\otimes 4}$ equals
$\frac{1}{4^n} \sum_\alpha \mathrm{Tr}(P_\alpha \rho)^4$. -/
theorem trace_pauliQ_mul_kroneckerPower {n : ℕ}
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    (pauliQ n * ρ.kroneckerPower (Fin 4)).trace =
      ((4 : ℂ) ^ n)⁻¹ * ∑ α : PauliLabel n, (pauliString α * ρ).trace ^ 4 := by
  rw [pauliQ_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul,
    Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Matrix.kroneckerPower_mul]
  have htr : ((pauliString α * ρ).kroneckerPower (Fin 4)).trace =
      ∏ _i : Fin 4, (pauliString α * ρ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerPower_apply]
    exact (Fintype.prod_sum (fun (_ : Fin 4) (x : QubitIdx n) ↦ (pauliString α * ρ) x x)).symm
  rw [htr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The stabilizer purity $\mathrm{SP}(\rho) = 2^n \mathrm{Re}\,\mathrm{Tr}(Q \rho^{\otimes 4})$
of an $n$-qubit matrix $\rho$. -/
@[irreducible, nolint defsWithUnderscore] noncomputable def stabilizerPurity {n : ℕ}
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) : ℝ :=
  (2 : ℝ) ^ n * (pauliQ n * ρ.kroneckerPower (Fin 4)).trace.re

/-- Definitional unfolding of `stabilizerPurity`. -/
lemma stabilizerPurity_def {n : ℕ} (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    stabilizerPurity ρ = (2 : ℝ) ^ n * (pauliQ n * ρ.kroneckerPower (Fin 4)).trace.re := by
  delta stabilizerPurity; rfl

/-- For any Hermitian matrix $\rho$, $\mathrm{SP}(\rho) = \frac{1}{2^n} \sum_\alpha
(\mathrm{Re}\,\mathrm{Tr}(P_\alpha \rho))^4$. -/
theorem stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : ρ.IsHermitian) :
    stabilizerPurity ρ =
      (∑ α : PauliLabel n, ((pauliString α * ρ).trace.re) ^ 4) / (2 : ℝ) ^ n := by
  rw [stabilizerPurity_def, trace_pauliQ_mul_kroneckerPower]
  have hEach (α : PauliLabel n) :
      (pauliString α * ρ).trace ^ 4 = ((((pauliString α * ρ).trace.re) ^ 4 : ℝ) : ℂ) := by
    rw [trace_pauliString_mul_eq_re_of_isHermitian hρ α]
    norm_cast
  simp_rw [hEach, ← Complex.ofReal_sum]
  have h4 : ((4 : ℂ) ^ n)⁻¹ = ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h4, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h4eq : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  rw [h4eq]
  field_simp [h2ne]

/-- For any Hermitian matrix $\rho$, $\mathrm{SP}(\rho) = 2^n \sum_\alpha \Xi_\alpha(\rho)^2$. -/
theorem stabilizerPurity_eq_sum_pauliTomography_sq_of_isHermitian {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : ρ.IsHermitian) :
    stabilizerPurity ρ = (2 : ℝ) ^ n * ∑ α : PauliLabel n, pauliTomography ρ α ^ 2 := by
  rw [stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hρ]
  simp only [pauliTomography_def, div_pow, ← Finset.sum_div]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow (α : PauliLabel n) :
      (((pauliString α * ρ).trace.re) ^ 2) ^ 2 = ((pauliString α * ρ).trace.re) ^ 4 := by ring
  simp_rw [hpow]
  field_simp [h2ne]

/-- For any pure state density matrix $\rho$, $\frac{1}{2^n} \le \mathrm{SP}(\rho)$. -/
theorem IsPureStateMatrix.inv_two_pow_le_stabilizerPurity {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    ((2 : ℝ) ^ n)⁻¹ ≤ stabilizerPurity ρ := by
  rw [stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hρ.1]
  have h0 : ((pauliString (0 : PauliLabel n) * ρ).trace.re) ^ 4 = 1 := by
    rw [pauliString_zero, one_mul, hρ.2.2, Complex.one_re, one_pow]
  have hle : (1 : ℝ) ≤ ∑ α : PauliLabel n, ((pauliString α * ρ).trace.re) ^ 4 := by
    rw [← h0]
    exact Finset.single_le_sum (f := fun α : PauliLabel n ↦ ((pauliString α * ρ).trace.re) ^ 4)
      (fun α _ ↦ by positivity) (Finset.mem_univ (0 : PauliLabel n))
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right hle (pow_nonneg (by norm_num) n)

/-- Every pure state density matrix has strictly positive stabilizer purity. -/
theorem IsPureStateMatrix.stabilizerPurity_pos {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    0 < stabilizerPurity ρ :=
  lt_of_lt_of_le (inv_pos.mpr (pow_pos (by norm_num) n)) hρ.inv_two_pow_le_stabilizerPurity

/-- Every pure state density matrix has stabilizer purity at most $1$: $\mathrm{SP}(\rho) \le 1$. -/
theorem IsPureStateMatrix.stabilizerPurity_le_one {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    stabilizerPurity ρ ≤ 1 := by
  rw [stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hρ.1]
  have hterm (α : PauliLabel n) :
      ((pauliString α * ρ).trace.re) ^ 4 ≤ ((pauliString α * ρ).trace.re) ^ 2 := by
    have habs := abs_le.mp (hρ.abs_trace_pauliString_mul_re_le_one α)
    have hsq : ((pauliString α * ρ).trace.re) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ((pauliString α * ρ).trace.re)]
  have hsum : ∑ α : PauliLabel n, ((pauliString α * ρ).trace.re) ^ 4 ≤
      ∑ α : PauliLabel n, ((pauliString α * ρ).trace.re) ^ 2 :=
    Finset.sum_le_sum fun α _ ↦ hterm α
  have htot := hρ.sum_pauliTomography_eq_one
  simp only [pauliTomography_def, ← Finset.sum_div] at htot
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hdiv : (∑ α : PauliLabel n, ((pauliString α * ρ).trace.re) ^ 4) / (2 : ℝ) ^ n ≤
      (∑ α : PauliLabel n, ((pauliString α * ρ).trace.re) ^ 2) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right hsum h2pos.le
  linarith

/-- The linear stabilizer entropy $M_{\mathrm{lin}}(\rho) = 1 - \mathrm{SP}(\rho) =
1 - 2^n \mathrm{Re}\,\mathrm{Tr}(Q \rho^{\otimes 4})$. -/
@[irreducible, nolint defsWithUnderscore] noncomputable def linearStabilizerEntropy {n : ℕ}
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) : ℝ :=
  1 - stabilizerPurity ρ

/-- Definitional unfolding of `linearStabilizerEntropy`. -/
lemma linearStabilizerEntropy_def {n : ℕ} (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    linearStabilizerEntropy ρ = 1 - stabilizerPurity ρ := by
  delta linearStabilizerEntropy; rfl

/-- The 2-stabilizer Rényi entropy $M_2(\rho) = -\log(\mathrm{SP}(\rho))$. -/
@[irreducible, nolint defsWithUnderscore] noncomputable def stabilizerRenyi2 {n : ℕ}
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) : ℝ :=
  -Real.log (stabilizerPurity ρ)

/-- Definitional unfolding of `stabilizerRenyi2`. -/
lemma stabilizerRenyi2_def {n : ℕ} (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    stabilizerRenyi2 ρ = -Real.log (stabilizerPurity ρ) := by
  delta stabilizerRenyi2; rfl

/-- For every pure state density matrix $\rho$, $0 \le M_{\mathrm{lin}}(\rho)$. -/
theorem IsPureStateMatrix.linearStabilizerEntropy_nonneg {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    0 ≤ linearStabilizerEntropy ρ := by
  rw [linearStabilizerEntropy_def]; linarith [hρ.stabilizerPurity_le_one]

/-- For every pure state density matrix $\rho$, $M_{\mathrm{lin}}(\rho) \le 1 - 2^{-n}$. -/
theorem IsPureStateMatrix.linearStabilizerEntropy_le_one_sub_inv {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    linearStabilizerEntropy ρ ≤ 1 - ((2 : ℝ) ^ n)⁻¹ := by
  rw [linearStabilizerEntropy_def]; linarith [hρ.inv_two_pow_le_stabilizerPurity]

/-- For every pure state density matrix $\rho$, $M_{\mathrm{lin}}(\rho) < 1$. -/
theorem IsPureStateMatrix.linearStabilizerEntropy_lt_one {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    linearStabilizerEntropy ρ < 1 := by
  rw [linearStabilizerEntropy_def]; linarith [hρ.stabilizerPurity_pos]

/-- For every pure state density matrix $\rho$, $0 \le M_2(\rho)$. -/
theorem IsPureStateMatrix.stabilizerRenyi2_nonneg {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    0 ≤ stabilizerRenyi2 ρ := by
  rw [stabilizerRenyi2_def, neg_nonneg]
  exact Real.log_nonpos hρ.stabilizerPurity_pos.le hρ.stabilizerPurity_le_one

/-! ### Part 4: Clifford Invariance, Stabilizer States, and Tensor-Product Additivity -/

private lemma clifford_conj_pauliString {n : ℕ}
    {C : Matrix.unitaryGroup (QubitIdx n) ℂ} (hC : C ∈ cliffordGroup n) (α : PauliLabel n) :
    ∃ (ω : ℂ) (β : PauliLabel n), ω ^ 4 = 1 ∧
      (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ * pauliString α *
        (C : Matrix (QubitIdx n) (QubitIdx n) ℂ) = ω • pauliString β := by
  have hCinv : C⁻¹ ∈ cliffordGroup n := (cliffordGroup n).inv_mem hC
  have hmem := (hCinv (pauliString α)).mp (isPauliGroupElem_pauliString α)
  rcases hmem with ⟨ω, β, hω, heq⟩
  refine ⟨ω, β, hω, ?_⟩
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using heq

private lemma pauliString_injective {n : ℕ} {α β : PauliLabel n} {ω : ℂ}
    (h : ω • pauliString β = pauliString α) : α = β := by
  by_contra hne
  have htr := congrArg (fun M ↦ (M * pauliString α).trace) h
  rw [Matrix.smul_mul, Matrix.trace_smul, pauliString_trace_mul, pauliString_mul_self,
    Matrix.trace_one, card_qubitIdx] at htr
  rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (Ne.symm hne), smul_zero] at htr
  have h2ne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))
  exact h2ne htr.symm

/-- Stabilizer purity is invariant under Clifford conjugation:
$\mathrm{SP}(C \rho C^{\dagger}) = \mathrm{SP}(\rho)$ for all $C \in \mathcal{C}(2^n)$. -/
theorem stabilizerPurity_cliffordConj {n : ℕ}
    {C : Matrix.unitaryGroup (QubitIdx n) ℂ} (hC : C ∈ cliffordGroup n)
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    stabilizerPurity (unitaryConj C ρ) = stabilizerPurity ρ := by
  have hC1 : (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ *
      (C : Matrix (QubitIdx n) (QubitIdx n) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp C.2
  have hC2 : (C : Matrix (QubitIdx n) (QubitIdx n) ℂ) *
      (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp C.2
  choose ω f hω hf using fun α : PauliLabel n ↦ clifford_conj_pauliString hC α
  have hfinj : Function.Injective f := by
    intro α₁ α₂ hfeq
    have h1 := hf α₁
    have h2 := hf α₂
    rw [hfeq] at h1
    have hω₂ne : ω α₂ ≠ 0 := by
      intro h0
      have := hω α₂; rw [h0, zero_pow (by norm_num)] at this; exact zero_ne_one this
    have hmul :
        (ω α₁ * (ω α₂)⁻¹) • (C.1ᴴ * pauliString α₂ * C.1) = C.1ᴴ * pauliString α₁ * C.1 := by
      rw [h1, h2, smul_smul, mul_assoc, inv_mul_cancel₀ hω₂ne, mul_one]
    have hconj : (ω α₁ * (ω α₂)⁻¹) • pauliString α₂ = pauliString α₁ := by
      calc
        (ω α₁ * (ω α₂)⁻¹) • pauliString α₂
            = C.1 * ((ω α₁ * (ω α₂)⁻¹) • (C.1ᴴ * pauliString α₂ * C.1)) * C.1ᴴ := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          calc
            pauliString α₂ = (C.1 * C.1ᴴ) * pauliString α₂ * (C.1 * C.1ᴴ) := by
              rw [hC2, one_mul, mul_one]
            _ = C.1 * (C.1ᴴ * pauliString α₂ * C.1) * C.1ᴴ := by simp only [mul_assoc]
        _ = C.1 * (C.1ᴴ * pauliString α₁ * C.1) * C.1ᴴ := by rw [hmul]
        _ = (C.1 * C.1ᴴ) * pauliString α₁ * (C.1 * C.1ᴴ) := by simp only [mul_assoc]
        _ = pauliString α₁ := by rw [hC2, one_mul, mul_one]
    exact pauliString_injective hconj
  have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  rw [stabilizerPurity_def, stabilizerPurity_def, trace_pauliQ_mul_kroneckerPower,
    trace_pauliQ_mul_kroneckerPower]
  congr 2
  have hsum :
      ∑ α : PauliLabel n, (pauliString α * unitaryConj C ρ).trace ^ 4 =
        ∑ α : PauliLabel n, (pauliString (f α) * ρ).trace ^ 4 := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have htr : (pauliString α * unitaryConj C ρ).trace =
        ω α * (pauliString (f α) * ρ).trace := by
      calc
        (pauliString α * (C.1 * ρ * C.1ᴴ)).trace
            = (pauliString α * (C.1 * ρ) * C.1ᴴ).trace := by simp only [mul_assoc]
        _ = (C.1ᴴ * pauliString α * C.1 * ρ).trace := by
          rw [Matrix.trace_mul_cycle]; simp only [mul_assoc]
        _ = (ω α • pauliString (f α) * ρ).trace := by rw [hf α]
        _ = ω α * (pauliString (f α) * ρ).trace := by
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [htr, mul_pow, hω α, one_mul]
  rw [hsum]
  congr 1
  exact Fintype.sum_bijective f hfbij _ _ (fun _ ↦ rfl)

/-- Linear stabilizer entropy is invariant under Clifford conjugation:
$M_{\mathrm{lin}}(C \rho C^{\dagger}) = M_{\mathrm{lin}}(\rho)$. -/
theorem linearStabilizerEntropy_cliffordConj {n : ℕ}
    {C : Matrix.unitaryGroup (QubitIdx n) ℂ} (hC : C ∈ cliffordGroup n)
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    linearStabilizerEntropy (unitaryConj C ρ) = linearStabilizerEntropy ρ := by
  rw [linearStabilizerEntropy_def, stabilizerPurity_cliffordConj hC, linearStabilizerEntropy_def]

/-- 2-stabilizer Rényi entropy is invariant under Clifford conjugation:
$M_2(C \rho C^{\dagger}) = M_2(\rho)$. -/
theorem stabilizerRenyi2_cliffordConj {n : ℕ}
    {C : Matrix.unitaryGroup (QubitIdx n) ℂ} (hC : C ∈ cliffordGroup n)
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    stabilizerRenyi2 (unitaryConj C ρ) = stabilizerRenyi2 ρ := by
  rw [stabilizerRenyi2_def, stabilizerPurity_cliffordConj hC, stabilizerRenyi2_def]

/-- Every computational basis state $|x\rangle\langle x|$ has unit stabilizer purity:
$\mathrm{SP}(|x\rangle\langle x|) = 1$. -/
@[simp]
theorem stabilizerPurity_compBasisState {n : ℕ} (x : QubitIdx n) :
    stabilizerPurity (compBasisState x) = 1 := by
  have hH := (isPureStateMatrix_compBasisState x).1
  rw [stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hH]
  have hdiag (α : PauliLabel n) :
      ((pauliString α * compBasisState x).trace.re) ^ 4 =
        ∏ i : Fin n, if α i = 0 ∨ α i = 3 then (1 : ℝ) else 0 := by
    rw [trace_mul_compBasisState, pauliString_apply]
    have hprod :
        ∏ i : Fin n, singlePauli (α i) (x i) (x i) =
          ((∏ i : Fin n, (singlePauli (α i) (x i) (x i)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      generalize α i = a; generalize x i = b
      rw [singlePauli_diag_eq]
      fin_cases a <;> fin_cases b <;> simp
    rw [hprod, Complex.ofReal_re, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    generalize α i = a; generalize x i = b
    rw [singlePauli_diag_eq]
    fin_cases a <;> fin_cases b <;> norm_num
  simp_rw [hdiag]
  rw [(Fintype.prod_sum (fun (_ : Fin n) (a : Fin 4) ↦
    if a = 0 ∨ a = 3 then (1 : ℝ) else 0)).symm]
  have h1 : (∑ a : Fin 4, if a = 0 ∨ a = 3 then (1 : ℝ) else 0) = 2 := by
    rw [Fin.sum_univ_four]; norm_num
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact div_self (pow_ne_zero n (by norm_num))

/-- Every pure stabilizer state has unit stabilizer purity: $\mathrm{SP}(\rho) = 1$. -/
theorem stabilizerPurity_eq_one_of_mem_stabilizerStates {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : ρ ∈ stabilizerStates n) :
    stabilizerPurity ρ = 1 := by
  rcases hρ with ⟨C, hC, x, rfl⟩
  change stabilizerPurity (unitaryConj C (compBasisState x)) = 1
  rw [stabilizerPurity_cliffordConj hC, stabilizerPurity_compBasisState]

/-- Every pure stabilizer state has zero linear stabilizer entropy: $M_{\mathrm{lin}}(\rho) = 0$. -/
theorem linearStabilizerEntropy_eq_zero_of_mem_stabilizerStates {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : ρ ∈ stabilizerStates n) :
    linearStabilizerEntropy ρ = 0 := by
  rw [linearStabilizerEntropy_def, stabilizerPurity_eq_one_of_mem_stabilizerStates hρ, sub_self]

/-- Every pure stabilizer state has zero 2-stabilizer Rényi entropy: $M_2(\rho) = 0$. -/
theorem stabilizerRenyi2_eq_zero_of_mem_stabilizerStates {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : ρ ∈ stabilizerStates n) :
    stabilizerRenyi2 ρ = 0 := by
  rw [stabilizerRenyi2_def, stabilizerPurity_eq_one_of_mem_stabilizerStates hρ, Real.log_one,
    neg_zero]

end Papers.arxiv_2501_19261
end

public section

open scoped ComplexOrder Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2501_19261

/-- Canonical splitting equivalence between $(n_A + n_B)$-qubit computational basis indices and
bipartite pairs $\mathrm{QubitIdx}\,n_A \times \mathrm{QubitIdx}\,n_B$. -/
@[expose, nolint defsWithUnderscore] def qubitSplitEquiv (nA nB : ℕ) :
    QubitIdx (nA + nB) ≃ QubitIdx nA × QubitIdx nB :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (Fin 2))).trans
    (Equiv.sumArrowEquivProdArrow (Fin nA) (Fin nB) (Fin 2))

/-- Definitional unfolding of `qubitSplitEquiv`. -/
lemma qubitSplitEquiv_def (nA nB : ℕ) :
    qubitSplitEquiv nA nB =
      (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (Fin 2))).trans
        (Equiv.sumArrowEquivProdArrow (Fin nA) (Fin nB) (Fin 2)) := by rfl

/-- Canonical splitting equivalence for $(n_A + n_B)$-qubit Pauli labels. -/
@[expose, nolint defsWithUnderscore] def pauliLabelSplitEquiv (nA nB : ℕ) :
    PauliLabel (nA + nB) ≃ PauliLabel nA × PauliLabel nB :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (Fin 4))).trans
    (Equiv.sumArrowEquivProdArrow (Fin nA) (Fin nB) (Fin 4))

/-- Definitional unfolding of `pauliLabelSplitEquiv`. -/
lemma pauliLabelSplitEquiv_def (nA nB : ℕ) :
    pauliLabelSplitEquiv nA nB =
      (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (Fin 4))).trans
        (Equiv.sumArrowEquivProdArrow (Fin nA) (Fin nB) (Fin 4)) := by rfl

/-- Embedding a bipartite Kronecker product $A \otimes B$ on $\mathrm{QubitIdx}\,n_A \times
\mathrm{QubitIdx}\,n_B$ as an $(n_A + n_B)$-qubit matrix. -/
@[expose, nolint defsWithUnderscore] def bipartiteTensor {nA nB : ℕ}
    (A : Matrix (QubitIdx nA) (QubitIdx nA) ℂ)
    (B : Matrix (QubitIdx nB) (QubitIdx nB) ℂ) :
    Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ :=
  Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm (A ⊗ₖ B)

/-- Definitional unfolding of `bipartiteTensor`. -/
lemma bipartiteTensor_def {nA nB : ℕ}
    (A : Matrix (QubitIdx nA) (QubitIdx nA) ℂ)
    (B : Matrix (QubitIdx nB) (QubitIdx nB) ℂ) :
    bipartiteTensor A B =
      Matrix.reindex (qubitSplitEquiv nA nB).symm
        (qubitSplitEquiv nA nB).symm (A ⊗ₖ B) := by rfl

/-- Entrywise evaluation of `bipartiteTensor`. -/
@[simp, grind =]
lemma bipartiteTensor_apply {nA nB : ℕ}
    (A : Matrix (QubitIdx nA) (QubitIdx nA) ℂ)
    (B : Matrix (QubitIdx nB) (QubitIdx nB) ℂ)
    (x y : QubitIdx (nA + nB)) :
    bipartiteTensor A B x y =
      A (qubitSplitEquiv nA nB x).1 (qubitSplitEquiv nA nB y).1 *
        B (qubitSplitEquiv nA nB x).2 (qubitSplitEquiv nA nB y).2 := by rfl

/-- Every $(n_A + n_B)$-qubit Pauli string splits as the bipartite tensor product of its $A$ and
$B$ factors. -/
theorem pauliString_eq_bipartiteTensor {nA nB : ℕ} (α : PauliLabel (nA + nB)) :
    pauliString α =
      bipartiteTensor (pauliString (pauliLabelSplitEquiv nA nB α).1)
        (pauliString (pauliLabelSplitEquiv nA nB α).2) := by
  ext x y
  simp only [pauliString_apply, bipartiteTensor_apply]
  rw [← Fintype.prod_equiv finSumFinEquiv
    (fun s ↦ singlePauli (α (finSumFinEquiv s)) (x (finSumFinEquiv s)) (y (finSumFinEquiv s)))
    (fun i ↦ singlePauli (α i) (x i) (y i)) (fun _ ↦ rfl),
    Fintype.prod_sum_type]
  rfl

/-- Stabilizer purity is multiplicative under bipartite tensor products of Hermitian matrices:
$\mathrm{SP}(\rho_A \otimes \rho_B) = \mathrm{SP}(\rho_A)\,\mathrm{SP}(\rho_B)$. -/
theorem stabilizerPurity_bipartiteTensor {nA nB : ℕ}
    {ρA : Matrix (QubitIdx nA) (QubitIdx nA) ℂ}
    {ρB : Matrix (QubitIdx nB) (QubitIdx nB) ℂ}
    (hA : ρA.IsHermitian) (hB : ρB.IsHermitian) :
    stabilizerPurity (bipartiteTensor ρA ρB) =
      stabilizerPurity ρA * stabilizerPurity ρB := by
  have htr (α : PauliLabel (nA + nB)) :
      (pauliString α * bipartiteTensor ρA ρB).trace =
        (pauliString (pauliLabelSplitEquiv nA nB α).1 * ρA).trace *
          (pauliString (pauliLabelSplitEquiv nA nB α).2 * ρB).trace := by
    rw [pauliString_eq_bipartiteTensor α, bipartiteTensor, bipartiteTensor,
      Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_mul_equiv _ _ _ (qubitSplitEquiv nA nB), ← Matrix.mul_kronecker_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    rw [Fintype.sum_equiv (qubitSplitEquiv nA nB) _
      (fun p : QubitIdx nA × QubitIdx nB ↦
        ((pauliString (pauliLabelSplitEquiv nA nB α).1 * ρA) ⊗ₖ
          (pauliString (pauliLabelSplitEquiv nA nB α).2 * ρB)) p p)
      (fun _ ↦ rfl)]
    exact Matrix.trace_kronecker _ _
  have hAB : (bipartiteTensor ρA ρB).IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, bipartiteTensor_apply, star_mul']
    rw [hA.apply, hB.apply, mul_comm]
  rw [stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hAB,
    stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hA,
    stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hB]
  have hre (α : PauliLabel (nA + nB)) :
      ((pauliString α * bipartiteTensor ρA ρB).trace.re) ^ 4 =
        ((pauliString (pauliLabelSplitEquiv nA nB α).1 * ρA).trace.re) ^ 4 *
          ((pauliString (pauliLabelSplitEquiv nA nB α).2 * ρB).trace.re) ^ 4 := by
    rw [htr α, Complex.mul_re, trace_pauliString_mul_im_of_isHermitian hA,
      trace_pauliString_mul_im_of_isHermitian hB, mul_zero, sub_zero, mul_pow]
  simp_rw [hre]
  rw [Fintype.sum_equiv (pauliLabelSplitEquiv nA nB) _
    (fun p : PauliLabel nA × PauliLabel nB ↦
      ((pauliString p.1 * ρA).trace.re) ^ 4 * ((pauliString p.2 * ρB).trace.re) ^ 4)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, pow_add, div_mul_div_comm]

/-- 2-stabilizer Rényi entropy is additive under bipartite tensor products of pure states:
$M_2(\rho_A \otimes \rho_B) = M_2(\rho_A) + M_2(\rho_B)$. -/
theorem stabilizerRenyi2_bipartiteTensor {nA nB : ℕ}
    {ρA : Matrix (QubitIdx nA) (QubitIdx nA) ℂ}
    {ρB : Matrix (QubitIdx nB) (QubitIdx nB) ℂ}
    (hA : IsPureStateMatrix ρA) (hB : IsPureStateMatrix ρB) :
    stabilizerRenyi2 (bipartiteTensor ρA ρB) =
      stabilizerRenyi2 ρA + stabilizerRenyi2 ρB := by
  rw [stabilizerRenyi2_def, stabilizerRenyi2_def, stabilizerRenyi2_def,
    stabilizerPurity_bipartiteTensor hA.1 hB.1,
    Real.log_mul hA.stabilizerPurity_pos.ne' hB.stabilizerPurity_pos.ne']
  ring

/-! ### Part 5: Frobenius and Trace-Norm Lipschitz Bounds for Stabilizer Purity -/

/-- The Frobenius (Hilbert–Schmidt) norm squared of `Matrix.toEuclideanLin A` equals
$\mathrm{Re}\,\mathrm{Tr}(A^{\dagger} A)$. -/
theorem frobenius_toEuclideanLin_sq {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ (EuclideanSpace ℂ m) (EuclideanSpace ℂ m)
      (Matrix.toEuclideanLin A) ^ 2 = (Aᴴ * A).trace.re := by
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq
    (EuclideanSpace.basisFun m ℂ) (EuclideanSpace.basisFun m ℂ)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, re_star_mul_self]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ⟪EuclideanSpace.basisFun m ℂ j,
      Matrix.toEuclideanLin A (EuclideanSpace.basisFun m ℂ i)⟫_ℂ = A j i := by
    rw [← (EuclideanSpace.basisFun m ℂ).repr_apply_apply,
      ← OrthonormalBasis.coe_toBasis_repr_apply,
      ← OrthonormalBasis.coe_toBasis,
      ← LinearMap.toMatrix_apply (v₁ := (EuclideanSpace.basisFun m ℂ).toBasis)
        (v₂ := (EuclideanSpace.basisFun m ℂ).toBasis),
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  rw [hinner, Complex.normSq_eq_norm_sq]

/-- The Frobenius norm is bounded above by the Schatten-1 (nuclear / trace) norm:
$\|A\|_2 \le \|A\|_1$. -/
theorem frobenius_le_nuclear {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (A : E →ₗ[ℂ] F) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ E F A ≤
      TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ E F A := by
  have hsq : TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ E F A ^ 2 ≤
      TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ E F A ^ 2 := by
    rw [LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
      TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
      ← LinearMap.sum_fin_singularValues A (fun s ↦ s) rfl]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ LinearMap.singularValues_nonneg A i
  have hf : 0 ≤ TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ E F A :=
    apply_nonneg _ _
  have hn : 0 ≤ TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ E F A :=
    apply_nonneg _ _
  nlinarith

/-- Sharp Frobenius Lipschitz bound for $2^n \mathrm{Re}\,\mathrm{Tr}(Q \rho^{\otimes 4})$ on pure
states: $2^n |\mathrm{Re}\,\mathrm{Tr}(Q(\psi^{\otimes 4} - \phi^{\otimes 4}))| \le
4 \|\psi - \phi\|_2$. -/
theorem abs_two_pow_mul_trace_pauliQ_sub_le_four {n : ℕ}
    {ψ φ : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hψ : IsPureStateMatrix ψ) (hφ : IsPureStateMatrix φ) :
    (2 : ℝ) ^ n * |((pauliQ n * (ψ.kroneckerPower (Fin 4) - φ.kroneckerPower (Fin 4))).trace.re)| ≤
      4 * TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
        (EuclideanSpace ℂ (QubitIdx n)) (EuclideanSpace ℂ (QubitIdx n))
        (Matrix.toEuclideanLin (ψ - φ)) := by
  have hlin :
      (2 : ℝ) ^ n * (pauliQ n * (ψ.kroneckerPower (Fin 4) - φ.kroneckerPower (Fin 4))).trace.re =
        stabilizerPurity ψ - stabilizerPurity φ := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, mul_sub, stabilizerPurity_def,
      stabilizerPurity_def]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hlhs :
      (2 : ℝ) ^ n *
          |((pauliQ n * (ψ.kroneckerPower (Fin 4) - φ.kroneckerPower (Fin 4))).trace.re)| =
        |stabilizerPurity ψ - stabilizerPurity φ| := by
    rw [← abs_of_pos h2pos, ← abs_mul, hlin]
  rw [hlhs, stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hψ.1,
    stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hφ.1, ← sub_div, ← Finset.sum_sub_distrib,
    abs_div, abs_of_pos h2pos]
  let a (α : PauliLabel n) : ℝ := (pauliString α * ψ).trace.re
  let b (α : PauliLabel n) : ℝ := (pauliString α * φ).trace.re
  have hbound :
      |∑ α : PauliLabel n, (a α ^ 4 - b α ^ 4)| ≤
        2 * ∑ α : PauliLabel n, |a α - b α| * |a α + b α| := by
    calc
      |∑ α : PauliLabel n, (a α ^ 4 - b α ^ 4)|
          ≤ ∑ α : PauliLabel n, |a α ^ 4 - b α ^ 4| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : PauliLabel n, 2 * (|a α - b α| * |a α + b α|) := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        have ha := abs_le.mp (hψ.abs_trace_pauliString_mul_re_le_one α)
        have hb := abs_le.mp (hφ.abs_trace_pauliString_mul_re_le_one α)
        have hsqa : a α ^ 2 ≤ 1 := by nlinarith
        have hsqb : b α ^ 2 ≤ 1 := by nlinarith
        have hfac : a α ^ 4 - b α ^ 4 = (a α - b α) * (a α + b α) * (a α ^ 2 + b α ^ 2) := by
          ring
        rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a α ^ 2 + b α ^ 2)]
        have h2le : a α ^ 2 + b α ^ 2 ≤ 2 := by linarith
        have hprod0 : 0 ≤ |a α - b α| * |a α + b α| := by positivity
        nlinarith
      _ = 2 * ∑ α : PauliLabel n, |a α - b α| * |a α + b α| := by rw [Finset.mul_sum]
  have hcs :
      (∑ α : PauliLabel n, |a α - b α| * |a α + b α|) ^ 2 ≤
        (∑ α : PauliLabel n, (a α - b α) ^ 2) * (∑ α : PauliLabel n, (a α + b α) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun α ↦ |a α - b α|) (fun α ↦ |a α + b α|)
    simpa [sq_abs] using h
  have hdiff_sum :
      ∑ α : PauliLabel n, (a α - b α) ^ 2 =
        (2 : ℝ) ^ n * TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
          (EuclideanSpace ℂ (QubitIdx n)) (EuclideanSpace ℂ (QubitIdx n))
          (Matrix.toEuclideanLin (ψ - φ)) ^ 2 := by
    have hH : (ψ - φ).IsHermitian := hψ.1.sub hφ.1
    have hparse := sum_pauliTomography_eq_purity_of_isHermitian hH
    simp only [pauliTomography_def, ← Finset.sum_div] at hparse
    have hmul : ∑ α : PauliLabel n, ((pauliString α * (ψ - φ)).trace.re) ^ 2 =
        (2 : ℝ) ^ n * (ψ - φ).purity := by
      rw [← hparse, mul_div_cancel₀ _ h2pos.ne']
    have hpur : (ψ - φ).purity = TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
        (EuclideanSpace ℂ (QubitIdx n)) (EuclideanSpace ℂ (QubitIdx n))
        (Matrix.toEuclideanLin (ψ - φ)) ^ 2 := by
      rw [frobenius_toEuclideanLin_sq, hH.eq, Matrix.purity_def]
      rfl
    rw [← hpur, ← hmul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have : (pauliString α * (ψ - φ)).trace.re = a α - b α := by
      simp [a, b, Matrix.mul_sub, Matrix.trace_sub]
    rw [this]
  have hsum_sum :
      ∑ α : PauliLabel n, (a α + b α) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
    have h1 : ∑ α : PauliLabel n, a α ^ 2 = (2 : ℝ) ^ n := by
      have h := hψ.sum_pauliTomography_eq_one
      simp only [pauliTomography_def, ← Finset.sum_div] at h
      exact (div_eq_iff h2pos.ne').mp h |>.trans (one_mul _)
    have h2 : ∑ α : PauliLabel n, b α ^ 2 = (2 : ℝ) ^ n := by
      have h := hφ.sum_pauliTomography_eq_one
      simp only [pauliTomography_def, ← Finset.sum_div] at h
      exact (div_eq_iff h2pos.ne').mp h |>.trans (one_mul _)
    calc
      ∑ α : PauliLabel n, (a α + b α) ^ 2
          ≤ ∑ α : PauliLabel n, (2 * a α ^ 2 + 2 * b α ^ 2) := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        nlinarith [sq_nonneg (a α - b α)]
      _ = 2 * ∑ α : PauliLabel n, a α ^ 2 + 2 * ∑ α : PauliLabel n, b α ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 4 * (2 : ℝ) ^ n := by rw [h1, h2]; ring
  set F := TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
    (EuclideanSpace ℂ (QubitIdx n)) (EuclideanSpace ℂ (QubitIdx n))
    (Matrix.toEuclideanLin (ψ - φ))
  have hF0 : 0 ≤ F := apply_nonneg _ _
  have hcs2 : ∑ α : PauliLabel n, |a α - b α| * |a α + b α| ≤ 2 * (2 : ℝ) ^ n * F := by
    have hsqle : (∑ α : PauliLabel n, |a α - b α| * |a α + b α|) ^ 2 ≤
        (2 * (2 : ℝ) ^ n * F) ^ 2 := by
      calc
        (∑ α : PauliLabel n, |a α - b α| * |a α + b α|) ^ 2
            ≤ (∑ α : PauliLabel n, (a α - b α) ^ 2) * (∑ α : PauliLabel n, (a α + b α) ^ 2) :=
          hcs
        _ ≤ ((2 : ℝ) ^ n * F ^ 2) * (4 * (2 : ℝ) ^ n) := by
          rw [hdiff_sum]
          exact mul_le_mul_of_nonneg_left hsum_sum (by positivity)
        _ = (2 * (2 : ℝ) ^ n * F) ^ 2 := by ring
    have hL0 : 0 ≤ ∑ α : PauliLabel n, |a α - b α| * |a α + b α| :=
      Finset.sum_nonneg fun α _ ↦ by positivity
    have hR0 : 0 ≤ 2 * (2 : ℝ) ^ n * F := by positivity
    nlinarith
  rw [div_le_iff₀ h2pos]
  calc
    |∑ α : PauliLabel n, (a α ^ 4 - b α ^ 4)|
        ≤ 2 * ∑ α : PauliLabel n, |a α - b α| * |a α + b α| := hbound
    _ ≤ 2 * (2 * (2 : ℝ) ^ n * F) := by linarith
    _ = 4 * F * (2 : ℝ) ^ n := by ring

/-- Trace-norm (Schatten-1) Lipschitz bound for $2^n \mathrm{Re}\,\mathrm{Tr}(Q \psi^{\otimes 4})$:
$2^n |\mathrm{Re}\,\mathrm{Tr}(Q(\psi^{\otimes 4} - \phi^{\otimes 4}))| \le
\frac{27}{5} \|\psi - \phi\|_1$. -/
theorem abs_two_pow_mul_trace_pauliQ_sub_le {n : ℕ}
    {ψ φ : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hψ : IsPureStateMatrix ψ) (hφ : IsPureStateMatrix φ) :
    (2 : ℝ) ^ n * |((pauliQ n * (ψ.kroneckerPower (Fin 4) - φ.kroneckerPower (Fin 4))).trace.re)| ≤
      (27 / 5 : ℝ) * TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
        (EuclideanSpace ℂ (QubitIdx n)) (EuclideanSpace ℂ (QubitIdx n))
        (Matrix.toEuclideanLin (ψ - φ)) := by
  have h4 := abs_two_pow_mul_trace_pauliQ_sub_le_four hψ hφ
  have hfn := frobenius_le_nuclear (Matrix.toEuclideanLin (ψ - φ))
  have hn0 : 0 ≤ TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
      (EuclideanSpace ℂ (QubitIdx n)) (EuclideanSpace ℂ (QubitIdx n))
      (Matrix.toEuclideanLin (ψ - φ)) := apply_nonneg _ _
  linarith

/-- Trace-norm (Schatten-1) Lipschitz bound for linear stabilizer entropy on pure states:
$|M_{\mathrm{lin}}(\psi) - M_{\mathrm{lin}}(\phi)| \le \frac{27}{5} \|\psi - \phi\|_1$. -/
theorem abs_linearStabilizerEntropy_sub_le {n : ℕ}
    {ψ φ : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hψ : IsPureStateMatrix ψ) (hφ : IsPureStateMatrix φ) :
    |linearStabilizerEntropy ψ - linearStabilizerEntropy φ| ≤
      (27 / 5 : ℝ) * TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
        (EuclideanSpace ℂ (QubitIdx n)) (EuclideanSpace ℂ (QubitIdx n))
        (Matrix.toEuclideanLin (ψ - φ)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have heq :
      |linearStabilizerEntropy ψ - linearStabilizerEntropy φ| =
        (2 : ℝ) ^ n *
          |((pauliQ n * (ψ.kroneckerPower (Fin 4) - φ.kroneckerPower (Fin 4))).trace.re)| := by
    rw [← abs_of_pos h2pos, ← abs_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, mul_sub,
      ← stabilizerPurity_def, ← stabilizerPurity_def, linearStabilizerEntropy_def,
      linearStabilizerEntropy_def]
    rw [show (1 - stabilizerPurity ψ) - (1 - stabilizerPurity φ) =
      -(stabilizerPurity ψ - stabilizerPurity φ) by ring, abs_neg]
  rw [heq]
  exact abs_two_pow_mul_trace_pauliQ_sub_le hψ hφ

end Papers.arxiv_2501_19261
