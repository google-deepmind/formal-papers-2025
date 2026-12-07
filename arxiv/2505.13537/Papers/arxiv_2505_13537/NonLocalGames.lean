module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romi Lifshitz, "Noise-Robust Self-Testing:
   Detecting Non-Locality in Noisy Non-Local Inputs", arXiv:2505.13537 (v1),
   https://arxiv.org/abs/2505.13537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Channel
public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Quantum States, Depolarizing Channels, Correlations, and Non-Local Games

Foundational quantum-information carriers and non-local game definitions for
`arXiv:2505.13537v1` (Section II.A and Section II.C), built on canonical `CStarMatrix`,
`QuantumInformation.QuantumChannel`, and `QuantumInformation.QuantumObservable` types.

## Main declarations

1. **Kronecker product API on `CStarMatrix`**, maximally mixed states, pure/mixed density
   matrices, separable vs. entangled bipartite states, and the maximally entangled EPR pair.
2. **2-qubit and 4-qubit depolarizing channels** (`depolarizing2Qubit`, `depolarizing4Qubit`) as
   explicit `QuantumInformation.QuantumChannel` CPTP maps, together with their closed-form action
   on tensor product states.
3. **Bipartite correlations, LHV models, and quantum realizations** (`Correlation`,
   `IsLHVCorrelation`, `quantumCorrelation`, `IsQuantumCorrelation`), two-player non-local games
   (`NonLocalGame`, `gameScore`, `classicalBound`, `quantumBound`, `ViolatesGame`), and the proof
   that non-locality implies entanglement (`nonlocality_implies_entanglement`).

## Source correspondence

- `main.tex` (`arXiv:2505.13537v1`, Secs. II.A & II.C):
  - Quantum states, separability, EPR state, POVMs, projective measurements (lines 218–263).
  - Tensor product of quantum channels (Lemma 1), 2-qubit and 4-qubit depolarizing channels
    (Definitions II.12–II.13, lines 264–278).
  - LHV models, Bell inequalities, "Non-locality implies Entanglement" (Theorem II.1,
    lines 298–310).
  - 2-Player Non-Local Game, Strategy, Score, Local/Quantum Bounds, Violation
    (Definitions II.19–II.24, lines 314–354).
-/

public section

namespace Papers.arxiv_2505_13537

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

/-! ### Kronecker products on `CStarMatrix` -/

section Kronecker

/-- The Kronecker tensor product `A ⊗ B` lifted to `CStarMatrix`. -/
@[expose] def kron {m₁ m₂ : Type*} (A : CStarMatrix m₁ m₁ ℂ) (B : CStarMatrix m₂ m₂ ℂ) :
    CStarMatrix (m₁ × m₂) (m₁ × m₂) ℂ :=
  CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm A ⊗ₖ CStarMatrix.ofMatrix.symm B)

/-- Definitional unfolding of `kron`. -/
theorem kron_def {m₁ m₂ : Type*} (A : CStarMatrix m₁ m₁ ℂ) (B : CStarMatrix m₂ m₂ ℂ) :
    kron A B = CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm A ⊗ₖ CStarMatrix.ofMatrix.symm B) :=
  by rfl

/-- Entrywise evaluation of `kron`. -/
@[simp, grind =] theorem kron_apply {m₁ m₂ : Type*} (A : CStarMatrix m₁ m₁ ℂ)
    (B : CStarMatrix m₂ m₂ ℂ) (i₁ j₁ : m₁) (i₂ j₂ : m₂) :
    kron A B (i₁, i₂) (j₁, j₂) = A i₁ j₁ * B i₂ j₂ := by rfl

/-- Kronecker product of `1` with `1` is `1`. -/
@[simp] theorem kron_one_one {m₁ m₂ : Type*} [DecidableEq m₁] [DecidableEq m₂] :
    kron (1 : CStarMatrix m₁ m₁ ℂ) (1 : CStarMatrix m₂ m₂ ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  change (if i₁ = j₁ then (1 : ℂ) else 0) * (if i₂ = j₂ then (1 : ℂ) else 0) =
    if (i₁, i₂) = (j₁, j₂) then (1 : ℂ) else 0
  split_ifs <;> simp_all

/-- Multiplication distributes over `kron`. -/
@[simp] theorem kron_mul_kron {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (A₁ B₁ : CStarMatrix m₁ m₁ ℂ) (A₂ B₂ : CStarMatrix m₂ m₂ ℂ) :
    kron A₁ A₂ * kron B₁ B₂ = kron (A₁ * B₁) (A₂ * B₂) := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul]
  exact (Matrix.mul_kronecker_mul _ _ _ _).symm

/-- Adjoint commutes with `kron`. -/
@[simp] theorem star_kron {m₁ m₂ : Type*} (A : CStarMatrix m₁ m₁ ℂ) (B : CStarMatrix m₂ m₂ ℂ) :
    star (kron A B) = kron (star A) (star B) := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_star]
  exact Matrix.conjTranspose_kronecker _ _

/-- Left additivity of `kron`. -/
theorem kron_add_left {m₁ m₂ : Type*} (A₁ A₂ : CStarMatrix m₁ m₁ ℂ)
    (B : CStarMatrix m₂ m₂ ℂ) : kron (A₁ + A₂) B = kron A₁ B + kron A₂ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [add_mul]

/-- Right additivity of `kron`. -/
theorem kron_add_right {m₁ m₂ : Type*} (A : CStarMatrix m₁ m₁ ℂ)
    (B₁ B₂ : CStarMatrix m₂ m₂ ℂ) : kron A (B₁ + B₂) = kron A B₁ + kron A B₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_add]

/-- Left scalar equivariance of `kron`. -/
@[simp] theorem kron_smul_left {m₁ m₂ : Type*} (c : ℂ) (A : CStarMatrix m₁ m₁ ℂ)
    (B : CStarMatrix m₂ m₂ ℂ) : kron (c • A) B = c • kron A B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_assoc]

/-- Right scalar equivariance of `kron`. -/
@[simp] theorem kron_smul_right {m₁ m₂ : Type*} (c : ℂ) (A : CStarMatrix m₁ m₁ ℂ)
    (B : CStarMatrix m₂ m₂ ℂ) : kron A (c • B) = c • kron A B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_left_comm]

/-- Left sum distributivity of `kron`. -/
theorem kron_sum_left {ι m₁ m₂ : Type*} (s : Finset ι) (A : ι → CStarMatrix m₁ m₁ ℂ)
    (B : CStarMatrix m₂ m₂ ℂ) : kron (∑ i ∈ s, A i) B = ∑ i ∈ s, kron (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kron_add_left, ih]

/-- Right sum distributivity of `kron`. -/
theorem kron_sum_right {ι m₁ m₂ : Type*} (A : CStarMatrix m₁ m₁ ℂ) (s : Finset ι)
    (B : ι → CStarMatrix m₂ m₂ ℂ) : kron A (∑ i ∈ s, B i) = ∑ i ∈ s, kron A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kron_add_right, ih]

/-- Trace is multiplicative under `kron`. -/
@[simp] theorem trace_kron {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (A : CStarMatrix m₁ m₁ ℂ) (B : CStarMatrix m₂ m₂ ℂ) :
    CStarMatrix.trace (kron A B) = CStarMatrix.trace A * CStarMatrix.trace B :=
  Matrix.trace_kronecker _ _

/-- The Kronecker product of two positive `CStarMatrix` matrices is positive. -/
theorem kron_nonneg {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] {A : CStarMatrix m₁ m₁ ℂ}
    {B : CStarMatrix m₂ m₂ ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ kron A B := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  have h : star (kron R S) * kron R S = kron (star R * R) (star S * S) := by
    rw [star_kron, kron_mul_kron]
  exact h ▸ star_mul_self_nonneg (kron R S)

/-- The Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kron {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {ρ₁ : CStarMatrix m₁ m₁ ℂ} {ρ₂ : CStarMatrix m₂ m₂ ℂ}
    (h₁ : CStarMatrix.IsDensityMatrix ρ₁) (h₂ : CStarMatrix.IsDensityMatrix ρ₂) :
    CStarMatrix.IsDensityMatrix (kron ρ₁ ρ₂) :=
  (CStarMatrix.isDensityMatrix_iff _).mpr
    ⟨kron_nonneg h₁.nonneg h₂.nonneg, by simp [h₁.trace_eq_one, h₂.trace_eq_one]⟩

/-- Action of a tensor-product quantum channel on `kron A B`. -/
theorem quantumChannel_kronecker_kron {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (A : CStarMatrix n₁ n₁ ℂ) (B : CStarMatrix n₂ n₂ ℂ) :
    (Φ₁.kronecker Φ₂) (kron A B) = kron (Φ₁ A) (Φ₂ B) :=
  Φ₁.kronecker_ofMatrix_kronecker Φ₂ (CStarMatrix.ofMatrix.symm A) (CStarMatrix.ofMatrix.symm B)

end Kronecker

/-! ### Quantum states, EPR pair, separability, and measurements -/

section QuantumStates

/-- A density matrix `ρ` is a *pure state* if it is idempotent (`ρ * ρ = ρ`). -/
@[expose] def IsPureState {n : Type*} [Fintype n] (ρ : CStarMatrix n n ℂ) : Prop :=
  CStarMatrix.IsDensityMatrix ρ ∧ ρ * ρ = ρ

/-- A density matrix `ρ` is a *mixed state* if it is not pure (`ρ * ρ ≠ ρ`). -/
@[expose] def IsMixedState {n : Type*} [Fintype n] (ρ : CStarMatrix n n ℂ) : Prop :=
  CStarMatrix.IsDensityMatrix ρ ∧ ρ * ρ ≠ ρ

/-- The maximally mixed state `((card n)⁻¹ : ℝ) • 1` on an `n`-dimensional system. -/
@[expose] noncomputable def maximallyMixed (n : Type*) [Fintype n] [DecidableEq n] :
    CStarMatrix n n ℂ :=
  (Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ)

/-- Definitional unfolding of `maximallyMixed`. -/
theorem maximallyMixed_def (n : Type*) [Fintype n] [DecidableEq n] :
    maximallyMixed n = (Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ) := by rfl

/-- The maximally mixed state is a density matrix. -/
theorem isDensityMatrix_maximallyMixed (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    CStarMatrix.IsDensityMatrix (maximallyMixed n) :=
  CStarMatrix.isDensityMatrix_inv_card_smul_one

/-- Entrywise evaluation of `maximallyMixed`. -/
@[simp, grind =] theorem maximallyMixed_apply (n : Type*) [Fintype n] [DecidableEq n]
    (i j : n) :
    maximallyMixed n i j = if i = j then ((Fintype.card n : ℂ)⁻¹) else 0 := by
  by_cases h : i = j <;> simp [maximallyMixed, h, Complex.real_smul]

/-- The maximally mixed state on `Fin 2 × Fin 2` is mixed. -/
theorem isMixedState_maximallyMixed_two_qubit :
    IsMixedState (maximallyMixed (Fin 2 × Fin 2)) := by
  refine ⟨isDensityMatrix_maximallyMixed _, fun h ↦ ?_⟩
  have h00 := congrArg (fun M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
    M (0, 0) (0, 0)) h
  simp only [CStarMatrix.mul_apply, maximallyMixed_apply] at h00
  norm_num at h00

/-- A bipartite density matrix `ρ` is *separable* if it is a finite convex combination of product
density matrices `kron (ρA i) (ρB i)`. -/
@[expose] def IsSeparable {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (ρ : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (ρA : Fin k → CStarMatrix n₁ n₁ ℂ) (ρB : Fin k → CStarMatrix n₂ n₂ ℂ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∀ i, CStarMatrix.IsDensityMatrix (ρA i)) ∧
    (∀ i, CStarMatrix.IsDensityMatrix (ρB i)) ∧
    ρ = ∑ i, (p i : ℂ) • kron (ρA i) (ρB i)

/-- Every separable state is a density matrix. -/
theorem IsSeparable.isDensityMatrix {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {ρ : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ} (h : IsSeparable ρ) :
    CStarMatrix.IsDensityMatrix ρ := by
  rcases h with ⟨k, p, ρA, ρB, hp, hsum, hA, hB, rfl⟩
  rw [CStarMatrix.isDensityMatrix_iff]
  refine ⟨Finset.sum_nonneg fun i _ ↦ ?_, ?_⟩
  · have hkron : 0 ≤ kron (ρA i) (ρB i) := kron_nonneg (hA i).nonneg (hB i).nonneg
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hkron
    let s : ℂ := ((Real.sqrt (p i) : ℝ) : ℂ)
    have hs : star s = s := by rw [Complex.star_def, Complex.conj_ofReal]
    have hs2 : s * s = (p i : ℂ) := by
      dsimp only [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
    have hprod : star (s • R) * (s • R) = (p i : ℂ) • kron (ρA i) (ρB i) := by
      rw [star_smul, hs, smul_mul_assoc, mul_smul_comm, smul_smul, hs2, ← hR]
    exact hprod ▸ star_mul_self_nonneg (s • R)
  · rw [CStarMatrix.trace_sum]
    calc ∑ i : Fin k, CStarMatrix.trace ((p i : ℂ) • kron (ρA i) (ρB i))
        = ∑ i : Fin k, (p i : ℂ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [CStarMatrix.trace_smul, trace_kron, (hA i).trace_eq_one, (hB i).trace_eq_one,
            mul_one, smul_eq_mul, mul_one]
      _ = ((∑ i : Fin k, p i : ℝ) : ℂ) := by push_cast; rfl
      _ = 1 := by rw [hsum, Complex.ofReal_one]

/-- A bipartite density matrix `ρ` is *entangled* if it is not separable. -/
@[expose] def IsEntangled {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (ρ : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ) : Prop :=
  CStarMatrix.IsDensityMatrix ρ ∧ ¬ IsSeparable ρ

/-- A bipartite density matrix on `n × n` is *maximally entangled* if it is pure and both of its
reduced density matrices are maximally mixed. -/
@[expose] def IsMaximallyEntangled {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix (n × n) (n × n) ℂ) : Prop :=
  IsPureState ρ ∧
    CStarMatrix.partialTraceRightCP n n ρ = maximallyMixed n ∧
    CStarMatrix.partialTraceLeftCP n n ρ = maximallyMixed n

/-- The canonical 2-qubit EPR Bell ket `(|00⟩ + |11⟩) / √2`. -/
@[expose] noncomputable def eprKet : (Fin 2 × Fin 2) → ℂ :=
  fun p ↦ if p.1 = p.2 then (Real.sqrt 2 : ℂ)⁻¹ else 0

/-- The 2-qubit EPR density matrix `|Φ⁺⟩⟨Φ⁺|`. -/
@[expose] noncomputable def eprState : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  CStarMatrix.pureState eprKet

/-- Entrywise evaluation of `eprState`. -/
@[simp] theorem eprState_apply (i₁ i₂ j₁ j₂ : Fin 2) :
    eprState (i₁, i₂) (j₁, j₂) =
      if i₁ = i₂ ∧ j₁ = j₂ then (1 / 2 : ℂ) else 0 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    rw [← mul_inv, h2, one_div]
  simp only [eprState, CStarMatrix.pureState_apply, eprKet]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  · simp [hi, hj, hsq]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

/-- `eprState` is a pure density matrix. -/
theorem isPureState_eprState : IsPureState eprState := by
  have hdens : CStarMatrix.IsDensityMatrix eprState := by
    rw [CStarMatrix.isDensityMatrix_iff]
    refine ⟨CStarMatrix.pureState_nonneg eprKet, ?_⟩
    rw [CStarMatrix.trace_def, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp
    norm_num
  refine ⟨hdens, ?_⟩
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [CStarMatrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> norm_num

/-- `eprState` is a density matrix. -/
theorem isDensityMatrix_eprState : CStarMatrix.IsDensityMatrix eprState :=
  isPureState_eprState.1

/-- The right partial trace of `eprState` is the maximally mixed qubit state `I₂ / 2`. -/
@[simp] theorem partialTraceRight_eprState :
    CStarMatrix.partialTraceRightCP (Fin 2) (Fin 2) eprState = maximallyMixed (Fin 2) := by
  ext i j
  rw [CStarMatrix.partialTraceRightCP_apply, maximallyMixed_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The left partial trace of `eprState` is the maximally mixed qubit state `I₂ / 2`. -/
@[simp] theorem partialTraceLeft_eprState :
    CStarMatrix.partialTraceLeftCP (Fin 2) (Fin 2) eprState = maximallyMixed (Fin 2) := by
  ext i j
  rw [CStarMatrix.partialTraceLeftCP_apply, maximallyMixed_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `eprState` is maximally entangled. -/
theorem isMaximallyEntangled_eprState : IsMaximallyEntangled eprState :=
  ⟨isPureState_eprState, partialTraceRight_eprState, partialTraceLeft_eprState⟩

/-- A `QuantumObservable` is a *projective measurement* if its effects are mutually orthogonal
idempotents. -/
@[expose] def IsProjectiveObservable {n Ω : Type*} [Fintype n] [Fintype Ω] [DecidableEq n]
    (A : QuantumObservable n Ω) : Prop :=
  (∀ x, A x * A x = A x) ∧ ∀ x y, x ≠ y → A x * A y = 0

/-- `QuantumObservable.stdBasisProj n` is a projective measurement. -/
theorem isProjectiveObservable_stdBasisProj (n : Type*) [Fintype n] [DecidableEq n] :
    IsProjectiveObservable (QuantumObservable.stdBasisProj n) := by
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · ext i j
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single x]
    · simp only [QuantumObservable.stdBasisProj_apply, CStarMatrix.stdBasis_apply]
      by_cases hi : x = i <;> simp [hi]
    · intro k _ hk
      simp only [QuantumObservable.stdBasisProj_apply, CStarMatrix.stdBasis_apply]
      by_cases hxk : x = k
      · exact absurd hxk.symm hk
      · simp [hxk]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · ext i j
    rw [CStarMatrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [QuantumObservable.stdBasisProj_apply, CStarMatrix.stdBasis_apply]
    by_cases hkx : x = k
    · have hky : y ≠ k := fun h ↦ hxy (hkx.trans h.symm)
      simp [hky]
    · simp [hkx]

end QuantumStates

/-! ### 2-qubit and 4-qubit depolarizing channels -/

section DepolarizingChannels

/-- The 2-qubit depolarizing channel with visibility `η ∈ [0, 1]`:
`ε_η^{2-qubit}(ρ) = η² ρ + (1 - η²) (I₄ / 4)` (or `η² ρ + (1 - η²) Tr(ρ) (I₄ / 4)` linearly). -/
@[expose] noncomputable def depolarizing2Qubit (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    QuantumChannel (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  have h1 : 0 ≤ η ^ 2 := sq_nonneg η
  have h2 : 0 ≤ 1 - η ^ 2 := by nlinarith
  let Φ₁ := CompletelyPositiveMap.smulNonneg (η ^ 2) h1
    (CompletelyPositiveMap.id (CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
  let Φ₂ := CompletelyPositiveMap.smulNonneg (1 - η ^ 2) h2
    (QuantumChannel.replace (maximallyMixed (Fin 2 × Fin 2))
      (isDensityMatrix_maximallyMixed (Fin 2 × Fin 2))).toCP
  ⟨CompletelyPositiveMap.addCP Φ₁ Φ₂, fun X ↦ by
    have htr_mix : CStarMatrix.trace (maximallyMixed (Fin 2 × Fin 2)) = 1 :=
      (isDensityMatrix_maximallyMixed (Fin 2 × Fin 2)).trace_eq_one
    have h1X : Φ₁.toLinearMap X = ((η ^ 2 : ℝ) : ℂ) • X := rfl
    have h2X : Φ₂.toLinearMap X =
        ((1 - η ^ 2 : ℝ) : ℂ) • (CStarMatrix.trace X • maximallyMixed (Fin 2 × Fin 2)) := rfl
    change CStarMatrix.trace (Φ₁.toLinearMap X + Φ₂.toLinearMap X) = CStarMatrix.trace X
    rw [h1X, h2X, CStarMatrix.trace_add, CStarMatrix.trace_smul, CStarMatrix.trace_smul,
      CStarMatrix.trace_smul, htr_mix, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    have hc : ((η ^ 2 : ℝ) : ℂ) + ((1 - η ^ 2 : ℝ) : ℂ) = 1 := by push_cast; ring
    calc ((η ^ 2 : ℝ) : ℂ) * CStarMatrix.trace X +
          ((1 - η ^ 2 : ℝ) : ℂ) * CStarMatrix.trace X
        = (((η ^ 2 : ℝ) : ℂ) + ((1 - η ^ 2 : ℝ) : ℂ)) * CStarMatrix.trace X := by ring
      _ = CStarMatrix.trace X := by rw [hc, one_mul]⟩

/-- Action of `depolarizing2Qubit` on an arbitrary matrix. -/
theorem depolarizing2Qubit_apply_matrix {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (X : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    depolarizing2Qubit η hη0 hη1 X =
      (η ^ 2 : ℂ) • X +
        ((1 - η ^ 2 : ℝ) : ℂ) • (CStarMatrix.trace X • maximallyMixed (Fin 2 × Fin 2)) := by
  have h : depolarizing2Qubit η hη0 hη1 X =
      ((η ^ 2 : ℝ) : ℂ) • X +
        ((1 - η ^ 2 : ℝ) : ℂ) • (CStarMatrix.trace X • maximallyMixed (Fin 2 × Fin 2)) := rfl
  rw [h, Complex.ofReal_pow]

/-- Action of `depolarizing2Qubit` on a unit-trace density matrix `ρ`. -/
@[simp] theorem depolarizing2Qubit_apply {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {ρ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : CStarMatrix.trace ρ = 1) :
    depolarizing2Qubit η hη0 hη1 ρ =
      (η ^ 2 : ℂ) • ρ + ((1 - η ^ 2 : ℝ) : ℂ) • maximallyMixed (Fin 2 × Fin 2) := by
  rw [depolarizing2Qubit_apply_matrix, hρ, one_smul]

/-- The 4-qubit depolarizing channel `ε_η^{4-qubit} = ε_η^{2-qubit} ⊗ ε_η^{2-qubit}`. -/
@[expose] noncomputable def depolarizing4Qubit (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    QuantumChannel ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  (depolarizing2Qubit η hη0 hη1).kronecker (depolarizing2Qubit η hη0 hη1)

/-- Closed-form four-term expansion of `depolarizing4Qubit` on a product state `kron ρ₁ ρ₂`. -/
theorem depolarizing4Qubit_kron {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {ρ₁ ρ₂ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h₁ : CStarMatrix.trace ρ₁ = 1) (h₂ : CStarMatrix.trace ρ₂ = 1) :
    depolarizing4Qubit η hη0 hη1 (kron ρ₁ ρ₂) =
      (η ^ 4 : ℂ) • kron ρ₁ ρ₂ +
        ((η ^ 2 * (1 - η ^ 2) : ℝ) : ℂ) • kron ρ₁ (maximallyMixed (Fin 2 × Fin 2)) +
        ((η ^ 2 * (1 - η ^ 2) : ℝ) : ℂ) • kron (maximallyMixed (Fin 2 × Fin 2)) ρ₂ +
        (((1 - η ^ 2) ^ 2 : ℝ) : ℂ) •
          kron (maximallyMixed (Fin 2 × Fin 2)) (maximallyMixed (Fin 2 × Fin 2)) := by
  rw [depolarizing4Qubit, quantumChannel_kronecker_kron,
    depolarizing2Qubit_apply hη0 hη1 h₁, depolarizing2Qubit_apply hη0 hη1 h₂]
  rw [kron_add_left, kron_add_right, kron_add_right]
  simp only [kron_smul_left, kron_smul_right, smul_smul]
  have h1 : (η ^ 2 : ℂ) * (η ^ 2 : ℂ) = (η ^ 4 : ℂ) := by ring
  have h2 : (η ^ 2 : ℂ) * ((1 - η ^ 2 : ℝ) : ℂ) = ((η ^ 2 * (1 - η ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  have h3 : ((1 - η ^ 2 : ℝ) : ℂ) * (η ^ 2 : ℂ) = ((η ^ 2 * (1 - η ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  have h4 : ((1 - η ^ 2 : ℝ) : ℂ) * ((1 - η ^ 2 : ℝ) : ℂ) = (((1 - η ^ 2) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, h3, h4]
  abel

end DepolarizingChannels

/-! ### Bipartite correlations, LHV models, quantum strategies, and non-local games -/

section NonLocalGames

/-- A bipartite correlation (box / behaviour) `P(a, b | x, y)` is a conditional probability
distribution over answer pairs `(a, b)` for each question pair `(x, y)`. -/
@[ext] structure Correlation (X Y A B : Type*) [Fintype A] [Fintype B] where
  /-- Conditional outcome probability `P(a, b | x, y)`. -/
  prob : X → Y → A → B → ℝ
  /-- Nonnegativity of conditional probabilities. -/
  nonneg : ∀ x y a b, 0 ≤ prob x y a b
  /-- Normalization over `(a, b)` for each question pair `(x, y)`. -/
  sum_eq_one : ∀ x y, ∑ a : A, ∑ b : B, prob x y a b = 1

/-- A correlation admits a *local hidden variable* (LHV) model if it is a finite convex mixture
of local product distributions `P(a | x, λ) P(b | y, λ)`. -/
@[expose] def IsLHVCorrelation {X Y A B : Type*} [Fintype A] [Fintype B]
    (P : Correlation X Y A B) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (pA : Fin k → X → A → ℝ) (pB : Fin k → Y → B → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∀ i x a, 0 ≤ pA i x a) ∧ (∀ i x, ∑ a : A, pA i x a = 1) ∧
    (∀ i y b, 0 ≤ pB i y b) ∧ (∀ i y, ∑ b : B, pB i y b = 1) ∧
    ∀ x y a b, P.prob x y a b = ∑ i, p i * pA i x a * pB i y b

/-- Deterministic local strategies `(f, g)` induce an LHV correlation. -/
@[expose] def deterministicCorrelation {X Y A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (f : X → A) (g : Y → B) : Correlation X Y A B where
  prob x y a b := if a = f x ∧ b = g y then 1 else 0
  nonneg _ _ _ _ := by split_ifs <;> norm_num
  sum_eq_one x y := by
    simp only [ite_and]
    rw [Finset.sum_eq_single (f x)]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single (g y)]
      · simp
      · intro b _ hb; simp [hb]
      · intro hb; exact absurd (Finset.mem_univ (g y)) hb
    · intro a _ ha
      simp [ha]
    · intro ha; exact absurd (Finset.mem_univ (f x)) ha

/-- Every deterministic correlation admits an LHV model. -/
theorem isLHVCorrelation_deterministic {X Y A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B) :
    IsLHVCorrelation (deterministicCorrelation f g) := by
  refine ⟨1, fun _ ↦ 1, fun _ x a ↦ if a = f x then 1 else 0,
    fun _ y b ↦ if b = g y then 1 else 0,
    fun _ ↦ zero_le_one, by simp, fun _ _ _ ↦ by dsimp only; split_ifs <;> norm_num,
    fun _ x ↦ by simp, fun _ _ _ ↦ by dsimp only; split_ifs <;> norm_num, fun _ y ↦ by simp, ?_⟩
  intro x y a b
  simp only [deterministicCorrelation, Fin.sum_univ_one, one_mul]
  by_cases ha : a = f x <;> by_cases hb : b = g y <;> simp [ha, hb]

/-- Born-rule correlation `P(a, b | x, y) = Tr(ρ (M_{a|x} ⊗ N_{b|y}))` generated by a bipartite
quantum state `ρ` and local POVMs `M, N`. -/
@[expose] noncomputable def quantumCorrelation {X Y A B : Type*} [Fintype A] [Fintype B]
    {dA dB : ℕ} (ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B) :
    Correlation X Y A B where
  prob x y a b := (CStarMatrix.trace (ρ * kron (M x a) (N y b))).re
  nonneg x y a b := by
    have hnn := CStarMatrix.trace_mul_nonneg hρ.nonneg
      (kron_nonneg ((M x).nonneg a) ((N y).nonneg b))
    exact (Complex.nonneg_iff.mp hnn).1
  sum_eq_one x y := by
    have hre : ∀ a b,
        ((CStarMatrix.trace (ρ * kron (M x a) (N y b))).re : ℂ) =
          CStarMatrix.trace (ρ * kron (M x a) (N y b)) := by
      intro a b
      have hnn := CStarMatrix.trace_mul_nonneg hρ.nonneg
        (kron_nonneg ((M x).nonneg a) ((N y).nonneg b))
      exact Complex.ext rfl (by simp [(Complex.nonneg_iff.mp hnn).2])
    have hsumC :
        ((∑ a : A, ∑ b : B, (CStarMatrix.trace (ρ * kron (M x a) (N y b))).re : ℝ) : ℂ) = 1 := by
      push_cast
      simp_rw [hre, ← CStarMatrix.trace_sum, ← Finset.mul_sum, ← kron_sum_right,
        (N y).sum_eq_one, ← kron_sum_left, (M x).sum_eq_one, kron_one_one, mul_one,
        hρ.trace_eq_one]
    exact Complex.ofReal_inj.mp hsumC

/-- A bipartite correlation is *quantum-realizable* if it arises via the Born rule from some
finite-dimensional bipartite density matrix and local POVMs. -/
@[expose] def IsQuantumCorrelation {X Y A B : Type*} [Fintype A] [Fintype B]
    (P : Correlation X Y A B) : Prop :=
  ∃ (dA dB : ℕ) (ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B),
    P = quantumCorrelation ρ hρ M N

/-- Every deterministic classical correlation is quantum-realizable on `Fin 1 × Fin 1`. -/
theorem isQuantumCorrelation_deterministic {X Y A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B) :
    IsQuantumCorrelation (deterministicCorrelation f g) := by
  let ρ : CStarMatrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := 1
  have hρ : CStarMatrix.IsDensityMatrix ρ := by
    rw [CStarMatrix.isDensityMatrix_iff]
    exact ⟨zero_le_one, by simp [ρ]⟩
  let M : X → QuantumObservable (Fin 1) A := fun x ↦
    QuantumObservable.trivial (Fin 1) (fun a ↦ if a = f x then 1 else 0)
      (fun a ↦ by split_ifs <;> norm_num) (by simp)
  let N : Y → QuantumObservable (Fin 1) B := fun y ↦
    QuantumObservable.trivial (Fin 1) (fun b ↦ if b = g y then 1 else 0)
      (fun b ↦ by split_ifs <;> norm_num) (by simp)
  refine ⟨1, 1, ρ, hρ, M, N, ?_⟩
  ext x y a b
  simp only [quantumCorrelation, M, N, QuantumObservable.trivial_apply, kron_smul_left,
    kron_smul_right, kron_one_one, mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul,
    hρ.trace_eq_one, mul_one, deterministicCorrelation]
  by_cases ha : a = f x <;> by_cases hb : b = g y <;> simp [ha, hb]

/-- A 2-player non-local game `G = (X, Y, A, B, π, V)`. -/
structure NonLocalGame (X Y A B : Type*) [Fintype X] [Fintype Y] where
  /-- Question distribution `π(x, y)`. -/
  pi : X → Y → ℝ
  /-- Nonnegativity of question weights. -/
  pi_nonneg : ∀ x y, 0 ≤ pi x y
  /-- Normalization of question distribution. -/
  pi_sum : ∑ x : X, ∑ y : Y, pi x y = 1
  /-- Winning predicate `V(a, b | x, y)`. -/
  win : X → Y → A → B → Bool

/-- Expected winning probability of a correlation `P` in game `G`. -/
@[expose] def gameScore {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) (P : Correlation X Y A B) : ℝ :=
  ∑ x : X, ∑ y : Y, G.pi x y * ∑ a : A, ∑ b : B, if G.win x y a b then P.prob x y a b else 0

/-- Any correlation scores at most `1` in any non-local game. -/
theorem gameScore_le_one {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) (P : Correlation X Y A B) : gameScore G P ≤ 1 := by
  calc gameScore G P
      ≤ ∑ x : X, ∑ y : Y, G.pi x y * ∑ a : A, ∑ b : B, P.prob x y a b := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
          Finset.sum_le_sum fun b _ ↦ ?_) (G.pi_nonneg x y)
        split_ifs
        · exact le_rfl
        · exact P.nonneg x y a b
    _ = 1 := by simp_rw [P.sum_eq_one, mul_one, G.pi_sum]

/-- Any correlation has nonnegative score in any non-local game. -/
theorem gameScore_nonneg {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) (P : Correlation X Y A B) : 0 ≤ gameScore G P := by
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (G.pi_nonneg x y) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_)
  split_ifs
  · exact P.nonneg x y a b
  · exact le_rfl

/-- Deterministic score of functions `f : X → A` and `g : Y → B` in game `G`. -/
@[expose] def detScore {X Y A B : Type*} [Fintype X] [Fintype Y]
    (G : NonLocalGame X Y A B) (f : X → A) (g : Y → B) : ℝ :=
  ∑ x : X, ∑ y : Y, if G.win x y (f x) (g y) then G.pi x y else 0

/-- Deterministic score agrees with `gameScore` on `deterministicCorrelation`. -/
theorem gameScore_deterministic {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] [DecidableEq A] [DecidableEq B] (G : NonLocalGame X Y A B)
    (f : X → A) (g : Y → B) :
    gameScore G (deterministicCorrelation f g) = detScore G f g := by
  simp only [gameScore, detScore]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hsum : (∑ a : A, ∑ b : B,
      if G.win x y a b then (deterministicCorrelation f g).prob x y a b else 0) =
      if G.win x y (f x) (g y) then 1 else 0 := by
    rw [Finset.sum_eq_single (f x)]
    · rw [Finset.sum_eq_single (g y)]
      · simp [deterministicCorrelation]
      · intro b _ hb; simp [deterministicCorrelation, hb]
      · intro hb; exact absurd (Finset.mem_univ (g y)) hb
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [deterministicCorrelation, ha]
    · intro ha; exact absurd (Finset.mem_univ (f x)) ha
  rw [hsum]
  split_ifs <;> ring

/-- Every deterministic strategy achieves score at most `1`. -/
theorem detScore_le_one {X Y A B : Type*} [Fintype X] [Fintype Y]
    (G : NonLocalGame X Y A B) (f : X → A) (g : Y → B) : detScore G f g ≤ 1 := by
  calc detScore G f g
      ≤ ∑ x : X, ∑ y : Y, G.pi x y := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact G.pi_nonneg x y
    _ = 1 := G.pi_sum

/-- The classical (LHV) bound `ω_c(G)` of a game. -/
noncomputable def classicalBound {X Y A B : Type*} [Fintype X] [Fintype Y]
    (G : NonLocalGame X Y A B) : ℝ :=
  sSup { s : ℝ | ∃ (f : X → A) (g : Y → B), detScore G f g = s }

/-- Every deterministic strategy scores at most `classicalBound G`. -/
theorem detScore_le_classicalBound {X Y A B : Type*} [Fintype X] [Fintype Y]
    (G : NonLocalGame X Y A B) (f : X → A) (g : Y → B) :
    detScore G f g ≤ classicalBound G := by
  refine le_csSup ⟨1, ?_⟩ ⟨f, g, rfl⟩
  rintro s ⟨f', g', rfl⟩
  exact detScore_le_one G f' g'

/-- Characterization of `classicalBound G ≤ c`. -/
theorem classicalBound_le_iff {X Y A B : Type*} [Fintype X] [Fintype Y] [Nonempty A]
    [Nonempty B] (G : NonLocalGame X Y A B) {c : ℝ} :
    classicalBound G ≤ c ↔ ∀ (f : X → A) (g : Y → B), detScore G f g ≤ c := by
  let a0 : A := Classical.arbitrary A
  let b0 : B := Classical.arbitrary B
  have hne : { s : ℝ | ∃ (f : X → A) (g : Y → B), detScore G f g = s }.Nonempty :=
    ⟨_, fun _ ↦ a0, fun _ ↦ b0, rfl⟩
  refine ⟨fun h f g ↦ (detScore_le_classicalBound G f g).trans h, fun h ↦ csSup_le hne ?_⟩
  rintro s ⟨f, g, rfl⟩
  exact h f g

/-- For finite answer alphabets, some deterministic strategy attains `classicalBound G`. -/
theorem exists_detScore_eq_classicalBound {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Finite A] [Finite B] [Nonempty A] [Nonempty B] (G : NonLocalGame X Y A B) :
    ∃ (f : X → A) (g : Y → B), detScore G f g = classicalBound G := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let S : Finset ℝ :=
    Finset.image (fun fg : (X → A) × (Y → B) ↦ detScore G fg.1 fg.2) Finset.univ
  have hSne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ
    (fun _ ↦ Classical.arbitrary A, fun _ ↦ Classical.arbitrary B))⟩
  obtain ⟨fg, _, hfg⟩ := Finset.mem_image.mp (Finset.max'_mem S hSne)
  refine ⟨fg.1, fg.2, le_antisymm (detScore_le_classicalBound G fg.1 fg.2) ?_⟩
  rw [classicalBound_le_iff]
  intro f g
  exact (Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ (f, g)))).trans_eq hfg.symm

private lemma sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    (∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, F a b c d) =
      ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, F a b c d := by
  calc (∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, F a b c d)
      = ∑ c : γ, ∑ a : α, ∑ d : δ, ∑ b : β, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a : α, ∑ c : γ, ∑ d : δ, ∑ b : β, F a b c d := Finset.sum_comm
    _ = ∑ a : α, ∑ c : γ, ∑ b : β, ∑ d : δ, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Every LHV correlation scores at most `classicalBound G`. -/
theorem gameScore_lhv_le_classicalBound {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) {P : Correlation X Y A B} (hP : IsLHVCorrelation P) :
    gameScore G P ≤ classicalBound G := by
  classical
  rcases hP with ⟨k, p, pA, pB, hp, hsum, hpA, hsumA, hpB, hsumB, hprob⟩
  have hid (i : Fin k) :
      (∑ x : X, ∑ y : Y, G.pi x y * ∑ a : A, ∑ b : B,
        (if G.win x y a b then pA i x a * pB i y b else 0)) ≤ classicalBound G := by
    let wA : (X → A) → ℝ := fun f ↦ ∏ x : X, pA i x (f x)
    let wB : (Y → B) → ℝ := fun g ↦ ∏ y : Y, pB i y (g y)
    have hA_one (x₀ : X) (a : A) :
        (∑ f : X → A, if f x₀ = a then wA f else 0) = pA i x₀ a := by
      have hF : (∏ x : X, ∑ a' : A, (if x = x₀ then (if a' = a then pA i x a' else 0)
          else pA i x a')) =
          ∑ f : X → A, ∏ x : X, (if x = x₀ then (if f x = a then pA i x (f x) else 0)
            else pA i x (f x)) := by
        simpa using Fintype.prod_sum fun x a' ↦
          if x = x₀ then (if a' = a then pA i x a' else 0) else pA i x a'
      have hL : (∏ x : X, ∑ a' : A, (if x = x₀ then (if a' = a then pA i x a' else 0)
          else pA i x a')) = pA i x₀ a := by
        rw [Finset.prod_eq_single x₀]
        · simp
        · intro x _ hx; simp [hx, hsumA i x]
        · intro hx; exact absurd (Finset.mem_univ x₀) hx
      have hR : (∑ f : X → A, ∏ x : X, (if x = x₀ then (if f x = a then pA i x (f x) else 0)
          else pA i x (f x))) =
          ∑ f : X → A, if f x₀ = a then wA f else 0 := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hfx : f x₀ = a
        · simp only [hfx, ↓reduceIte]
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          by_cases hxx : x = x₀
          · subst hxx; simp [hfx]
          · simp [hxx]
        · simp only [hfx, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hfx])
      rw [← hR, ← hF, hL]
    have hB_one (y₀ : Y) (b : B) :
        (∑ g : Y → B, if g y₀ = b then wB g else 0) = pB i y₀ b := by
      have hF : (∏ y : Y, ∑ b' : B, (if y = y₀ then (if b' = b then pB i y b' else 0)
          else pB i y b')) =
          ∑ g : Y → B, ∏ y : Y, (if y = y₀ then (if g y = b then pB i y (g y) else 0)
            else pB i y (g y)) := by
        simpa using Fintype.prod_sum fun y b' ↦
          if y = y₀ then (if b' = b then pB i y b' else 0) else pB i y b'
      have hL : (∏ y : Y, ∑ b' : B, (if y = y₀ then (if b' = b then pB i y b' else 0)
          else pB i y b')) = pB i y₀ b := by
        rw [Finset.prod_eq_single y₀]
        · simp
        · intro y _ hy; simp [hy, hsumB i y]
        · intro hy; exact absurd (Finset.mem_univ y₀) hy
      have hR : (∑ g : Y → B, ∏ y : Y, (if y = y₀ then (if g y = b then pB i y (g y) else 0)
          else pB i y (g y))) =
          ∑ g : Y → B, if g y₀ = b then wB g else 0 := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        by_cases hgy : g y₀ = b
        · simp only [hgy, ↓reduceIte]
          refine Finset.prod_congr rfl fun y _ ↦ ?_
          by_cases hyy : y = y₀
          · subst hyy; simp [hgy]
          · simp [hyy]
        · simp only [hgy, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ y₀) (by simp [hgy])
      rw [← hR, ← hF, hL]
    have hxy (x : X) (y : Y) :
        G.pi x y * ∑ a : A, ∑ b : B, (if G.win x y a b then pA i x a * pB i y b else 0) =
          ∑ f : X → A, ∑ g : Y → B,
            wA f * wB g * (if G.win x y (f x) (g y) then G.pi x y else 0) := by
      have hterm (f : X → A) (g : Y → B) :
          wA f * wB g * (if G.win x y (f x) (g y) then G.pi x y else 0) =
            ∑ a : A, ∑ b : B, G.pi x y *
              (if G.win x y a b then
                (if f x = a then wA f else 0) * (if g y = b then wB g else 0) else 0) := by
        rw [Finset.sum_eq_single (f x)]
        · rw [Finset.sum_eq_single (g y)]
          · simp only [↓reduceIte]; split_ifs <;> ring
          · intro b _ hb; simp [hb.symm]
          · intro hb; exact absurd (Finset.mem_univ (g y)) hb
        · intro a _ ha
          exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
        · intro ha; exact absurd (Finset.mem_univ (f x)) ha
      calc G.pi x y * ∑ a : A, ∑ b : B, (if G.win x y a b then pA i x a * pB i y b else 0)
          = ∑ a : A, ∑ b : B, G.pi x y * (if G.win x y a b then
              (∑ f : X → A, if f x = a then wA f else 0) *
              (∑ g : Y → B, if g y = b then wB g else 0) else 0) := by
            simp_rw [hA_one, hB_one, Finset.mul_sum]
        _ = ∑ a : A, ∑ b : B, ∑ f : X → A, ∑ g : Y → B, G.pi x y *
              (if G.win x y a b then
                (if f x = a then wA f else 0) * (if g y = b then wB g else 0) else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases hw : G.win x y a b
            · simp only [hw, ↓reduceIte]
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            · simp [hw]
        _ = ∑ f : X → A, ∑ g : Y → B, ∑ a : A, ∑ b : B, G.pi x y *
              (if G.win x y a b then
                (if f x = a then wA f else 0) * (if g y = b then wB g else 0) else 0) :=
            (sum4_swap _).symm
        _ = ∑ f : X → A, ∑ g : Y → B,
              wA f * wB g * (if G.win x y (f x) (g y) then G.pi x y else 0) := by
            refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
            exact (hterm f g).symm
    have hprod_id :
        (∑ x : X, ∑ y : Y, G.pi x y * ∑ a : A, ∑ b : B,
          (if G.win x y a b then pA i x a * pB i y b else 0)) =
        ∑ f : X → A, ∑ g : Y → B, wA f * wB g * detScore G f g := by
      simp_rw [hxy]
      rw [sum4_swap]
      refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
      simp [detScore, Finset.mul_sum]
    have hsum_f : (∑ f : X → A, wA f) = 1 := by
      rw [← Fintype.prod_sum (fun x a ↦ pA i x a)]
      exact Finset.prod_eq_one fun x _ ↦ hsumA i x
    have hsum_g : (∑ g : Y → B, wB g) = 1 := by
      rw [← Fintype.prod_sum (fun y b ↦ pB i y b)]
      exact Finset.prod_eq_one fun y _ ↦ hsumB i y
    rw [hprod_id]
    calc ∑ f : X → A, ∑ g : Y → B, wA f * wB g * detScore G f g
        ≤ ∑ f : X → A, ∑ g : Y → B, wA f * wB g * classicalBound G := by
          refine Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun g _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (detScore_le_classicalBound G f g)
            (mul_nonneg (Finset.prod_nonneg fun x _ ↦ hpA i x (f x))
              (Finset.prod_nonneg fun y _ ↦ hpB i y (g y)))
      _ = classicalBound G := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_g, mul_one, hsum_f, one_mul]
  calc gameScore G P
      = ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B, ∑ i : Fin k,
          p i * (G.pi x y * (if G.win x y a b then pA i x a * pB i y b else 0)) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hw : G.win x y a b
        · simp only [hw, ↓reduceIte]
          rw [hprob x y a b, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        · simp [hw]
    _ = ∑ x : X, ∑ y : Y, ∑ i : Fin k, ∑ a : A, ∑ b : B,
          p i * (G.pi x y * (if G.win x y a b then pA i x a * pB i y b else 0)) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        trans ∑ a : A, ∑ i : Fin k, ∑ b : B,
          p i * (G.pi x y * (if G.win x y a b then pA i x a * pB i y b else 0))
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        exact Finset.sum_comm
    _ = ∑ i : Fin k, p i * ∑ x : X, ∑ y : Y, G.pi x y * ∑ a : A, ∑ b : B,
          (if G.win x y a b then pA i x a * pB i y b else 0) := by
        trans ∑ i : Fin k, ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B,
          p i * (G.pi x y * (if G.win x y a b then pA i x a * pB i y b else 0))
        · trans ∑ x : X, ∑ i : Fin k, ∑ y : Y, ∑ a : A, ∑ b : B,
            p i * (G.pi x y * (if G.win x y a b then pA i x a * pB i y b else 0))
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          exact Finset.sum_comm
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [← Finset.mul_sum]
    _ ≤ ∑ i : Fin k, p i * classicalBound G :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hid i) (hp i)
    _ = classicalBound G := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The quantum bound `ω_q(G)` is the supremum of `gameScore G P` over all quantum-realizable
correlations `P`. -/
noncomputable def quantumBound {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : NonLocalGame X Y A B) : ℝ :=
  sSup { s : ℝ | ∃ P : Correlation X Y A B, IsQuantumCorrelation P ∧ gameScore G P = s }

/-- Every quantum-realizable correlation scores at most `quantumBound G`. -/
theorem gameScore_le_quantumBound {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : NonLocalGame X Y A B) {P : Correlation X Y A B}
    (hP : IsQuantumCorrelation P) : gameScore G P ≤ quantumBound G := by
  refine le_csSup ⟨1, ?_⟩ ⟨P, hP, rfl⟩
  rintro s ⟨Q, _, rfl⟩
  exact gameScore_le_one G Q

/-- Every deterministic strategy achieves at most `quantumBound G`, so `ω_c(G) ≤ ω_q(G)`. -/
theorem classicalBound_le_quantumBound {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (G : NonLocalGame X Y A B) :
    classicalBound G ≤ quantumBound G := by
  classical
  rw [classicalBound_le_iff]
  intro f g
  rw [← gameScore_deterministic G f g]
  exact gameScore_le_quantumBound G (isQuantumCorrelation_deterministic f g)

/-- Characterization of `quantumBound G ≤ c` when question/answer sets are nonempty. -/
theorem quantumBound_le_iff {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : NonLocalGame X Y A B) {c : ℝ} :
    quantumBound G ≤ c ↔ ∀ P : Correlation X Y A B, IsQuantumCorrelation P → gameScore G P ≤ c := by
  classical
  have hne : { s : ℝ | ∃ P : Correlation X Y A B, IsQuantumCorrelation P ∧
      gameScore G P = s }.Nonempty := by
    let a0 : A := Classical.arbitrary A
    let b0 : B := Classical.arbitrary B
    exact ⟨_, deterministicCorrelation (fun _ ↦ a0) (fun _ ↦ b0),
      isQuantumCorrelation_deterministic _ _, rfl⟩
  refine ⟨fun h P hP ↦ (gameScore_le_quantumBound G hP).trans h, fun h ↦ csSup_le hne ?_⟩
  rintro s ⟨P, hP, rfl⟩
  exact h P hP

/-- A correlation `P` *violates* game `G` if its score strictly exceeds the classical bound. -/
@[expose] def ViolatesGame {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) (P : Correlation X Y A B) : Prop :=
  classicalBound G < gameScore G P

/-- A bipartite quantum state `ρ` *violates* game `G` if there exist local POVMs producing a
correlation that violates `G`. -/
@[expose] def StateViolatesGame {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B)
    {dA dB : ℕ} (ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop :=
  ∃ (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B),
    ViolatesGame G (quantumCorrelation ρ hρ M N)

/-- Any correlation generated by local measurements on a separable state admits an LHV model. -/
theorem quantumCorrelation_isSeparable_isLHVCorrelation {X Y A B : Type*} [Fintype A] [Fintype B]
    {dA dB : ℕ} {ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hsep : IsSeparable ρ) (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B) :
    IsLHVCorrelation (quantumCorrelation ρ hρ M N) := by
  rcases hsep with ⟨k, p, ρA, ρB, hp, hsum, hA, hB, hEq⟩
  let pA : Fin k → X → A → ℝ := fun i x a ↦ (CStarMatrix.trace (ρA i * M x a)).re
  let pB : Fin k → Y → B → ℝ := fun i y b ↦ (CStarMatrix.trace (ρB i * N y b)).re
  have hpA_nn : ∀ i x a, 0 ≤ pA i x a := fun i x a ↦
    (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg (hA i).nonneg ((M x).nonneg a))).1
  have hpB_nn : ∀ i y b, 0 ≤ pB i y b := fun i y b ↦
    (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg (hB i).nonneg ((N y).nonneg b))).1
  have hreA : ∀ i x a, (pA i x a : ℂ) = CStarMatrix.trace (ρA i * M x a) := fun i x a ↦
    Complex.ext rfl
      (by simp [(Complex.nonneg_iff.mp
        (CStarMatrix.trace_mul_nonneg (hA i).nonneg ((M x).nonneg a))).2])
  have hreB : ∀ i y b, (pB i y b : ℂ) = CStarMatrix.trace (ρB i * N y b) := fun i y b ↦
    Complex.ext rfl
      (by simp [(Complex.nonneg_iff.mp
        (CStarMatrix.trace_mul_nonneg (hB i).nonneg ((N y).nonneg b))).2])
  have hsumA : ∀ i x, ∑ a : A, pA i x a = 1 := fun i x ↦ by
    apply Complex.ofReal_inj.mp
    push_cast
    simp_rw [hreA, ← CStarMatrix.trace_sum, ← Finset.mul_sum, (M x).sum_eq_one, mul_one,
      (hA i).trace_eq_one]
  have hsumB : ∀ i y, ∑ b : B, pB i y b = 1 := fun i y ↦ by
    apply Complex.ofReal_inj.mp
    push_cast
    simp_rw [hreB, ← CStarMatrix.trace_sum, ← Finset.mul_sum, (N y).sum_eq_one, mul_one,
      (hB i).trace_eq_one]
  refine ⟨k, p, pA, pB, hp, hsum, hpA_nn, hsumA, hpB_nn, hsumB, ?_⟩
  intro x y a b
  have htrC : CStarMatrix.trace (ρ * kron (M x a) (N y b)) =
      ∑ i : Fin k, ((p i * pA i x a * pB i y b : ℝ) : ℂ) := by
    rw [hEq, Finset.sum_mul, CStarMatrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [CStarMatrix.smul_mul, CStarMatrix.trace_smul, smul_eq_mul, kron_mul_kron, trace_kron,
      ← hreA, ← hreB]
    push_cast; ring
  have hre_eq := congrArg Complex.re htrC
  simpa only [quantumCorrelation, Complex.re_sum, Complex.ofReal_re] using hre_eq

/-- **Non-locality implies entanglement**: if a bipartite quantum state `ρ` exhibits non-locality by
violating any non-local game `G` under local measurements, then `ρ` is entangled. -/
theorem nonlocality_implies_entanglement {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : NonLocalGame X Y A B) {dA dB : ℕ}
    {ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hviol : StateViolatesGame G ρ) : IsEntangled ρ := by
  rcases hviol with ⟨hρ, M, N, hscore⟩
  refine ⟨hρ, fun hsep ↦ ?_⟩
  have hle := gameScore_lhv_le_classicalBound G
    (quantumCorrelation_isSeparable_isLHVCorrelation hsep hρ M N)
  exact not_lt_of_ge hle hscore

/-- Definitional unfolding of `IsPureState`. -/
theorem isPureState_def {n : Type*} [Fintype n] (ρ : CStarMatrix n n ℂ) :
    IsPureState ρ = (CStarMatrix.IsDensityMatrix ρ ∧ ρ * ρ = ρ) := by rfl

/-- Definitional unfolding of `IsMixedState`. -/
theorem isMixedState_def {n : Type*} [Fintype n] (ρ : CStarMatrix n n ℂ) :
    IsMixedState ρ = (CStarMatrix.IsDensityMatrix ρ ∧ ρ * ρ ≠ ρ) := by rfl

/-- Characterization of `IsProjectiveObservable`. -/
theorem isProjectiveObservable_iff {n Ω : Type*} [Fintype n] [Fintype Ω] [DecidableEq n]
    (A : QuantumObservable n Ω) :
    IsProjectiveObservable A ↔ (∀ x, A x * A x = A x) ∧ ∀ x y, x ≠ y → A x * A y = 0 := by
  exact Iff.rfl

/-- Entrywise evaluation of `deterministicCorrelation`. -/
@[simp] theorem deterministicCorrelation_prob {X Y A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B) (x : X) (y : Y) (a : A) (b : B) :
    (deterministicCorrelation f g).prob x y a b = if a = f x ∧ b = g y then 1 else 0 := by rfl

/-- Entrywise evaluation of `quantumCorrelation`. -/
@[simp] theorem quantumCorrelation_prob {X Y A B : Type*} [Fintype A] [Fintype B] {dA dB : ℕ}
    (ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B)
    (x : X) (y : Y) (a : A) (b : B) :
    (quantumCorrelation ρ hρ M N).prob x y a b =
      (CStarMatrix.trace (ρ * kron (M x a) (N y b))).re := by rfl

/-- Definitional unfolding of `gameScore`. -/
theorem gameScore_def {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) (P : Correlation X Y A B) :
    gameScore G P =
      ∑ x : X, ∑ y : Y, G.pi x y * ∑ a : A, ∑ b : B, if G.win x y a b then P.prob x y a b else 0 :=
  by rfl

/-- Definitional unfolding of `detScore`. -/
theorem detScore_def {X Y A B : Type*} [Fintype X] [Fintype Y]
    (G : NonLocalGame X Y A B) (f : X → A) (g : Y → B) :
    detScore G f g = ∑ x : X, ∑ y : Y, if G.win x y (f x) (g y) then G.pi x y else 0 := by rfl

/-- Definitional unfolding of `ViolatesGame`. -/
theorem violatesGame_def {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) (P : Correlation X Y A B) :
    ViolatesGame G P = (classicalBound G < gameScore G P) := by rfl

/-- Characterization of `ViolatesGame`. -/
theorem violatesGame_iff {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) (P : Correlation X Y A B) :
    ViolatesGame G P ↔ classicalBound G < gameScore G P := by
  rw [violatesGame_def G P]

/-- Definitional unfolding of `StateViolatesGame`. -/
theorem stateViolatesGame_def {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) {dA dB : ℕ}
    (ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    StateViolatesGame G ρ =
      (∃ (hρ : CStarMatrix.IsDensityMatrix ρ)
        (M : X → QuantumObservable (Fin dA) A) (N : Y → QuantumObservable (Fin dB) B),
        ViolatesGame G (quantumCorrelation ρ hρ M N)) := by rfl

/-- For a density matrix `ρ`, `ρ - ρ * ρ` is positive semidefinite. -/
theorem sub_mul_self_nonneg_of_isDensityMatrix {n : Type*} [Fintype n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) : 0 ≤ ρ - ρ * ρ := by
  classical
  let A : Matrix n n ℂ := CStarMatrix.ofMatrix.symm ρ
  have hpsd : A.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp hρ.nonneg
  have heig_nn : ∀ i : n, 0 ≤ hpsd.1.eigenvalues i := fun i ↦ hpsd.eigenvalues_nonneg i
  have htrA : A.trace = 1 := by
    simpa [A, CStarMatrix.trace_def] using hρ.trace_eq_one
  have hsum_eig : ∑ i : n, hpsd.1.eigenvalues i = 1 := by
    have htr := hpsd.1.trace_eq_sum_eigenvalues
    rw [htrA] at htr
    have hsumC : ((∑ i : n, hpsd.1.eigenvalues i : ℝ) : ℂ) = 1 := by
      push_cast; exact htr.symm
    exact Complex.ofReal_inj.mp hsumC
  have heig_le_one : ∀ i : n, hpsd.1.eigenvalues i ≤ 1 := fun i ↦ by
    calc hpsd.1.eigenvalues i
        ≤ ∑ j : n, hpsd.1.eigenvalues j :=
          Finset.single_le_sum (fun j _ ↦ heig_nn j) (Finset.mem_univ i)
      _ = 1 := hsum_eig
  have hspec : A = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hpsd.1.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hpsd.1.eigenvalues)) := hpsd.1.spectral_theorem
  have hspec2 : A * A = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hpsd.1.eigenvectorUnitary
      (Matrix.diagonal (fun i ↦
        ((hpsd.1.eigenvalues i * hpsd.1.eigenvalues i : ℝ) : ℂ))) := by
    conv_lhs => rw [hspec]
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    congr 1; ext i j
    simp only [Matrix.diagonal_apply, Function.comp_apply]
    split_ifs <;> simp [← Complex.ofReal_mul]
  let d : n → ℂ := fun i ↦
    ((hpsd.1.eigenvalues i - hpsd.1.eigenvalues i * hpsd.1.eigenvalues i : ℝ) : ℂ)
  have hd_nn : ∀ i : n, 0 ≤ d i := fun i ↦ by
    dsimp only [d]
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (mul_le_of_le_one_right (heig_nn i)
      (heig_le_one i)), rfl⟩
  have hsub : A - A * A = (hpsd.1.eigenvectorUnitary : Matrix n n ℂ) * Matrix.diagonal d *
      (hpsd.1.eigenvectorUnitary : Matrix n n ℂ).conjTranspose := by
    have hconj : A - A * A = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hpsd.1.eigenvectorUnitary
        (Matrix.diagonal d) := by
      rw [hspec2]
      conv_lhs => arg 1; rw [hspec]
      rw [← map_sub]
      congr 1; ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Function.comp_apply, d]
      split_ifs <;> simp [Complex.ofReal_sub, Complex.ofReal_mul]
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hconj
  have hdiff_psd : (A - A * A).PosSemidef := by
    rw [hsub]
    exact (Matrix.posSemidef_diagonal_iff.mpr hd_nn).mul_mul_conjTranspose_same _
  rw [CStarMatrix.nonneg_iff_posSemidef]
  have hsymm : CStarMatrix.ofMatrix.symm (ρ - ρ * ρ) = A - A * A := by
    rw [← CStarMatrix.ofMatrix_symm_mul]
    rfl
  rwa [hsymm]

/-- For a density matrix `ρ`, `ρ * ρ = ρ` if and only if `Tr(ρ * ρ) = 1`. -/
theorem trace_mul_self_eq_one_iff_mul_self_eq {n : Type*} [Fintype n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.trace (ρ * ρ) = 1 ↔ ρ * ρ = ρ := by
  constructor
  · intro htr
    have hdiff_psd : (CStarMatrix.ofMatrix.symm (ρ - ρ * ρ)).PosSemidef :=
      CStarMatrix.nonneg_iff_posSemidef.mp (sub_mul_self_nonneg_of_isDensityMatrix hρ)
    have htr0 : (CStarMatrix.ofMatrix.symm (ρ - ρ * ρ)).trace = 0 := by
      rw [← CStarMatrix.trace_def, CStarMatrix.trace_sub, hρ.trace_eq_one, htr, sub_self]
    have h0 := (Matrix.PosSemidef.trace_eq_zero_iff hdiff_psd).mp htr0
    have hdiff0 : ρ - ρ * ρ = 0 := by
      ext i j; exact congrFun (congrFun h0 i) j
    exact (sub_eq_zero.mp hdiff0).symm
  · intro hmul
    rw [hmul, hρ.trace_eq_one]

/-- A density matrix `ρ` is pure if and only if `Tr(ρ * ρ) = 1`. -/
theorem isPureState_iff_trace_sq_eq_one {n : Type*} [Fintype n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    IsPureState ρ ↔ CStarMatrix.trace (ρ * ρ) = 1 :=
  ⟨fun h ↦ (trace_mul_self_eq_one_iff_mul_self_eq hρ).mpr h.2,
    fun h ↦ ⟨hρ, (trace_mul_self_eq_one_iff_mul_self_eq hρ).mp h⟩⟩

/-- For any density matrix `ρ`, `(Tr(ρ * ρ)).re ≤ 1` with zero imaginary part. -/
theorem trace_mul_self_re_le_one {n : Type*} [Fintype n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    (CStarMatrix.trace (ρ * ρ)).re ≤ 1 ∧ (CStarMatrix.trace (ρ * ρ)).im = 0 := by
  classical
  have htr_nn : 0 ≤ CStarMatrix.trace (ρ - ρ * ρ) := by
    have h := CStarMatrix.trace_mul_nonneg (zero_le_one : (0 : CStarMatrix n n ℂ) ≤ 1)
      (sub_mul_self_nonneg_of_isDensityMatrix hρ)
    rwa [one_mul] at h
  rw [CStarMatrix.trace_sub, hρ.trace_eq_one] at htr_nn
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp htr_nn
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hre him
  exact ⟨by linarith, by linarith⟩

/-- A density matrix `ρ` is mixed if and only if `(Tr(ρ * ρ)).re < 1`. -/
theorem isMixedState_iff_trace_sq_lt_one {n : Type*} [Fintype n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    IsMixedState ρ ↔ (CStarMatrix.trace (ρ * ρ)).re < 1 := by
  obtain ⟨hle, him⟩ := trace_mul_self_re_le_one hρ
  constructor
  · intro ⟨_, hne⟩
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    exact (trace_mul_self_eq_one_iff_mul_self_eq hρ).mp (Complex.ext heq him)
  · intro hlt
    refine ⟨hρ, fun hmul ↦ ?_⟩
    have h1 := (trace_mul_self_eq_one_iff_mul_self_eq hρ).mpr hmul
    rw [h1] at hlt
    simp at hlt

/-- A linear Bell expression `(coeff, bound)` on bipartite correlations `P(a, b | x, y)`. -/
structure BellExpression (X Y A B : Type*) where
  /-- Linear weights `c(x, y, a, b)` on outcome probabilities. -/
  coeff : X → Y → A → B → ℝ
  /-- Classical local hidden-variable threshold. -/
  bound : ℝ

/-- Linear evaluation `∑ x y a b, c(x, y, a, b) * P(a, b | x, y)` of a Bell expression on `P`. -/
@[expose] def bellEval {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (I : BellExpression X Y A B) (P : Correlation X Y A B) : ℝ :=
  ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B, I.coeff x y a b * P.prob x y a b

/-- Definitional unfolding of `bellEval`. -/
theorem bellEval_def {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (I : BellExpression X Y A B) (P : Correlation X Y A B) :
    bellEval I P = ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B, I.coeff x y a b * P.prob x y a b := by rfl

/-- A `BellExpression` is a valid *Bell inequality* when every LHV correlation satisfies
`bellEval I P ≤ I.bound`. -/
@[expose] def IsBellInequality {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (I : BellExpression X Y A B) : Prop :=
  ∀ P : Correlation X Y A B, IsLHVCorrelation P → bellEval I P ≤ I.bound

/-- Unfolding characterization of `IsBellInequality`. -/
theorem isBellInequality_iff {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (I : BellExpression X Y A B) :
    IsBellInequality I ↔
      ∀ P : Correlation X Y A B, IsLHVCorrelation P → bellEval I P ≤ I.bound :=
  by rfl

/-- Canonical Bell expression induced by a 2-player non-local game `G` and its classical bound. -/
@[expose] noncomputable def NonLocalGame.toBellExpression {X Y A B : Type*} [Fintype X]
    [Fintype Y] (G : NonLocalGame X Y A B) : BellExpression X Y A B where
  coeff x y a b := if G.win x y a b then G.pi x y else 0
  bound := classicalBound G

/-- Coefficient of `G.toBellExpression`. -/
@[simp] theorem NonLocalGame.toBellExpression_coeff {X Y A B : Type*} [Fintype X] [Fintype Y]
    (G : NonLocalGame X Y A B) (x : X) (y : Y) (a : A) (b : B) :
    G.toBellExpression.coeff x y a b = if G.win x y a b then G.pi x y else 0 := by rfl

/-- Threshold bound of `G.toBellExpression`. -/
@[simp] theorem NonLocalGame.toBellExpression_bound {X Y A B : Type*} [Fintype X] [Fintype Y]
    (G : NonLocalGame X Y A B) :
    G.toBellExpression.bound = classicalBound G := by rfl

/-- Evaluating `G.toBellExpression` on `P` equals `gameScore G P`. -/
theorem bellEval_toBellExpression {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B]
    (G : NonLocalGame X Y A B) (P : Correlation X Y A B) :
    bellEval G.toBellExpression P = gameScore G P := by
  rw [bellEval_def G.toBellExpression P, gameScore_def G P]
  simp only [NonLocalGame.toBellExpression]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> ring

/-- Every 2-player non-local game yields a valid Bell inequality bounded by `classicalBound G`. -/
theorem isBellInequality_toBellExpression {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : NonLocalGame X Y A B) :
    IsBellInequality G.toBellExpression := fun P hP ↦ by
  rw [bellEval_toBellExpression]
  exact gameScore_lhv_le_classicalBound G hP

/-- **Bell inequality violation implies entanglement**: if local measurements on `ρ` produce a
correlation strictly exceeding `I.bound` for a valid Bell inequality `I`, then `ρ` is entangled. -/
theorem bellViolation_implies_entanglement {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] {I : BellExpression X Y A B} (hI : IsBellInequality I)
    {dA dB : ℕ} {ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) (M : X → QuantumObservable (Fin dA) A)
    (N : Y → QuantumObservable (Fin dB) B)
    (hviol : I.bound < bellEval I (quantumCorrelation ρ hρ M N)) : IsEntangled ρ :=
  ⟨hρ, fun hsep ↦ not_lt_of_ge
    (hI _ (quantumCorrelation_isSeparable_isLHVCorrelation hsep hρ M N)) hviol⟩

end NonLocalGames

end Papers.arxiv_2505_13537
