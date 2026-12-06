module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Handler
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Program
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.ProgramSemantics
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
public import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Quantum Polynomial-Time Algorithms and Quantum State Ensembles

This module defines the concrete quantum polynomial-time (QPT) computation model used throughout
the formalization of Morimae, Shirakawa, and Yamakawa (`arXiv:2506.19542`), built directly on
`Cslib.Quantum.DeviceState`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.PhaseGateCode`,
and `Cslib.Probability.IsOraclePPTOn`.

## Main definitions

* `QuantumState`: a density matrix on `q` qubits (`Cslib.Quantum.IsDensityMatrix`).
* `QuantumState.zero`, `QuantumState.basis`, `QuantumState.ofBits`, `QuantumState.tensor`,
  `QuantumState.embedPrefix`, `QuantumState.traceSuffix`, `QuantumState.traceDist`.
* `ClassicalQPT`: uniform QPT algorithm with classical input and classical output.
* `QuantumOutputQPT`: uniform QPT algorithm with classical input and quantum state output.
* `QuantumInputQPT`: uniform QPT algorithm with classical and quantum input and classical output.
* `NonUniformQPT`: non-uniform QPT algorithm with polynomial-size quantum advice.
* `ClassicalQuantumIndistinguishable`, `QuantumIndistinguishable`,
  `NonUniformQuantumIndistinguishable`: computational indistinguishability notions.

## Main results

* `ClassicalQPT.ofPPT`: every classical PPT algorithm embeds into `ClassicalQPT`.
* `runWith_resetRange_eq_zeroDevice`: measuring and conditionally flipping every qubit resets any
  register to `|0^m⟩⟨0^m|`.
* `isOraclePPTOn_shiftProgram`: wire-shifting preserves strict oracle polynomial time.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-! ### Quantum States and Register Operations -/

/-- A quantum state on `q` qubits, represented by its density matrix. -/
@[ext]
structure QuantumState (q : ℕ) where
  /-- The underlying `2^q × 2^q` complex density matrix. -/
  density : Matrix (Fin q → Bool) (Fin q → Bool) ℂ
  /-- Positive semidefiniteness and unit trace. -/
  isDensityMatrix : IsDensityMatrix density

namespace QuantumState

/-- The computational basis state `|x⟩⟨x|` on `q` qubits. -/
noncomputable def basis {q : ℕ} (x : Fin q → Bool) : QuantumState q where
  density := pureState (ket x)
  isDensityMatrix := isDensityMatrix_pureState (norm_ket x)

/-- The all-zero state `|0^q⟩⟨0^q|` on `q` qubits. -/
noncomputable def zero (q : ℕ) : QuantumState q :=
  basis (fun _ => false)

/-- Encode a classical bit string as a computational basis state on `w.length` qubits. -/
noncomputable def ofBits (w : List Bool) : QuantumState w.length :=
  basis (fun i => w[i])

/-- Split an assignment on `q₁ + q₂` qubits into its left `q₁` and right `q₂` parts. -/
@[expose] def splitAdd (q₁ q₂ : ℕ) :
    (Fin (q₁ + q₂) → Bool) ≃ (Fin q₁ → Bool) × (Fin q₂ → Bool) where
  toFun x := (fun i => x (Fin.castAdd q₂ i), fun j => x (Fin.natAdd q₁ j))
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  right_inv p := by
    ext i <;> simp

/-- Split an assignment on `m` qubits (`q ≤ m`) into its prefix `q` and suffix `m - q` parts. -/
@[expose] def splitPrefix {q m : ℕ} (h : q ≤ m) :
    (Fin m → Bool) ≃ (Fin q → Bool) × (Fin (m - q) → Bool) where
  toFun x := (fun i => x (Fin.castLE h i), fun j => x ⟨q + j.val, by omega⟩)
  invFun p k :=
    if hk : k.val < q then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - q, by omega⟩
  left_inv x := by
    funext k
    by_cases hk : k.val < q
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)
  right_inv p := by
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (q + i.val < q) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left q i.val))

/-- Forward evaluation of `splitAdd`. -/
theorem splitAdd_apply (q₁ q₂ : ℕ) (x : Fin (q₁ + q₂) → Bool) :
    splitAdd q₁ q₂ x = (fun i => x (Fin.castAdd q₂ i), fun j => x (Fin.natAdd q₁ j)) := rfl

/-- First projection of `splitAdd`: the left `q₁` wires. -/
theorem splitAdd_fst (q₁ q₂ : ℕ) (x : Fin (q₁ + q₂) → Bool) :
    (splitAdd q₁ q₂ x).1 = fun i => x (Fin.castAdd q₂ i) := rfl

/-- Second projection of `splitAdd`: the right `q₂` wires. -/
theorem splitAdd_snd (q₁ q₂ : ℕ) (x : Fin (q₁ + q₂) → Bool) :
    (splitAdd q₁ q₂ x).2 = fun j => x (Fin.natAdd q₁ j) := rfl

/-- Inverse evaluation of `splitAdd`. -/
theorem splitAdd_symm_apply (q₁ q₂ : ℕ) (p : (Fin q₁ → Bool) × (Fin q₂ → Bool)) :
    (splitAdd q₁ q₂).symm p = Fin.addCases p.1 p.2 := rfl

/-- Forward evaluation of `splitPrefix`. -/
theorem splitPrefix_apply {q m : ℕ} (h : q ≤ m) (x : Fin m → Bool) :
    splitPrefix h x = (fun i => x (Fin.castLE h i), fun j => x ⟨q + j.val, by omega⟩) := rfl

/-- First projection of `splitPrefix`: the prefix `q` wires. -/
theorem splitPrefix_fst {q m : ℕ} (h : q ≤ m) (x : Fin m → Bool) :
    (splitPrefix h x).1 = fun i => x (Fin.castLE h i) := rfl

/-- Second projection of `splitPrefix`: the suffix `m - q` wires. -/
theorem splitPrefix_snd {q m : ℕ} (h : q ≤ m) (x : Fin m → Bool) :
    (splitPrefix h x).2 = fun j => x ⟨q + j.val, by omega⟩ := rfl

/-- Inverse evaluation of `splitPrefix` on wire `k`. -/
theorem splitPrefix_symm_apply {q m : ℕ} (h : q ≤ m)
    (p : (Fin q → Bool) × (Fin (m - q) → Bool)) (k : Fin m) :
    (splitPrefix h).symm p k =
      if hk : k.val < q then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - q, by omega⟩ := rfl

private theorem posSemidef_reindex {ι κ : Type*}
    (e : ι ≃ κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (Matrix.reindex e e ρ).PosSemidef := by
  simpa only [Matrix.reindex_apply] using hρ.submatrix e.symm

private theorem trace_reindex_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) :
    (Matrix.reindex e e ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => ρ i i)

private theorem isDensityMatrix_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Matrix.reindex e e ρ) where
  posSemidef := posSemidef_reindex e hρ.posSemidef
  trace_eq_one := by
    rw [trace_reindex_eq, hρ.trace_eq_one]

private theorem isDensityMatrix_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (ρ ⊗ₖ σ) where
  posSemidef := hρ.posSemidef.kronecker hσ.posSemidef
  trace_eq_one := by
    rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]

/-- Tensor product `ρ₁ ⊗ ρ₂` of a `q₁`-qubit state and a `q₂`-qubit state. -/
noncomputable def tensor {q₁ q₂ : ℕ} (ρ₁ : QuantumState q₁) (ρ₂ : QuantumState q₂) :
    QuantumState (q₁ + q₂) where
  density := Matrix.reindex (splitAdd q₁ q₂).symm (splitAdd q₁ q₂).symm (ρ₁.density ⊗ₖ ρ₂.density)
  isDensityMatrix :=
    isDensityMatrix_reindex (splitAdd q₁ q₂).symm
      (isDensityMatrix_kronecker ρ₁.isDensityMatrix ρ₂.isDensityMatrix)

/-- Reindex a `q`-qubit state along a proof `h : q = q'`. -/
@[expose] noncomputable def cast {q q' : ℕ} (h : q = q') (ρ : QuantumState q) : QuantumState q' :=
  h ▸ ρ

@[simp] theorem cast_rfl {q : ℕ} (ρ : QuantumState q) : ρ.cast rfl = ρ := rfl

/-- Embed a `q`-qubit state into `m` qubits (`q ≤ m`) by appending `|0^(m - q)⟩⟨0^(m - q)|`. -/
noncomputable def embedPrefix {q m : ℕ} (h : q ≤ m) (ρ : QuantumState q) : QuantumState m where
  density :=
    Matrix.reindex (splitPrefix h).symm (splitPrefix h).symm (ρ.density ⊗ₖ (zero (m - q)).density)
  isDensityMatrix :=
    isDensityMatrix_reindex (splitPrefix h).symm
      (isDensityMatrix_kronecker ρ.isDensityMatrix (zero (m - q)).isDensityMatrix)

/-- Entry formula for `embedPrefix` on zero-state `zero q`. -/
theorem embedPrefix_zero {q m : ℕ} (h : q ≤ m) :
    (zero q).embedPrefix h = zero m := by
  ext x y
  simp only [embedPrefix, zero, basis, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pureState_apply, ket_apply,
    splitPrefix, Equiv.coe_fn_mk]
  have hiff (z : Fin m → Bool) :
      ((fun i : Fin q => z (Fin.castLE h i)) = (fun _ => false) ∧
        (fun j : Fin (m - q) => z ⟨q + j.val, by omega⟩) = (fun _ => false)) ↔
      z = fun _ => false := by
    constructor
    · rintro ⟨h1, h2⟩
      funext k
      by_cases hk : k.val < q
      · exact congrFun h1 ⟨k.val, hk⟩
      · have := congrFun h2 ⟨k.val - q, by omega⟩
        simpa [show q + (k.val - q) = k.val by omega] using this
    · intro hz
      subst hz
      exact ⟨rfl, rfl⟩
  by_cases hx : x = fun _ => false <;> by_cases hy : y = fun _ => false
  · simp [hx, hy]
  · have hy' : ¬ ((fun i : Fin q => y (Fin.castLE h i)) = (fun _ => false) ∧
        (fun j : Fin (m - q) => y ⟨q + j.val, by omega⟩) = (fun _ => false)) :=
      fun hc => hy ((hiff y).mp hc)
    by_cases hy1 : (fun i : Fin q => y (Fin.castLE h i)) = fun _ => false
    · have hy2 : (fun j : Fin (m - q) => y ⟨q + j.val, by omega⟩) ≠ fun _ => false :=
        fun h2 => hy' ⟨hy1, h2⟩
      simp [hy, hy2]
    · simp [hy, hy1]
  · have hx' : ¬ ((fun i : Fin q => x (Fin.castLE h i)) = (fun _ => false) ∧
        (fun j : Fin (m - q) => x ⟨q + j.val, by omega⟩) = (fun _ => false)) :=
      fun hc => hx ((hiff x).mp hc)
    by_cases hx1 : (fun i : Fin q => x (Fin.castLE h i)) = fun _ => false
    · have hx2 : (fun j : Fin (m - q) => x ⟨q + j.val, by omega⟩) ≠ fun _ => false :=
        fun h2 => hx' ⟨hx1, h2⟩
      simp [hx, hx2]
    · simp [hx, hx1]
  · have hx' : ¬ ((fun i : Fin q => x (Fin.castLE h i)) = (fun _ => false) ∧
        (fun j : Fin (m - q) => x ⟨q + j.val, by omega⟩) = (fun _ => false)) :=
      fun hc => hx ((hiff x).mp hc)
    by_cases hx1 : (fun i : Fin q => x (Fin.castLE h i)) = fun _ => false
    · have hx2 : (fun j : Fin (m - q) => x ⟨q + j.val, by omega⟩) ≠ fun _ => false :=
        fun h2 => hx' ⟨hx1, h2⟩
      simp [hx, hx2]
    · simp [hx, hx1]

/-- Trace out the last `m - q` qubits of an `m`-qubit state (`q ≤ m`). -/
noncomputable def traceSuffix {q m : ℕ} (h : q ≤ m) (ρ : QuantumState m) : QuantumState q where
  density := partialTraceRight (Matrix.reindex (splitPrefix h) (splitPrefix h) ρ.density)
  isDensityMatrix :=
    (isDensityMatrix_reindex (splitPrefix h) ρ.isDensityMatrix).partialTraceRight

/-- Trace out the first `q` qubits of a `(q + r)`-qubit state. -/
noncomputable def traceLeft {q r : ℕ} (ρ : QuantumState (q + r)) : QuantumState r where
  density := partialTraceLeft (Matrix.reindex (splitAdd q r) (splitAdd q r) ρ.density)
  isDensityMatrix :=
    (isDensityMatrix_reindex (splitAdd q r) ρ.isDensityMatrix).partialTraceLeft

/-- Trace out the last `r` qubits of a `(q + r)`-qubit state. -/
noncomputable def traceRight {q r : ℕ} (ρ : QuantumState (q + r)) : QuantumState q where
  density := partialTraceRight (Matrix.reindex (splitAdd q r) (splitAdd q r) ρ.density)
  isDensityMatrix :=
    (isDensityMatrix_reindex (splitAdd q r) ρ.isDensityMatrix).partialTraceRight

/-- Tracing out the right factor of a tensor product recovers the left state. -/
theorem traceRight_tensor {q₁ q₂ : ℕ} (ρ₁ : QuantumState q₁) (ρ₂ : QuantumState q₂) :
    (ρ₁.tensor ρ₂).traceRight = ρ₁ := by
  ext i j
  have hsub : Matrix.reindex (splitAdd q₁ q₂) (splitAdd q₁ q₂)
      (Matrix.reindex (splitAdd q₁ q₂).symm (splitAdd q₁ q₂).symm (ρ₁.density ⊗ₖ ρ₂.density)) =
      ρ₁.density ⊗ₖ ρ₂.density := by
    ext p q
    simp [Matrix.reindex_apply]
  change partialTraceRight (Matrix.reindex (splitAdd q₁ q₂) (splitAdd q₁ q₂)
    (Matrix.reindex (splitAdd q₁ q₂).symm (splitAdd q₁ q₂).symm (ρ₁.density ⊗ₖ ρ₂.density))) i j =
    ρ₁.density i j
  rw [hsub, partialTraceRight_kronecker, ρ₂.isDensityMatrix.trace_eq_one, one_smul]

/-- Tracing out the left factor of a tensor product recovers the right state. -/
theorem traceLeft_tensor {q₁ q₂ : ℕ} (ρ₁ : QuantumState q₁) (ρ₂ : QuantumState q₂) :
    (ρ₁.tensor ρ₂).traceLeft = ρ₂ := by
  ext i j
  have hsub : Matrix.reindex (splitAdd q₁ q₂) (splitAdd q₁ q₂)
      (Matrix.reindex (splitAdd q₁ q₂).symm (splitAdd q₁ q₂).symm (ρ₁.density ⊗ₖ ρ₂.density)) =
      ρ₁.density ⊗ₖ ρ₂.density := by
    ext p q
    simp [Matrix.reindex_apply]
  change partialTraceLeft (Matrix.reindex (splitAdd q₁ q₂) (splitAdd q₁ q₂)
    (Matrix.reindex (splitAdd q₁ q₂).symm (splitAdd q₁ q₂).symm (ρ₁.density ⊗ₖ ρ₂.density))) i j =
    ρ₂.density i j
  rw [hsub, partialTraceLeft_kronecker, ρ₁.isDensityMatrix.trace_eq_one, one_smul]

/-- Tracing out appended zero ancillas recovers the original state. -/
theorem traceSuffix_embedPrefix {q m : ℕ} (h : q ≤ m) (ρ : QuantumState q) :
    (ρ.embedPrefix h).traceSuffix h = ρ := by
  ext i j
  have hsub : Matrix.reindex (splitPrefix h) (splitPrefix h)
      (Matrix.reindex (splitPrefix h).symm (splitPrefix h).symm
        (ρ.density ⊗ₖ (zero (m - q)).density)) =
      ρ.density ⊗ₖ (zero (m - q)).density := by
    ext p q
    simp [Matrix.reindex_apply]
  change partialTraceRight (Matrix.reindex (splitPrefix h) (splitPrefix h)
    (Matrix.reindex (splitPrefix h).symm (splitPrefix h).symm
      (ρ.density ⊗ₖ (zero (m - q)).density))) i j = ρ.density i j
  rw [hsub, partialTraceRight_kronecker, (zero (m - q)).isDensityMatrix.trace_eq_one, one_smul]

/-- Tensor product of a tuple of `k` quantum states on `q` qubits each. -/
noncomputable def tensorTuple {q : ℕ} : {k : ℕ} → (Fin k → QuantumState q) → QuantumState (k * q)
  | 0, _ => (zero 0).cast (by simp)
  | k + 1, f =>
    ((tensorTuple (fun i : Fin k => f i.castSucc)).tensor (f (Fin.last k))).cast
      (by simp [Nat.succ_mul])

/-- Convex mixture of a finite-indexed family of quantum states with respect to a `PMF`. -/
noncomputable def mixFintype {α : Type*} [Fintype α] {q : ℕ}
    (μ : PMF α) (f : α → QuantumState q) : QuantumState q where
  density := ∑ a : α, ((μ a).toReal : ℂ) • (f a).density
  isDensityMatrix := by
    have hsum_nn : ∑ a : α, (μ a).toReal = 1 := by
      have h1 := μ.tsum_coe
      rw [tsum_fintype] at h1
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a), ENNReal.toReal_one] at h2
      exact h2
    refine ⟨?_, ?_⟩
    · refine Matrix.posSemidef_sum Finset.univ fun a _ => ?_
      have hnn : (0 : ℂ) ≤ ((μ a).toReal : ℂ) := by
        exact_mod_cast (ENNReal.toReal_nonneg : (0 : ℝ) ≤ (μ a).toReal)
      exact (f a).isDensityMatrix.posSemidef.smul hnn
    · rw [Matrix.trace_sum]
      simp only [Matrix.trace_smul, (f _).isDensityMatrix.trace_eq_one, smul_eq_mul, mul_one]
      exact_mod_cast hsum_nn

/-- Expected density matrix of a finitely supported `PMF` over quantum states. -/
noncomputable def mixFinset {α : Type*} {q : ℕ} (s : Finset α)
    (μ : PMF α) (hs : ∀ a ∈ μ.support, a ∈ s) (f : α → QuantumState q) : QuantumState q where
  density := ∑ a ∈ s, ((μ a).toReal : ℂ) • (f a).density
  isDensityMatrix := by
    have hsum_nn : ∑ a ∈ s, (μ a).toReal = 1 := by
      have h1 := μ.tsum_coe
      rw [tsum_eq_sum (s := s) (fun a ha => by
        by_contra hne
        exact ha (hs a ((PMF.mem_support_iff μ a).mpr hne)))] at h1
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a), ENNReal.toReal_one] at h2
      exact h2
    refine ⟨?_, ?_⟩
    · refine Matrix.posSemidef_sum s fun a _ => ?_
      have hnn : (0 : ℂ) ≤ ((μ a).toReal : ℂ) := by
        exact_mod_cast (ENNReal.toReal_nonneg : (0 : ℝ) ≤ (μ a).toReal)
      exact (f a).isDensityMatrix.posSemidef.smul hnn
    · rw [Matrix.trace_sum]
      simp only [Matrix.trace_smul, (f _).isDensityMatrix.trace_eq_one, smul_eq_mul, mul_one]
      exact_mod_cast hsum_nn

/-- Predicate characterizing a POVM effect `0 ≤ E ≤ I` on `q` qubits. -/
def IsEffect {q : ℕ} (E : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- Probability of effect `E` on state `ρ`, i.e., `Re Tr(E ρ)`. -/
noncomputable def effectProb {q : ℕ} (E : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (ρ : QuantumState q) : ℝ :=
  (E * ρ.density).trace.re

/-- Trace distance between two `q`-qubit density matrices (Helstrom characterization:
`sup_{0 ≤ E ≤ I} Re Tr(E (ρ - σ))`). -/
noncomputable def traceDist {q : ℕ} (ρ σ : QuantumState q) : ℝ :=
  sSup { r : ℝ | ∃ E, IsEffect E ∧ r = effectProb E ρ - effectProb E σ }

/-- Trace of product of two PSD matrices has nonnegative real part. -/
theorem trace_mul_re_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  have h := hA.trace_mul_nonneg hB
  exact (Complex.nonneg_iff.mp h).1

/-- For any effect `0 ≤ E ≤ I` and density matrix `ρ`, `0 ≤ effectProb E ρ ≤ 1`. -/
theorem effectProb_mem_Icc {q : ℕ} {E : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hE : IsEffect E) (ρ : QuantumState q) :
    0 ≤ effectProb E ρ ∧ effectProb E ρ ≤ 1 := by
  refine ⟨trace_mul_re_nonneg hE.1 ρ.isDensityMatrix.posSemidef, ?_⟩
  have hsub := trace_mul_re_nonneg hE.2 ρ.isDensityMatrix.posSemidef
  rw [sub_mul, one_mul, Matrix.trace_sub, Complex.sub_re, ρ.isDensityMatrix.trace_eq_one,
    Complex.one_re] at hsub
  linarith [show effectProb E ρ = (E * ρ.density).trace.re from rfl]

/-- Any effect `0 ≤ E ≤ I` lower-bounds the trace distance `traceDist ρ σ`. -/
theorem le_traceDist_of_effect {q : ℕ} {E : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hE : IsEffect E) (ρ σ : QuantumState q) :
    effectProb E ρ - effectProb E σ ≤ traceDist ρ σ := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro r ⟨E', hE', rfl⟩
    have h1 := effectProb_mem_Icc hE' ρ
    have h2 := effectProb_mem_Icc hE' σ
    linarith
  · exact ⟨E, hE, rfl⟩

/-- Trace distance is nonnegative. -/
theorem traceDist_nonneg {q : ℕ} (ρ σ : QuantumState q) : 0 ≤ traceDist ρ σ := by
  have h0 : IsEffect (0 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :=
    ⟨Matrix.PosSemidef.zero, by simpa using (Matrix.PosSemidef.one (n := Fin q → Bool) (R := ℂ))⟩
  have h := le_traceDist_of_effect h0 ρ σ
  simpa [effectProb] using h

/-- Trace distance is symmetric. -/
theorem traceDist_symm {q : ℕ} (ρ σ : QuantumState q) : traceDist ρ σ = traceDist σ ρ := by
  unfold traceDist
  congr 1
  ext r
  constructor <;> rintro ⟨E, hE, rfl⟩ <;> refine ⟨1 - E, ⟨hE.2, by simpa using hE.1⟩, ?_⟩ <;>
    simp only [effectProb, sub_mul, one_mul, Matrix.trace_sub, Complex.sub_re,
      ρ.isDensityMatrix.trace_eq_one, σ.isDensityMatrix.trace_eq_one, Complex.one_re] <;> ring

/-- Entry formula for `QuantumState.basis`. -/
theorem basis_density {q : ℕ} (x : Fin q → Bool) : (basis x).density = pureState (ket x) := by rfl

/-- Entry formula for `QuantumState.zero`. -/
theorem zero_density (q : ℕ) : (zero q).density = pureState (ket (fun _ => false)) := by rfl

/-- Entry formula for `QuantumState.ofBits`. -/
theorem ofBits_density (w : List Bool) :
    (ofBits w).density = pureState (ket (fun i : Fin w.length => w[i])) := by rfl

/-- Entry formula for `QuantumState.tensor`. -/
theorem tensor_density {q₁ q₂ : ℕ} (ρ₁ : QuantumState q₁) (ρ₂ : QuantumState q₂) :
    (ρ₁.tensor ρ₂).density =
      Matrix.reindex (splitAdd q₁ q₂).symm (splitAdd q₁ q₂).symm (ρ₁.density ⊗ₖ ρ₂.density) := by
  rfl

/-- Entry formula for `QuantumState.embedPrefix`. -/
theorem embedPrefix_density {q m : ℕ} (h : q ≤ m) (ρ : QuantumState q) :
    (ρ.embedPrefix h).density =
      Matrix.reindex (splitPrefix h).symm (splitPrefix h).symm
        (ρ.density ⊗ₖ (zero (m - q)).density) := by rfl

/-- Entry formula for `QuantumState.traceSuffix`. -/
theorem traceSuffix_density {q m : ℕ} (h : q ≤ m) (ρ : QuantumState m) :
    (ρ.traceSuffix h).density =
      partialTraceRight (Matrix.reindex (splitPrefix h) (splitPrefix h) ρ.density) := by rfl

/-- Entry formula for `QuantumState.mixFintype`. -/
theorem mixFintype_density {α : Type*} [Fintype α] {q : ℕ}
    (μ : PMF α) (f : α → QuantumState q) :
    (mixFintype μ f).density = ∑ a : α, ((μ a).toReal : ℂ) • (f a).density := by rfl

/-- Entry formula for `QuantumState.cast`. -/
theorem cast_density {q q' : ℕ} (h : q = q') (ρ : QuantumState q) (u v : Fin q' → Bool) :
    (ρ.cast h).density u v = ρ.density (u ∘ Fin.cast h) (v ∘ Fin.cast h) := by
  subst h; rfl

/-- Zero-copy `tensorTuple` is `zero 0` cast to `0 * q`. -/
theorem tensorTuple_zero {q : ℕ} (f : Fin 0 → QuantumState q) :
    tensorTuple f = (zero 0).cast (by simp) := by rfl

/-- Recursive unfolding of `tensorTuple` at `k + 1`. -/
theorem tensorTuple_succ {q k : ℕ} (f : Fin (k + 1) → QuantumState q) :
    tensorTuple f =
      ((tensorTuple (fun i : Fin k => f i.castSucc)).tensor (f (Fin.last k))).cast
        (by simp [Nat.succ_mul]) := by rfl

end QuantumState

/-! ### Quantum Device Execution and Register Reset -/

/-- The oracle channel alphabet for standalone quantum polynomial-time algorithms: elementary
device operations (gates, dummy queries, wire measurements) with no external classical service. -/
abbrev DeviceOp : Type := DeviceOperation ⊕ Empty

/-- The trivial zero-width coherent oracle. -/
def emptyOracle : (Fin 0 → Bool) → Fin 0 → Bool := fun _ i => i.elim0

/-- The trivial empty classical service handler. -/
def emptyService : Empty × List Bool → StateT Unit PMF (Fin 0 → Bool) := fun p => p.1.elim

/-- The quantum device handler on `m` qubits with no external oracle or classical service. -/
noncomputable def qHandler (m : ℕ) :
    DeviceOp × List Bool → StateT (DeviceState m Unit Unit) PMF (List Bool) :=
  deviceWordHandler (m := m) (κ := Unit) emptyOracle emptyService

/-- Equivalence identifying `(Fin m → Bool) × Unit` with `Fin m → Bool`. -/
private def prodUnitEquiv (m : ℕ) : (Fin m → Bool) × Unit ≃ (Fin m → Bool) :=
  Equiv.prodPUnit (Fin m → Bool)

/-- Lift a `q`-qubit `QuantumState` (`q ≤ m`) to an `m`-qubit `DeviceState` with `|0⟩` ancillas. -/
noncomputable def QuantumState.toDevice {q m : ℕ} (h : q ≤ m) (ρ : QuantumState q) :
    DeviceState m Unit Unit where
  density :=
    Matrix.reindex (prodUnitEquiv m).symm (prodUnitEquiv m).symm (ρ.embedPrefix h).density
  isDensityMatrix :=
    QuantumState.isDensityMatrix_reindex (prodUnitEquiv m).symm (ρ.embedPrefix h).isDensityMatrix
  serviceState := ()

/-- Extract the `m`-qubit `QuantumState` from a `DeviceState m Unit Unit`. -/
noncomputable def deviceToQuantumState {m : ℕ} (s : DeviceState m Unit Unit) :
    QuantumState m where
  density := Matrix.reindex (prodUnitEquiv m) (prodUnitEquiv m) s.density
  isDensityMatrix := QuantumState.isDensityMatrix_reindex (prodUnitEquiv m) s.isDensityMatrix

/-- The all-zero `DeviceState` on `m` qubits. -/
noncomputable def zeroDevice (m : ℕ) : DeviceState m Unit Unit :=
  (QuantumState.zero m).toDevice le_rfl

/-- Density-matrix entry formula for `QuantumState.toDevice`. -/
theorem QuantumState.toDevice_density {q m : ℕ} (h : q ≤ m) (ρ : QuantumState q)
    (p r : (Fin m → Bool) × Unit) :
    (ρ.toDevice h).density p r = (ρ.embedPrefix h).density p.1 r.1 := by rfl

/-- Density-matrix entry formula for `deviceToQuantumState`. -/
theorem deviceToQuantumState_density {m : ℕ} (s : DeviceState m Unit Unit)
    (x y : Fin m → Bool) :
    (deviceToQuantumState s).density x y = s.density (x, ()) (y, ()) := by rfl

/-- Unfolding formula for `qHandler`. -/
theorem qHandler_eq (m : ℕ) :
    qHandler m = deviceWordHandler (m := m) (κ := Unit) emptyOracle emptyService := by rfl

/-- Density-matrix entry formula for `zeroDevice`. -/
theorem zeroDevice_density (m : ℕ) (p r : (Fin m → Bool) × Unit) :
    (zeroDevice m).density p r = (QuantumState.zero m).density p.1 r.1 := by
  change ((QuantumState.zero m).embedPrefix le_rfl).density p.1 r.1 = _
  rw [QuantumState.embedPrefix_zero]

/-- Converting a state to a device and back yields the embedded prefix state. -/
theorem deviceToQuantumState_toDevice {q m : ℕ} (h : q ≤ m) (ρ : QuantumState q) :
    deviceToQuantumState (ρ.toDevice h) = ρ.embedPrefix h := by
  ext i j
  simp [deviceToQuantumState, QuantumState.toDevice, Matrix.reindex_apply]

/-- Measure wire `i` in the computational basis and reset it to `|0⟩` by applying Pauli `X`
whenever the outcome is `true`. -/
def resetWire (i : ℕ) : WordOracleComp DeviceOp Unit := do
  let b ← DeviceProgram.requestBit (.inl .measure) (encUnary i)
  if b then DeviceProgram.gate (false, false, i, []) else pure ()

/-- Unfolding formula for `resetWire`. -/
theorem resetWire_eq (i : ℕ) :
    resetWire i = (do
      let b ← DeviceProgram.requestBit (.inl .measure) (encUnary i)
      if b then DeviceProgram.gate (false, false, i, []) else pure ()) := by rfl

/-- Reset wires `start, start + 1, …, start + len - 1` to `|0⟩`. -/
def resetRange (start len : ℕ) : WordOracleComp DeviceOp Unit :=
  (fun _ => ()) <$> OracleComp.iterate len
    (fun idx => (fun _ => idx + 1) <$> resetWire (start + idx)) 0

/-- Unfolding formula for `resetRange`. -/
theorem resetRange_eq (start len : ℕ) :
    resetRange start len =
      (fun _ => ()) <$> OracleComp.iterate len
        (fun idx => (fun _ => idx + 1) <$> resetWire (start + idx)) 0 := by rfl

/-- Resetting a single wire is strict oracle PPT. -/
@[fun_prop]
theorem isOraclePPTOn_resetWire {α : Type} {enc : α ↪ List Bool} {i : α → ℕ}
    (hi : ComputableInPolyTime i enc encUnary) :
    IsOraclePPTOn enc encUnit (fun a => resetWire (i a)) := by
  unfold resetWire
  refine (DeviceProgram.isOraclePPTOn_requestBit enc (.inl .measure)
    (hi.of_enc_eq fun _ => rfl)).bind_with ?_
  have hgate : IsOraclePPTOn (encPair enc encBool) encUnit
      (fun p => DeviceProgram.gate (Operation := Empty) (false, false, i p.1, [])) := by
    unfold DeviceProgram.gate DeviceProgram.command
    have hreq : ComputableInPolyTime
        (fun p : α × Bool => encPhaseGateCode (false, false, i p.1, []))
        (encPair enc encBool) encBits := by
      have hi' : ComputableInPolyTime (fun p : α × Bool => i p.1)
          (encPair enc encBool) encUnary := hi.comp (ComputableInPolyTime.fst enc encBool)
      have hcode : ComputableInPolyTime
          (fun p : α × Bool => ((false, false, i p.1, []) : PhaseGateCode))
          (encPair enc encBool) encPhaseGateCode := by
        unfold encPhaseGateCode encGateCode
        fun_prop
      exact hcode.of_enc_eq fun _ => rfl
    exact ((IsOraclePPTOn.query_take (Operation := DeviceOp)
      (Sum.inl DeviceOperation.gate) hreq (.const 0)).map (.const ()))
  exact IsOraclePPTOn.cond (ComputableInPolyTime.snd enc encBool) hgate
    (ComputableInPolyTime.const ()).isOraclePPTOn

/-- Resetting a polynomially sized range of wires is strict oracle PPT. -/
@[fun_prop]
theorem isOraclePPTOn_resetRange {α : Type} {enc : α ↪ List Bool} {start len : α → ℕ}
    (hstart : ComputableInPolyTime start enc encUnary)
    (hlen : ComputableInPolyTime len enc encUnary) :
    IsOraclePPTOn enc encUnit (fun a => resetRange (start a) (len a)) := by
  unfold resetRange
  refine (IsOraclePPTOn.iterateWith_of_bounded_growth
    (stateEncoding := encUnary) (growth := fun _ => 1)
    hlen (.const 0) ?_ (.const 1) ?_).map (.const ())
  · have hsum : ComputableInPolyTime (fun p : α × ℕ => start p.1 + p.2)
        (encPair enc encUnary) encUnary :=
      (hstart.comp (ComputableInPolyTime.fst enc encUnary)).unary_add'
        (ComputableInPolyTime.snd enc encUnary)
    exact (isOraclePPTOn_resetWire hsum).map_with
      (f := fun p _ => p.2 + 1) (by fun_prop)
  · intro a idx next hnext
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    simp [encUnary_apply]

/-- Predicate that a `DeviceState` has wire `j` deterministically in basis state `|0⟩`. -/
def WireIsZero {m : ℕ} (s : DeviceState m Unit Unit) (j : Fin m) : Prop :=
  ∀ p q : (Fin m → Bool) × Unit, (p.1 j = true ∨ q.1 j = true) → s.density p q = 0

/-- A `DeviceState` whose wires are all deterministically `|0⟩` equals `zeroDevice m`. -/
theorem eq_zeroDevice_of_forall_wireIsZero {m : ℕ} {s : DeviceState m Unit Unit}
    (h : ∀ j : Fin m, WireIsZero s j) : s = zeroDevice m := by
  let z : (Fin m → Bool) × Unit := (fun _ => false, ())
  have hzero : ∀ p q : (Fin m → Bool) × Unit, (p ≠ z ∨ q ≠ z) → s.density p q = 0 := by
    intro p q hpq
    rcases hpq with hp | hq
    · have hne : p.1 ≠ fun _ => false := fun h1 => hp (Prod.ext h1 (Subsingleton.elim _ _))
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      exact h j p q (Or.inl (by cases hpj : p.1 j <;> simp_all))
    · have hne : q.1 ≠ fun _ => false := fun h1 => hq (Prod.ext h1 (Subsingleton.elim _ _))
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      exact h j p q (Or.inr (by cases hqj : q.1 j <;> simp_all))
  have hdiag : s.density z z = 1 := by
    have htr := s.isDensityMatrix.trace_eq_one
    rw [Matrix.trace, Finset.sum_eq_single z] at htr
    · simpa [Matrix.diag_apply] using htr
    · intro p _ hp
      exact hzero p p (Or.inl hp)
    · intro hz
      exact absurd (Finset.mem_univ z) hz
  have hzdev : ∀ p q : (Fin m → Bool) × Unit,
      (zeroDevice m).density p q = if p = z ∧ q = z then 1 else 0 := by
    intro p q
    change (Matrix.reindex (prodUnitEquiv m).symm (prodUnitEquiv m).symm
      ((QuantumState.zero m).embedPrefix le_rfl).density) p q = _
    rw [QuantumState.embedPrefix_zero]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, prodUnitEquiv,
      Equiv.symm_symm, Equiv.prodPUnit_apply, QuantumState.zero, QuantumState.basis,
      pureState_apply, ket_apply]
    have hp_iff : (p.1 = fun _ => false) ↔ p = z :=
      ⟨fun h1 => Prod.ext h1 (Subsingleton.elim _ _), fun h1 => congrArg Prod.fst h1⟩
    have hq_iff : (q.1 = fun _ => false) ↔ q = z :=
      ⟨fun h1 => Prod.ext h1 (Subsingleton.elim _ _), fun h1 => congrArg Prod.fst h1⟩
    simp only [hp_iff, hq_iff]
    split_ifs <;> simp_all
  apply DeviceState.ext
  · ext p q
    rw [hzdev p q]
    by_cases hp : p = z
    · by_cases hq : q = z
      · subst hp; subst hq; simp [hdiag]
      · simp [hq, hzero p q (Or.inr hq)]
    · simp [hp, hzero p q (Or.inl hp)]
  · exact Subsingleton.elim _ _

/-- Applying Pauli `X` on wire `w` flips coordinate `w` in the density matrix. -/
theorem density_instruction_not {m : ℕ} (w : Fin m) (s : DeviceState m Unit Unit)
    (p q : (Fin m → Bool) × Unit) :
    (s.instruction emptyOracle (.gate (false, false, w.val, []))).density p q =
      s.density (Function.update p.1 w (!p.1 w), p.2)
        (Function.update q.1 w (!q.1 w), q.2) := by
  have hwf : GateCode.WellFormed m (false, w.val, []) := by
    simp [GateCode.WellFormed, w.isLt]
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp
    ((GateCode.isSome_toPlacedGate?_iff (m := m)).mpr hwf)
  have hgate : (OracleGateCode.gate (false, false, w.val, [])).toPlacedGate? m emptyOracle =
      some g := by
    simpa [OracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?] using hg
  have hket (x : Fin m → Bool) : g.eval (ket x) = ket (Function.update x w (!x w)) := by
    simpa using GateCode.eval_toPlacedGate_ket hg w.isLt x
  have hmat (y x : Fin m → Bool) :
      (g.matrix : Matrix _ _ ℂ) y x = if y = Function.update x w (!x w) then 1 else 0 := by
    rw [← PlacedGate.eval_ket_apply, hket, ket_apply]
  have hinv (x : Fin m → Bool) : Function.update (Function.update x w (!x w)) w
      (!(Function.update x w (!x w) w)) = x := by
    funext i
    by_cases hi : i = w
    · subst hi; simp
    · simp [Function.update, hi]
  have hmat_symm (y x : Fin m → Bool) :
      (g.matrix : Matrix _ _ ℂ) y x = if x = Function.update y w (!y w) then 1 else 0 := by
    rw [hmat]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [h, hinv]
    · rw [h, hinv]
  rw [DeviceState.instruction_apply, hgate, DeviceState.evolve_density, densityConj_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, hmat_symm]
  let p' : (Fin m → Bool) × Unit := (Function.update p.1 w (!p.1 w), p.2)
  let q' : (Fin m → Bool) × Unit := (Function.update q.1 w (!q.1 w), q.2)
  rw [Finset.sum_eq_single q']
  · rw [Finset.sum_eq_single p']
    · simp [p', q']
    · intro a _ ha
      have hne : a.1 ≠ Function.update p.1 w (!p.1 w) := fun h =>
        ha (Prod.ext h (Subsingleton.elim _ _))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ p') h
  · intro b _ hb
    have hne : b.1 ≠ Function.update q.1 w (!q.1 w) := fun h =>
      hb (Prod.ext h (Subsingleton.elim _ _))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ q') h

/-- Resetting wire `w` ensures `WireIsZero s' w` and preserves `WireIsZero` on all other wires. -/
theorem runWith_resetWire_wireIsZero {m : ℕ} (w : Fin m) (s : DeviceState m Unit Unit)
    {s' : DeviceState m Unit Unit}
    (hs' : ((), s') ∈ (ProbOracleComp.runWith (qHandler m) (resetWire w.val) s).support) :
    WireIsZero s' w ∧ ∀ j : Fin m, j ≠ w → WireIsZero s j → WireIsZero s' j := by
  unfold resetWire at hs'
  rw [ProbOracleComp.runWith_bind] at hs'
  rw [qHandler, DeviceProgram.runWith_measure emptyOracle emptyService w s] at hs'
  rw [DeviceState.measure_bind (fun x => x w) s
    (fun b sm => ProbOracleComp.runWith (deviceWordHandler emptyOracle emptyService)
      (if b = true then DeviceProgram.gate (false, false, w.val, []) else pure ()) sm)] at hs'
  obtain ⟨y, hy, hfinal⟩ := (PMF.mem_support_bindOnSupport_iff _ _).mp hs'
  have hsm_branch : ∀ p q : (Fin m → Bool) × Unit,
      (p.1 w ≠ y ∨ q.1 w ≠ y) →
        (normalizeDensity (classicalDensityBranch ((fun x : Fin m → Bool => x w) ∘ Prod.fst)
          y s.density)) p q = 0 := by
    intro p q hpq
    simp only [normalizeDensity_apply, Matrix.smul_apply,
      classicalDensityBranch_apply, Function.comp_apply]
    have hnot : ¬ (p.1 w = y ∧ q.1 w = y) := by tauto
    simp [hnot]
  have hsm_pres : ∀ j : Fin m, WireIsZero s j →
      ∀ p q : (Fin m → Bool) × Unit, (p.1 j = true ∨ q.1 j = true) →
        (normalizeDensity (classicalDensityBranch ((fun x : Fin m → Bool => x w) ∘ Prod.fst)
          y s.density)) p q = 0 := by
    intro j hj p q hpq
    simp only [normalizeDensity_apply, Matrix.smul_apply,
      classicalDensityBranch_apply, hj p q hpq, ite_self, smul_zero]
  cases y
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq, true_and] at hfinal
    subst hfinal
    refine ⟨fun p q hpq => hsm_branch p q (by rcases hpq with h | h <;> simp [h]),
      fun j _ hj => hsm_pres j hj⟩
  · simp only [↓reduceIte] at hfinal
    rw [DeviceProgram.runWith_gate emptyOracle emptyService] at hfinal
    simp only [PMF.mem_support_pure_iff, Prod.mk.injEq, true_and] at hfinal
    subst hfinal
    refine ⟨fun p q hpq => ?_, fun j hjw hj p q hpq => ?_⟩
    · rw [density_instruction_not]
      apply hsm_branch
      rcases hpq with hp | hq
      · left; simp [hp]
      · right; simp [hq]
    · rw [density_instruction_not]
      apply hsm_pres j hj
      simpa [Function.update, hjw] using hpq

/-- Running `resetRange 0 m` deterministically resets any `m`-qubit `DeviceState` to
`zeroDevice m`. -/
theorem runWith_resetRange_eq_zeroDevice (m : ℕ) (s : DeviceState m Unit Unit) :
    ProbOracleComp.runWith (qHandler m) (resetRange 0 m) s = PMF.pure ((), zeroDevice m) := by
  have hiter : ∀ k ≤ m,
      ∀ r s₁, (r, s₁) ∈ (ProbOracleComp.runWith (qHandler m)
        (OracleComp.iterate k (fun idx => (fun _ => idx + 1) <$> resetWire (0 + idx)) 0)
        s).support → r = k ∧ ∀ j : Fin m, j.val < k → WireIsZero s₁ j := by
    intro k hk
    induction k with
    | zero =>
      intro r s₁ hmem
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      exact ⟨hmem.1, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro r s₁ hmem
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind] at hmem
      obtain ⟨⟨r₀, sm⟩, hsm, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      obtain ⟨hr0, hprev⟩ := ih (Nat.le_of_succ_le hk) r₀ sm hsm
      rw [hr0] at hstep
      rw [ProbOracleComp.runWith_map] at hstep
      obtain ⟨⟨u, s'⟩, hs', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
      cases u
      obtain ⟨hr, rfl⟩ := Prod.mk.inj heq
      have hreset := runWith_resetWire_wireIsZero ⟨k, hk⟩ sm
        (by simpa [Nat.zero_add] using hs')
      refine ⟨hr.symm, fun j hj => ?_⟩
      by_cases hjk : j.val = k
      · exact (show j = ⟨k, hk⟩ from Fin.ext hjk) ▸ hreset.1
      · exact hreset.2 j (fun he => hjk (congrArg Fin.val he)) (hprev j (by omega))
  have huniq : ∀ x ∈ (ProbOracleComp.runWith (qHandler m) (resetRange 0 m) s).support,
      x = ((), zeroDevice m) := by
    rintro ⟨u, s'⟩ hmem
    cases u
    unfold resetRange at hmem
    rw [ProbOracleComp.runWith_map] at hmem
    obtain ⟨⟨r, s₁⟩, hs₁, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    obtain ⟨-, rfl⟩ := Prod.mk.inj heq
    have hall := (hiter m le_rfl r s₁ hs₁).2
    exact Prod.ext rfl (eq_zeroDevice_of_forall_wireIsZero fun j => hall j j.isLt)
  let p := ProbOracleComp.runWith (qHandler m) (resetRange 0 m) s
  have hzero_ne : ∀ x, x ≠ ((), zeroDevice m) → p x = 0 := by
    intro x hx
    by_contra hne
    exact hx (huniq x ((PMF.mem_support_iff p x).mpr hne))
  have hone : p ((), zeroDevice m) = 1 := by
    have hts := p.tsum_coe
    rwa [tsum_eq_single ((), zeroDevice m) hzero_ne] at hts
  change p = PMF.pure ((), zeroDevice m)
  ext x
  by_cases hx : x = ((), zeroDevice m)
  · subst hx; simp [hone]
  · simp [hzero_ne x hx, PMF.pure_apply, hx]

/-! ### Wire-Shifting for Sub-Programs -/

/-- Total polynomial-time decoder for `PhaseGateCode` along `encPhaseGateCode`. -/
def decPhaseGateCode : Decoder encPhaseGateCode :=
  Decoder.pair Decoder.bool (Decoder.pair Decoder.bool
    (Decoder.pair Decoder.unary (Decoder.list Decoder.unary)))

/-- Relabel the target and control wires of a `PhaseGateCode` by adding `off`. -/
def shiftPhaseGateCode (off : ℕ) (c : PhaseGateCode) : PhaseGateCode :=
  c.relabel (· + off)

/-- Unfolding formula for `shiftPhaseGateCode`. -/
theorem shiftPhaseGateCode_eq (off : ℕ) (c : PhaseGateCode) :
    shiftPhaseGateCode off c = c.relabel (· + off) := by rfl

/-- Polynomial-time certificate for shifting a `PhaseGateCode`. -/
@[fun_prop]
theorem computableInPolyTime_shiftPhaseGateCode {α : Type} {enc : α ↪ List Bool}
    {off : α → ℕ} {c : α → PhaseGateCode}
    (hoff : ComputableInPolyTime off enc encUnary)
    (hc : ComputableInPolyTime c enc encPhaseGateCode) :
    ComputableInPolyTime (fun a => shiftPhaseGateCode (off a) (c a)) enc encPhaseGateCode := by
  have h1 : ComputableInPolyTime (fun a => (c a).1) enc encBool :=
    (ComputableInPolyTime.fst encBool _).comp hc
  have h2 : ComputableInPolyTime (fun a => (c a).2.1) enc encBool :=
    ((ComputableInPolyTime.fst encBool _).comp (ComputableInPolyTime.snd encBool _)).comp hc
  have h3 : ComputableInPolyTime (fun a => (c a).2.2.1) enc encUnary :=
    ((ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.snd encBool _).comp (ComputableInPolyTime.snd encBool _))).comp hc
  have h4 : ComputableInPolyTime (fun a => (c a).2.2.2) enc (encList encUnary) :=
    ((ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.snd encBool _).comp (ComputableInPolyTime.snd encBool _))).comp hc
  have htarget : ComputableInPolyTime (fun a => (c a).2.2.1 + off a) enc encUnary :=
    h3.unary_add' hoff
  have hctrls :
      ComputableInPolyTime (fun a => (c a).2.2.2.map (· + off a)) enc (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (encB := encUnary) h4
      ((ComputableInPolyTime.snd enc encUnary).unary_add'
        (hoff.comp (ComputableInPolyTime.fst enc encUnary)))
  exact h1.prod (h2.prod (htarget.prod hctrls))

/-- Fixed 2-bit encoding of `DeviceOp`. -/
private def encDeviceOp : DeviceOp ↪ List Bool where
  toFun
    | .inl .gate => [false, false]
    | .inl .query => [false, true]
    | .inl .measure => [true, false]
    | .inr e => e.elim
  inj' a b h := by
    rcases a with a | e <;> rcases b with b | e'
    · cases a <;> cases b <;> simp_all
    · exact e'.elim
    · exact e.elim
    · exact e.elim

/-- Branch-indexed wire-shifting handler for `DeviceOp`. -/
private def shiftHandlerBranch (off subWidth : ℕ) (op : DeviceOp) (w : List Bool) :
    WordOracleComp DeviceOp (List Bool) :=
  match op with
  | .inl .gate =>
    let c := decPhaseGateCode.decode w
    if encPhaseGateCode c == w && decide (c.WellFormed subWidth) then
      List.take 0 <$> ProbOracleComp.query
        (spec := fun _ : DeviceOp × List Bool => List Bool)
        (.inl .gate, encPhaseGateCode (shiftPhaseGateCode off c))
    else
      pure []
  | .inl .measure =>
    let wire := Decoder.unary.decode w
    if encUnary wire == w && decide (wire < subWidth) then
      List.take 1 <$> ProbOracleComp.query
        (spec := fun _ : DeviceOp × List Bool => List Bool)
        (.inl .measure, encUnary (wire + off))
    else
      pure []
  | .inl .query => pure []
  | .inr e => e.elim

/-- Query-rewriting handler that shifts every valid gate and measurement wire by `off`, while
turning out-of-range (`≥ subWidth`) or malformed requests into no-ops. -/
def shiftHandler (off subWidth : ℕ) (req : DeviceOp × List Bool) :
    WordOracleComp DeviceOp (List Bool) :=
  shiftHandlerBranch off subWidth req.1 req.2

/-- Rewrite every device operation in `prog` by adding `off` to wire indices within `subWidth`. -/
def shiftProgram {β : Type} (off subWidth : ℕ) (prog : WordOracleComp DeviceOp β) :
    WordOracleComp DeviceOp β :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (shiftHandler off subWidth))
    prog

/-- Unfolding formula for `shiftProgram`. -/
theorem shiftProgram_eq {β : Type} (off subWidth : ℕ)
    (prog : WordOracleComp DeviceOp β) :
    shiftProgram off subWidth prog =
      OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (shiftHandler off subWidth)) prog := by rfl

/-- Action of `shiftHandler` on a gate request. -/
theorem shiftHandler_gate (off subWidth : ℕ) (w : List Bool) :
    shiftHandler off subWidth (.inl .gate, w) =
      let c := decPhaseGateCode.decode w
      if encPhaseGateCode c == w && decide (c.WellFormed subWidth) then
        List.take 0 <$> ProbOracleComp.query
          (spec := fun _ : DeviceOp × List Bool => List Bool)
          (.inl .gate, encPhaseGateCode (shiftPhaseGateCode off c))
      else
        pure [] := by rfl

/-- Action of `shiftHandler` on a measurement request. -/
theorem shiftHandler_measure (off subWidth : ℕ) (w : List Bool) :
    shiftHandler off subWidth (.inl .measure, w) =
      let wire := Decoder.unary.decode w
      if encUnary wire == w && decide (wire < subWidth) then
        List.take 1 <$> ProbOracleComp.query
          (spec := fun _ : DeviceOp × List Bool => List Bool)
          (.inl .measure, encUnary (wire + off))
      else
        pure [] := by rfl

/-- Action of `shiftHandler` on a query request. -/
theorem shiftHandler_query (off subWidth : ℕ) (w : List Bool) :
    shiftHandler off subWidth (.inl .query, w) = pure [] := by rfl

/-- Polynomial-time check for `PhaseGateCode.WellFormed`. -/
private theorem computableInPolyTime_wellFormed {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {c : α → PhaseGateCode}
    (hm : ComputableInPolyTime m enc encUnary)
    (hc : ComputableInPolyTime c enc encPhaseGateCode) :
    ComputableInPolyTime (fun a => decide ((c a).WellFormed (m a))) enc encBool := by
  have hnodup_iff (l : List ℕ) : l.Nodup ↔ l.all (fun i => l.count i == 1) = true := by
    rw [List.nodup_iff_count_le_one, List.all_eq_true]
    constructor
    · intro h i hi
      have hpos : 1 ≤ l.count i := List.count_pos_iff.mpr hi
      have hle : l.count i ≤ 1 := h i
      simp [show l.count i = 1 by omega]
    · intro h i
      by_cases hi : i ∈ l
      · have heq : l.count i = 1 := by simpa using h i hi
        omega
      · simp [List.count_eq_zero.mpr hi]
  have hwf_eq : ∀ (n : ℕ) (g : PhaseGateCode),
      decide (g.WellFormed n) =
        if g.1 then
          decide (g.2.2.2.length ≤ 1) &&
            (g.2.2.1 :: g.2.2.2).all (fun i => (g.2.2.1 :: g.2.2.2).count i == 1) &&
            (g.2.2.1 :: g.2.2.2).all (fun i => decide (i < n))
        else if g.2.1 then
          decide (g.2.2.1 < n) && g.2.2.2.isEmpty
        else
          decide (g.2.2.2.length ≤ 2) &&
            (g.2.2.1 :: g.2.2.2).all (fun i => (g.2.2.1 :: g.2.2.2).count i == 1) &&
            (g.2.2.1 :: g.2.2.2).all (fun i => decide (i < n)) := by
    intro n ⟨p, k, t, cs⟩
    cases p <;> cases k <;> apply Bool.eq_iff_iff.mpr
    · simp only [PhaseGateCode.WellFormed, GateCode.WellFormed, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq, Bool.and_eq_true, ← hnodup_iff, List.all_eq_true, List.mem_cons,
        forall_eq_or_imp]
      tauto
    · simp only [PhaseGateCode.WellFormed, GateCode.WellFormed, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq]
      exact decide_eq_true_iff
    · simp only [PhaseGateCode.WellFormed, ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true,
        ← hnodup_iff, List.all_eq_true, List.mem_cons, forall_eq_or_imp]
      tauto
    · simp only [PhaseGateCode.WellFormed, ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true,
        ← hnodup_iff, List.all_eq_true, List.mem_cons, forall_eq_or_imp]
      tauto
  have heq : (fun a => decide ((c a).WellFormed (m a))) = fun a =>
      if (c a).1 then
        decide ((c a).2.2.2.length ≤ 1) &&
          ((c a).2.2.1 :: (c a).2.2.2).all (fun i => ((c a).2.2.1 :: (c a).2.2.2).count i == 1) &&
          ((c a).2.2.1 :: (c a).2.2.2).all (fun i => decide (i < m a))
      else if (c a).2.1 then
        decide ((c a).2.2.1 < m a) && (c a).2.2.2.isEmpty
      else
        decide ((c a).2.2.2.length ≤ 2) &&
          ((c a).2.2.1 :: (c a).2.2.2).all (fun i => ((c a).2.2.1 :: (c a).2.2.2).count i == 1) &&
          ((c a).2.2.1 :: (c a).2.2.2).all (fun i => decide (i < m a)) :=
    funext fun a => hwf_eq (m a) (c a)
  rw [heq]
  have h1 : ComputableInPolyTime (fun a => (c a).1) enc encBool :=
    (ComputableInPolyTime.fst encBool _).comp hc
  have h2 : ComputableInPolyTime (fun a => (c a).2.1) enc encBool :=
    ((ComputableInPolyTime.fst encBool _).comp (ComputableInPolyTime.snd encBool _)).comp hc
  have h3 : ComputableInPolyTime (fun a => (c a).2.2.1) enc encUnary :=
    ((ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.snd encBool _).comp (ComputableInPolyTime.snd encBool _))).comp hc
  have h4 : ComputableInPolyTime (fun a => (c a).2.2.2) enc (encList encUnary) :=
    ((ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.snd encBool _).comp (ComputableInPolyTime.snd encBool _))).comp hc
  have hcons : ComputableInPolyTime (fun a => (c a).2.2.1 :: (c a).2.2.2) enc (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp (h3.prod h4)
  have hlen : ComputableInPolyTime (fun a => (c a).2.2.2.length) enc encUnary :=
    (ComputableInPolyTime.length (enc := encUnary) (encL := encList encUnary)).comp h4
  have hnodup : ComputableInPolyTime
      (fun a => ((c a).2.2.1 :: (c a).2.2.2).all
        (fun i => ((c a).2.2.1 :: (c a).2.2.2).count i == 1)) enc encBool := by
    refine ComputableInPolyTime.allWith (encP := encList encUnary) (encA := encUnary)
      (test := fun p : List ℕ × ℕ => p.1.count p.2 == 1) ?_ hcons hcons
    fun_prop
  have hall : ComputableInPolyTime
      (fun a => ((c a).2.2.1 :: (c a).2.2.2).all (fun i => decide (i < m a))) enc encBool := by
    refine ComputableInPolyTime.allWith (encP := encUnary) (encA := encUnary)
      (test := fun p : ℕ × ℕ => decide (p.2 < p.1)) ?_ hm hcons
    exact (ComputableInPolyTime.snd encUnary encUnary).unary_lt'
      (ComputableInPolyTime.fst encUnary encUnary)
  have hisempty : ComputableInPolyTime (fun a => (c a).2.2.2.isEmpty) enc encBool :=
    (ComputableInPolyTime.listIsEmpty' encUnary).comp h4
  have hlt : ComputableInPolyTime (fun a => decide ((c a).2.2.1 < m a)) enc encBool :=
    h3.unary_lt' hm
  have hle1 : ComputableInPolyTime (fun a => decide ((c a).2.2.2.length ≤ 1)) enc encBool :=
    hlen.unary_le' (.const 1)
  have hle2 : ComputableInPolyTime (fun a => decide ((c a).2.2.2.length ≤ 2)) enc encBool :=
    hlen.unary_le' (.const 2)
  exact h1.ite' ((hle1.bool_and' hnodup).bool_and' hall)
    (h2.ite' (hlt.bool_and' hisempty) ((hle2.bool_and' hnodup).bool_and' hall))

/-- Shifting wire indices in a strict oracle PPT quantum controller preserves strict oracle PPT. -/
theorem isOraclePPTOn_shiftProgram {α β γ : Type} {source : α ↪ List Bool}
    {input : γ ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordOracleComp DeviceOp β}
    {prepare : γ → α} {off subWidth : γ → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hoff : ComputableInPolyTime off input encUnary)
    (hsub : ComputableInPolyTime subWidth input encUnary) :
    IsOraclePPTOn input output
      (fun a => shiftProgram (off a) (subWidth a) (program (prepare a))) := by
  let EIn := encPair input (encPair encDeviceOp encBits)
  have htag : ComputableInPolyTime (fun p : γ × (DeviceOp × List Bool) => p.2.1) EIn encDeviceOp :=
    (ComputableInPolyTime.fst encDeviceOp encBits).comp
      (ComputableInPolyTime.snd input (encPair encDeviceOp encBits))
  have hword : ComputableInPolyTime (fun p : γ × (DeviceOp × List Bool) => p.2.2) EIn encBits :=
    (ComputableInPolyTime.snd encDeviceOp encBits).comp
      (ComputableInPolyTime.snd input (encPair encDeviceOp encBits))
  have hf : ComputableInPolyTime (fun p : γ × (DeviceOp × List Bool) => p.1) EIn input :=
    ComputableInPolyTime.fst input (encPair encDeviceOp encBits)
  have hhandler : IsOraclePPTOn EIn encBits
      (fun p : γ × (DeviceOp × List Bool) => shiftHandler (off p.1) (subWidth p.1) p.2) := by
    refine IsOraclePPTOn.finite_cases (tagEncoding := encDeviceOp)
      (tag := fun p : γ × (DeviceOp × List Bool) => p.2.1)
      (branch := fun op p => shiftHandlerBranch (off p.1) (subWidth p.1) op p.2.2) htag fun op => ?_
    rcases op with op | e
    · cases op with
      | gate =>
        have hdec : ComputableInPolyTime (fun p : γ × (DeviceOp × List Bool) =>
            decPhaseGateCode.decode p.2.2) EIn encPhaseGateCode :=
          decPhaseGateCode.computableInPolyTime.comp hword
        have heq : ComputableInPolyTime (fun p : γ × (DeviceOp × List Bool) =>
            encPhaseGateCode (decPhaseGateCode.decode p.2.2) == p.2.2) EIn encBool :=
          (ComputableInPolyTime.encoding_comp hdec).beq hword
        have hwf := computableInPolyTime_wellFormed (hsub.comp hf) hdec
        have hshift := computableInPolyTime_shiftPhaseGateCode (hoff.comp hf) hdec
        exact IsOraclePPTOn.cond (heq.bool_and' hwf)
          (IsOraclePPTOn.query_take (Operation := DeviceOp)
            (Sum.inl DeviceOperation.gate) (hshift.of_enc_eq fun _ => rfl) (.const 0))
          (ComputableInPolyTime.const []).isOraclePPTOn
      | query =>
        exact (ComputableInPolyTime.const []).isOraclePPTOn
      | measure =>
        have hdec : ComputableInPolyTime (fun p : γ × (DeviceOp × List Bool) =>
            Decoder.unary.decode p.2.2) EIn encUnary :=
          Decoder.unary.computableInPolyTime.comp hword
        have heq : ComputableInPolyTime (fun p : γ × (DeviceOp × List Bool) =>
            encUnary (Decoder.unary.decode p.2.2) == p.2.2) EIn encBool :=
          (ComputableInPolyTime.encoding_comp hdec).beq hword
        have hlt : ComputableInPolyTime (fun p : γ × (DeviceOp × List Bool) =>
            decide (Decoder.unary.decode p.2.2 < subWidth p.1)) EIn encBool :=
          hdec.unary_lt' (hsub.comp hf)
        have hsum : ComputableInPolyTime (fun p : γ × (DeviceOp × List Bool) =>
            Decoder.unary.decode p.2.2 + off p.1) EIn encUnary :=
          hdec.unary_add' (hoff.comp hf)
        exact IsOraclePPTOn.cond (heq.bool_and' hlt)
          (IsOraclePPTOn.query_take (Operation := DeviceOp)
            (Sum.inl DeviceOperation.measure) (hsum.of_enc_eq fun _ => rfl) (.const 1))
          (ComputableInPolyTime.const []).isOraclePPTOn
    · exact e.elim
  exact hprogram.interpret_preprocess_open' (operationEncoding := encDeviceOp)
    (resources := fun _ _ => 1) hprepare hhandler
    (ComputableInPolyTime.const 1) fun a req reply hreply => by
      rcases req with ⟨op | e, w⟩
      · cases op <;> simp only [shiftHandler, shiftHandlerBranch] at hreply
        · split_ifs at hreply
          · obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
            simp
          · simp [OracleComp.eq_of_mem_supportWith_pure hreply]
        · simp [OracleComp.eq_of_mem_supportWith_pure hreply]
        · split_ifs at hreply
          · obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
            exact List.length_take_le 1 r
          · simp [OracleComp.eq_of_mem_supportWith_pure hreply]
      · exact e.elim

/-! ### Uniform and Non-Uniform QPT Algorithm Carriers -/

/-- A uniform quantum polynomial-time (QPT) algorithm with classical input and classical output,
operating on a polynomially sized quantum register via elementary gates and measurements. -/
structure ClassicalQPT where
  /-- Number of qubits allocated as a function of classical input length. -/
  width : ℕ → ℕ
  /-- Classical polynomial-time controller issuing quantum device commands. -/
  program : List Bool → WordOracleComp DeviceOp (List Bool)
  /-- Register width is computable in polynomial time from unary input length. -/
  polyTime_width : ComputableInPolyTime width encUnary encUnary
  /-- Controller is strict oracle polynomial-time. -/
  oraclePPT : IsOraclePPTOn encBits encBits program

namespace ClassicalQPT

/-- Output distribution of a `ClassicalQPT` algorithm on classical input `x`. -/
noncomputable def eval (Q : ClassicalQPT) (x : List Bool) : PMF (List Bool) :=
  (ProbOracleComp.runWith (qHandler (Q.width x.length)) (Q.program x)
    (zeroDevice (Q.width x.length))).map Prod.fst

/-- Semantic unfolding of `ClassicalQPT.eval`. -/
theorem eval_eq (Q : ClassicalQPT) (x : List Bool) :
    Q.eval x = (ProbOracleComp.runWith (qHandler (Q.width x.length)) (Q.program x)
      (zeroDevice (Q.width x.length))).map Prod.fst := by rfl

/-- First-bit output distribution of a `ClassicalQPT` algorithm (defaulting to `false`). -/
noncomputable def evalBit (Q : ClassicalQPT) (x : List Bool) : PMF Bool :=
  (Q.eval x).map (fun w => w.headD false)

/-- Semantic unfolding of `ClassicalQPT.evalBit`. -/
theorem evalBit_eq (Q : ClassicalQPT) (x : List Bool) :
    Q.evalBit x = (Q.eval x).map (fun w => w.headD false) := by rfl

/-- Acceptance probability `Pr[1 ← Q(x)]` of a `ClassicalQPT` algorithm. -/
noncomputable def acceptProb (Q : ClassicalQPT) (x : List Bool) : ℝ :=
  (Q.evalBit x true).toReal

/-- Semantic unfolding of `ClassicalQPT.acceptProb`. -/
theorem acceptProb_eq (Q : ClassicalQPT) (x : List Bool) :
    Q.acceptProb x = (Q.evalBit x true).toReal := by rfl

/-- Acceptance probability lies in `[0, 1]`. -/
theorem acceptProb_nonneg (Q : ClassicalQPT) (x : List Bool) : 0 ≤ Q.acceptProb x :=
  ENNReal.toReal_nonneg

/-- Acceptance probability is at most `1`. -/
theorem acceptProb_le_one (Q : ClassicalQPT) (x : List Bool) : Q.acceptProb x ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (Q.evalBit x) true)

/-- Lift any classical PPT program `IsPPTOn encBits encBits` into `ClassicalQPT` with identical
output distribution. -/
def ofPPT (P : List Bool → ProbComp (List Bool)) (hP : IsPPTOn encBits encBits P) :
    ClassicalQPT where
  width _ := 0
  program x := ProbOracleComp.sample (P x)
  polyTime_width := ComputableInPolyTime.const 0
  oraclePPT := hP.isOraclePPTOn

/-- The lifted PPT algorithm has the exact same output law as `P`. -/
@[simp] theorem eval_ofPPT (P : List Bool → ProbComp (List Bool))
    (hP : IsPPTOn encBits encBits P) (x : List Bool) :
    (ofPPT P hP).eval x = ProbComp.eval (P x) := by
  simp only [eval, ofPPT, ProbOracleComp.runWith_sample, PMF.map_comp]
  have hid : (Prod.fst ∘ fun a : List Bool => (a, zeroDevice 0)) = id := rfl
  rw [hid, PMF.map_id]

/-- Lift a deterministic polynomial-time function into `ClassicalQPT`. -/
def ofPolyTime (f : List Bool → List Bool) (hf : ComputableInPolyTime f encBits encBits) :
    ClassicalQPT :=
  ofPPT (fun x => pure (f x)) hf.isPPTOn

/-- The lifted deterministic algorithm outputs `f x` with probability `1`. -/
@[simp] theorem eval_ofPolyTime (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) (x : List Bool) :
    (ofPolyTime f hf).eval x = PMF.pure (f x) := by
  simp [ofPolyTime]

end ClassicalQPT

/-- A uniform QPT algorithm with classical input and quantum state output. -/
structure QuantumOutputQPT where
  /-- Total register width as a function of classical input length. -/
  width : ℕ → ℕ
  /-- Output quantum register width (prefix wires retained after tracing out ancillas). -/
  outWidth : ℕ → ℕ
  /-- Controller preparing the output state on wires `0, …, outWidth |x| - 1`. -/
  program : List Bool → WordOracleComp DeviceOp Unit
  /-- Total width is computable in polynomial time. -/
  polyTime_width : ComputableInPolyTime width encUnary encUnary
  /-- Output width is computable in polynomial time. -/
  polyTime_outWidth : ComputableInPolyTime outWidth encUnary encUnary
  /-- Output register fits inside total register. -/
  outWidth_le : ∀ n, outWidth n ≤ width n
  /-- Controller is strict oracle polynomial-time. -/
  oraclePPT : IsOraclePPTOn encBits encUnit program

namespace QuantumOutputQPT

/-- Output distribution over `outWidth |x|`-qubit quantum states on classical input `x`. -/
noncomputable def eval (Q : QuantumOutputQPT) (x : List Bool) :
    PMF (QuantumState (Q.outWidth x.length)) :=
  (ProbOracleComp.runWith (qHandler (Q.width x.length)) (Q.program x)
    (zeroDevice (Q.width x.length))).map
    (fun p => (deviceToQuantumState p.2).traceSuffix (Q.outWidth_le x.length))

/-- Semantic unfolding of `QuantumOutputQPT.eval`. -/
theorem eval_eq (Q : QuantumOutputQPT) (x : List Bool) :
    Q.eval x = (ProbOracleComp.runWith (qHandler (Q.width x.length)) (Q.program x)
      (zeroDevice (Q.width x.length))).map
      (fun p => (deviceToQuantumState p.2).traceSuffix (Q.outWidth_le x.length)) := by rfl

end QuantumOutputQPT

/-- A uniform QPT algorithm taking a classical input `x` and a quantum input state on `q` qubits,
and producing a classical bit-string output. -/
structure QuantumInputQPT where
  /-- Total register width as a function of `(x.length, q)`. -/
  width : ℕ → ℕ → ℕ
  /-- Controller taking `(x, q)` and operating on the register initialized with `ρ ⊗ |0…0⟩`. -/
  program : List Bool × ℕ → WordOracleComp DeviceOp (List Bool)
  /-- Total width is computable in polynomial time in unary `(x.length, q)`. -/
  polyTime_width : ComputableInPolyTime (fun p : ℕ × ℕ => width p.1 p.2)
    (encPair encUnary encUnary) encUnary
  /-- Quantum input register fits inside total register. -/
  inWidth_le : ∀ n q, q ≤ width n q
  /-- Controller is strict oracle polynomial-time. -/
  oraclePPT : IsOraclePPTOn (encPair encBits encUnary) encBits program

namespace QuantumInputQPT

/-- Output distribution on classical input `x` and `q`-qubit quantum state `ρ`. -/
noncomputable def eval (Q : QuantumInputQPT) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    PMF (List Bool) :=
  (ProbOracleComp.runWith (qHandler (Q.width x.length q)) (Q.program (x, q))
    (ρ.toDevice (Q.inWidth_le x.length q))).map Prod.fst

/-- Semantic unfolding of `QuantumInputQPT.eval`. -/
theorem eval_eq (Q : QuantumInputQPT) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    Q.eval x ρ = (ProbOracleComp.runWith (qHandler (Q.width x.length q)) (Q.program (x, q))
      (ρ.toDevice (Q.inWidth_le x.length q))).map Prod.fst := by rfl

/-- First-bit output distribution of a `QuantumInputQPT` algorithm. -/
noncomputable def evalBit (Q : QuantumInputQPT) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    PMF Bool :=
  (Q.eval x ρ).map (fun w => w.headD false)

/-- Semantic unfolding of `QuantumInputQPT.evalBit`. -/
theorem evalBit_eq (Q : QuantumInputQPT) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    Q.evalBit x ρ = (Q.eval x ρ).map (fun w => w.headD false) := by rfl

/-- Acceptance probability `Pr[1 ← Q(x, ρ)]`. -/
noncomputable def acceptProb (Q : QuantumInputQPT) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    ℝ :=
  (Q.evalBit x ρ true).toReal

/-- Semantic unfolding of `QuantumInputQPT.acceptProb`. -/
theorem acceptProb_eq (Q : QuantumInputQPT) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    Q.acceptProb x ρ = (Q.evalBit x ρ true).toReal := by rfl

/-- Acceptance probability is nonnegative. -/
theorem acceptProb_nonneg (Q : QuantumInputQPT) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    0 ≤ Q.acceptProb x ρ :=
  ENNReal.toReal_nonneg

/-- Acceptance probability is at most `1`. -/
theorem acceptProb_le_one (Q : QuantumInputQPT) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    Q.acceptProb x ρ ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (Q.evalBit x ρ) true)

end QuantumInputQPT

/-- A non-uniform QPT algorithm with polynomial-size quantum advice (Section 2 of the paper). -/
structure NonUniformQPT where
  /-- Underlying uniform QPT algorithm reading the quantum input tensored with the advice state. -/
  alg : QuantumInputQPT
  /-- Number of advice qubits at security parameter `λ`. -/
  advWidth : ℕ → ℕ
  /-- Polynomial bound on the quantum advice size. -/
  poly_advWidth : PolynomiallyBounded advWidth
  /-- Non-uniform family of quantum advice states. -/
  advice : ∀ n, QuantumState (advWidth n)

namespace NonUniformQPT

/-- Output distribution of a non-uniform QPT algorithm on `(1^n, x, ρ)`. -/
noncomputable def eval (A : NonUniformQPT) (n : ℕ) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    PMF (List Bool) :=
  A.alg.eval (encPair encUnary encBits (n, x)) (ρ.tensor (A.advice n))

/-- Semantic unfolding of `NonUniformQPT.eval`. -/
theorem eval_eq (A : NonUniformQPT) (n : ℕ) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    A.eval n x ρ = A.alg.eval (encPair encUnary encBits (n, x)) (ρ.tensor (A.advice n)) := by rfl

/-- First-bit output distribution of a non-uniform QPT algorithm on `(1^n, x, ρ)`. -/
noncomputable def evalBit (A : NonUniformQPT) (n : ℕ) (x : List Bool) {q : ℕ}
    (ρ : QuantumState q) : PMF Bool :=
  (A.eval n x ρ).map (fun w => w.headD false)

/-- Semantic unfolding of `NonUniformQPT.evalBit`. -/
theorem evalBit_eq (A : NonUniformQPT) (n : ℕ) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    A.evalBit n x ρ = (A.eval n x ρ).map (fun w => w.headD false) := by rfl

/-- Acceptance probability `Pr[1 ← A(1^n, x, ρ)]`. -/
noncomputable def acceptProb (A : NonUniformQPT) (n : ℕ) (x : List Bool) {q : ℕ}
    (ρ : QuantumState q) : ℝ :=
  (A.evalBit n x ρ true).toReal

/-- Semantic unfolding of `NonUniformQPT.acceptProb`. -/
theorem acceptProb_eq (A : NonUniformQPT) (n : ℕ) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    A.acceptProb n x ρ = (A.evalBit n x ρ true).toReal := by rfl

/-- Embed a family of polynomial-size classical advice strings `z n` into quantum advice states. -/
noncomputable def ofClassicalAdvice (alg : QuantumInputQPT) (z : ℕ → List Bool)
    (hz : PolynomiallyBounded (fun n => (z n).length)) : NonUniformQPT where
  alg := alg
  advWidth n := (z n).length
  poly_advWidth := hz
  advice n := QuantumState.ofBits (z n)

/-- Embed any uniform `QuantumInputQPT` algorithm into `NonUniformQPT` with zero advice qubits. -/
noncomputable def ofUniform (alg : QuantumInputQPT) : NonUniformQPT where
  alg := alg
  advWidth _ := 0
  poly_advWidth := PolynomiallyBounded.const 0
  advice _ := QuantumState.zero 0

end NonUniformQPT

/-! ### Computational Indistinguishability Against Uniform QPT Distinguishers -/

/-- Two classical bit-string ensembles are computationally indistinguishable against uniform QPT
adversaries. -/
def ClassicalQuantumIndistinguishable (D₀ D₁ : ℕ → PMF (List Bool)) : Prop :=
  ∀ A : ClassicalQPT, Negligible fun n =>
    Real.toNNReal
      |(((D₀ n).bind fun x => A.evalBit (encPair encUnary encBits (n, x))) true).toReal -
        (((D₁ n).bind fun x => A.evalBit (encPair encUnary encBits (n, x))) true).toReal|

/-- Two quantum-state ensembles (distributions over `q n`-qubit states) are computationally
indistinguishable against uniform QPT adversaries. -/
def QuantumIndistinguishable {q : ℕ → ℕ}
    (D₀ D₁ : ∀ n, PMF (QuantumState (q n))) : Prop :=
  ∀ A : QuantumInputQPT, Negligible fun n =>
    Real.toNNReal
      |(((D₀ n).bind fun ρ => A.evalBit (encUnary n) ρ) true).toReal -
        (((D₁ n).bind fun ρ => A.evalBit (encUnary n) ρ) true).toReal|

/-- Non-uniform quantum computational indistinguishability of two quantum-state ensembles. -/
def NonUniformQuantumIndistinguishable {q : ℕ → ℕ}
    (D₀ D₁ : ∀ n, PMF (QuantumState (q n))) : Prop :=
  ∀ A : NonUniformQPT, Negligible fun n =>
    Real.toNNReal
      |(((D₀ n).bind fun ρ => A.evalBit n [] ρ) true).toReal -
        (((D₁ n).bind fun ρ => A.evalBit n [] ρ) true).toReal|

/-- Reflexivity of `ClassicalQuantumIndistinguishable`. -/
theorem ClassicalQuantumIndistinguishable.refl (D : ℕ → PMF (List Bool)) :
    ClassicalQuantumIndistinguishable D D := by
  intro A
  simp

/-- Symmetry of `ClassicalQuantumIndistinguishable`. -/
theorem ClassicalQuantumIndistinguishable.symm {D₀ D₁ : ℕ → PMF (List Bool)}
    (h : ClassicalQuantumIndistinguishable D₀ D₁) :
    ClassicalQuantumIndistinguishable D₁ D₀ := by
  intro A
  simpa only [abs_sub_comm] using h A

/-- Transitivity of `ClassicalQuantumIndistinguishable`. -/
theorem ClassicalQuantumIndistinguishable.trans {D₀ D₁ D₂ : ℕ → PMF (List Bool)}
    (h01 : ClassicalQuantumIndistinguishable D₀ D₁)
    (h12 : ClassicalQuantumIndistinguishable D₁ D₂) :
    ClassicalQuantumIndistinguishable D₀ D₂ := by
  intro A
  refine negligible_of_le ((h01 A).add (h12 A)) fun n => ?_
  rw [Pi.add_apply, ← Real.toNNReal_add (abs_nonneg _) (abs_nonneg _)]
  exact Real.toNNReal_le_toNNReal (abs_sub_le _ _ _)

/-- Reflexivity of `QuantumIndistinguishable`. -/
theorem QuantumIndistinguishable.refl {q : ℕ → ℕ} (D : ∀ n, PMF (QuantumState (q n))) :
    QuantumIndistinguishable D D := by
  intro A
  simp

/-- Symmetry of `QuantumIndistinguishable`. -/
theorem QuantumIndistinguishable.symm {q : ℕ → ℕ} {D₀ D₁ : ∀ n, PMF (QuantumState (q n))}
    (h : QuantumIndistinguishable D₀ D₁) : QuantumIndistinguishable D₁ D₀ := by
  intro A
  simpa only [abs_sub_comm] using h A

/-- Transitivity of `QuantumIndistinguishable`. -/
theorem QuantumIndistinguishable.trans {q : ℕ → ℕ} {D₀ D₁ D₂ : ∀ n, PMF (QuantumState (q n))}
    (h01 : QuantumIndistinguishable D₀ D₁) (h12 : QuantumIndistinguishable D₁ D₂) :
    QuantumIndistinguishable D₀ D₂ := by
  intro A
  refine negligible_of_le ((h01 A).add (h12 A)) fun n => ?_
  rw [Pi.add_apply, ← Real.toNNReal_add (abs_nonneg _) (abs_nonneg _)]
  exact Real.toNNReal_le_toNNReal (abs_sub_le _ _ _)

end Papers.arxiv_2506_19542
