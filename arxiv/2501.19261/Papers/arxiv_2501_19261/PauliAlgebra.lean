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

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Multi-Qubit Pauli Algebra, Power-Trace Identities, and the Clifford Group

This module formalizes the single-qubit and multi-qubit Pauli operator algebra on $n$ qubits,
entrywise Pauli completeness and Parseval trace identities, the single- and multi-qubit 2-, 3-,
and 4-Pauli power-trace sum identities, and the Pauli group, Clifford group, and computational
basis stabilizer states.

## Main declarations

- `Papers.arxiv_2501_19261.singlePauli`, `Papers.arxiv_2501_19261.singlePauliMulIdx`,
  `Papers.arxiv_2501_19261.singlePauliMulPhase`,
  `Papers.arxiv_2501_19261.singlePauli_mul_eq`,
  `Papers.arxiv_2501_19261.singlePauliPairPowerTrace`,
  `Papers.arxiv_2501_19261.sum_singlePauliPairPowerTrace`,
  `Papers.arxiv_2501_19261.sum_singlePauliTriplePowerTrace`,
  `Papers.arxiv_2501_19261.sum_singlePauliQuadPowerTrace`:
  single-qubit Pauli basis $\{I_2, X, Y, Z\}$, multiplication table, $k$-th power trace table, and
  2-, 3-, and 4-fold power-trace sum identities.
- `Papers.arxiv_2501_19261.QubitIdx`, `Papers.arxiv_2501_19261.PauliLabel`,
  `Papers.arxiv_2501_19261.qubitTensorProd`, `Papers.arxiv_2501_19261.pauliString`,
  `Papers.arxiv_2501_19261.sum_pauliString_entry_mul`,
  `Papers.arxiv_2501_19261.sum_trace_pauliString_mul_mul`,
  `Papers.arxiv_2501_19261.sum_trace_pauliString_mul_pow`,
  `Papers.arxiv_2501_19261.sum_trace_pauliString_mul3_pow`,
  `Papers.arxiv_2501_19261.sum_trace_pauliString_mul4_pow`:
  $n$-qubit computational basis indices, Pauli string labels, tensor product matrices, $n$-qubit
  Pauli strings, completeness/Parseval identities, and multi-qubit power-trace sum theorems.
- `Papers.arxiv_2501_19261.isPauliGroupElem`, `Papers.arxiv_2501_19261.cliffordGroup`,
  `Papers.arxiv_2501_19261.compBasisState`, `Papers.arxiv_2501_19261.stabilizerStates`:
  the $n$-qubit Pauli group, Clifford normalizer subgroup, computational basis density matrices,
  and pure stabilizer state orbit.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v4`):
  - Section 2.2, Eqs. (3)–(5) (lines 249–266): `isPauliGroupElem`, `cliffordGroup`,
    `compBasisState`, `stabilizerStates`.
  - Appendix C, Eqs. (49)–(58) (lines 1328–1406): `singlePauli`, `singlePauli_mul_eq`,
    `singlePauliPairPowerTrace`, `sum_singlePauliPairPowerTrace`,
    `sum_singlePauliTriplePowerTrace`, `sum_singlePauliQuadPowerTrace`,
    `sum_trace_pauliString_mul_pow`, `sum_trace_pauliString_mul3_pow`,
    `sum_trace_pauliString_mul4_pow`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Single-Qubit Pauli Basis and Single-Qubit Power-Trace Identities -/

/-- The four single-qubit Pauli matrices $\sigma^0 = I_2$, $\sigma^1 = X$, $\sigma^2 = Y$,
and $\sigma^3 = Z$ in $\mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def singlePauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => QuantumInformation.pauliXMat.map Complex.ofReal
  | 2 => QuantumInformation.pauliYMat
  | 3 => QuantumInformation.pauliZMat.map Complex.ofReal

/-- Evaluation of `singlePauli` at index $0$: $\sigma^0 = I_2$. -/
@[simp, grind =]
lemma singlePauli_zero : singlePauli 0 = 1 := by rfl

/-- Evaluation of `singlePauli` at index $1$: $\sigma^1 = X$. -/
@[simp, grind =]
lemma singlePauli_one : singlePauli 1 = QuantumInformation.pauliXMat.map Complex.ofReal := by rfl

/-- Evaluation of `singlePauli` at index $2$: $\sigma^2 = Y$. -/
@[simp, grind =]
lemma singlePauli_two : singlePauli 2 = QuantumInformation.pauliYMat := by rfl

/-- Evaluation of `singlePauli` at index $3$: $\sigma^3 = Z$. -/
@[simp, grind =]
lemma singlePauli_three : singlePauli 3 = QuantumInformation.pauliZMat.map Complex.ofReal := by rfl

/-- Explicit diagonal entries of the four single-qubit Pauli matrices. -/
theorem singlePauli_diag_eq (a : Fin 4) (b : Fin 2) :
    singlePauli a b b =
      if a = 0 then 1 else if a = 3 then (if b = 0 then 1 else -1) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [singlePauli]

/-- Every single-qubit Pauli matrix is Hermitian: $(\sigma^a)^{\dagger} = \sigma^a$. -/
@[simp]
theorem singlePauli_conjTranspose (a : Fin 4) : (singlePauli a)ᴴ = singlePauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [singlePauli]

/-- Every single-qubit Pauli matrix satisfies `Matrix.IsHermitian`. -/
theorem singlePauli_isHermitian (a : Fin 4) : (singlePauli a).IsHermitian :=
  singlePauli_conjTranspose a

/-- Every single-qubit Pauli matrix is an involution: $\sigma^a \sigma^a = I_2$. -/
@[simp]
theorem singlePauli_mul_self (a : Fin 4) : singlePauli a * singlePauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [singlePauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- The square of every single-qubit Pauli matrix is the identity matrix: $(\sigma^a)^2 = I_2$. -/
@[simp]
theorem singlePauli_sq (a : Fin 4) : singlePauli a ^ 2 = 1 := by
  rw [sq, singlePauli_mul_self]

/-- Every single-qubit Pauli matrix belongs to the $2 \times 2$ unitary group $\mathrm{U}(2)$. -/
theorem singlePauli_mem_unitaryGroup (a : Fin 4) :
    singlePauli a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, singlePauli_conjTranspose,
    singlePauli_mul_self]

/-- The trace of $\sigma^a$ equals $2$ for $a = 0$ and $0$ for $a \in \{1, 2, 3\}$. -/
@[simp]
theorem singlePauli_trace (a : Fin 4) :
    (singlePauli a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;> norm_num [singlePauli, Matrix.trace, Fin.sum_univ_two]

/-- Hilbert–Schmidt orthogonality of the single-qubit Pauli basis:
$\mathrm{Tr}(\sigma^a \sigma^b) = 2 \delta_{a,b}$. -/
@[simp]
theorem singlePauli_trace_mul (a b : Fin 4) :
    (singlePauli a * singlePauli b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [singlePauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli index $\gamma \in \mathrm{Fin}\,4$ such that
$\sigma^a \sigma^b = \omega_{a,b} \sigma^\gamma$. -/
@[expose, nolint defsWithUnderscore] def singlePauliMulIdx (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 0, _ => b
  | _, 0 => a
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 1 => 3
  | 2, 3 => 1
  | 3, 1 => 2
  | 3, 2 => 1
  | _, _ => 0

/-- The complex phase factor $\omega_{a,b} \in \{1, i, -i\}$ in the product
$\sigma^a \sigma^b = \omega_{a,b} \sigma^{\gamma(a,b)}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def singlePauliMulPhase (a b : Fin 4) : ℂ :=
  match a.1, b.1 with
  | 1, 2 => Complex.I
  | 2, 3 => Complex.I
  | 3, 1 => Complex.I
  | 2, 1 => -Complex.I
  | 3, 2 => -Complex.I
  | 1, 3 => -Complex.I
  | _, _ => 1

/-- Definitional unfolding of `singlePauliMulIdx`. -/
lemma singlePauliMulIdx_def (a b : Fin 4) :
    singlePauliMulIdx a b =
      match a.1, b.1 with
      | 0, _ => b
      | _, 0 => a
      | 1, 2 => 3
      | 1, 3 => 2
      | 2, 1 => 3
      | 2, 3 => 1
      | 3, 1 => 2
      | 3, 2 => 1
      | _, _ => 0 := by rfl

/-- Definitional unfolding of `singlePauliMulPhase`. -/
lemma singlePauliMulPhase_def (a b : Fin 4) :
    singlePauliMulPhase a b =
      match a.1, b.1 with
      | 1, 2 => Complex.I
      | 2, 3 => Complex.I
      | 3, 1 => Complex.I
      | 2, 1 => -Complex.I
      | 3, 2 => -Complex.I
      | 1, 3 => -Complex.I
      | _, _ => 1 := by rfl

/-- The $4 \times 4$ single-qubit Pauli multiplication table:
$\sigma^a \sigma^b = \omega_{a,b} \sigma^{\gamma(a,b)}$. -/
theorem singlePauli_mul_eq (a b : Fin 4) :
    singlePauli a * singlePauli b =
      singlePauliMulPhase a b • singlePauli (singlePauliMulIdx a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [singlePauli, singlePauliMulPhase, singlePauliMulIdx, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit off-diagonal product entries of the single-qubit Pauli multiplication table:
$X Y = i Z$, $Y X = -i Z$, $X Z = -i Y$, $Z X = i Y$, $Y Z = i X$, and $Z Y = -i X$. -/
theorem singlePauli_mul_offDiag :
    singlePauli 1 * singlePauli 2 = Complex.I • singlePauli 3 ∧
    singlePauli 2 * singlePauli 1 = (-Complex.I) • singlePauli 3 ∧
    singlePauli 1 * singlePauli 3 = (-Complex.I) • singlePauli 2 ∧
    singlePauli 3 * singlePauli 1 = Complex.I • singlePauli 2 ∧
    singlePauli 2 * singlePauli 3 = Complex.I • singlePauli 1 ∧
    singlePauli 3 * singlePauli 2 = (-Complex.I) • singlePauli 1 :=
  ⟨singlePauli_mul_eq 1 2, singlePauli_mul_eq 2 1, singlePauli_mul_eq 1 3,
    singlePauli_mul_eq 3 1, singlePauli_mul_eq 2 3, singlePauli_mul_eq 3 2⟩

/-- Every single-qubit Pauli multiplication phase is a fourth root of unity:
$\omega_{a,b}^4 = 1$. -/
@[simp]
theorem singlePauliMulPhase_pow_four (a b : Fin 4) :
    singlePauliMulPhase a b ^ 4 = 1 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [singlePauliMulPhase, pow_succ]

/-- The fourth power of any single-qubit Pauli matrix is the identity matrix:
$(\sigma^a)^4 = I_2$. -/
@[simp]
theorem singlePauli_pow_four (a : Fin 4) : singlePauli a ^ 4 = 1 := by
  have h : (4 : ℕ) = 2 * 2 := rfl
  rw [h, pow_mul, singlePauli_sq, one_pow]

/-- The even-parity indicator $\delta_{k,\mathrm{even}} = \frac{1 + (-1)^k}{2} \in \mathbb{C}$. -/
@[nolint defsWithUnderscore]
noncomputable def deltaEven (k : ℕ) : ℂ :=
  (1 + (-1 : ℂ) ^ k) / 2

/-- Definitional unfolding of `deltaEven`. -/
lemma deltaEven_def (k : ℕ) : deltaEven k = (1 + (-1 : ℂ) ^ k) / 2 := by rfl

/-- Twice the even-parity indicator equals $1 + (-1)^k$. -/
@[simp]
lemma two_mul_deltaEven (k : ℕ) : 2 * deltaEven k = 1 + (-1 : ℂ) ^ k := by
  unfold deltaEven; ring

/-- Trace of the $k$-th power of a single-qubit Pauli matrix:
$\mathrm{Tr}((\sigma^0)^k) = 2$, and $\mathrm{Tr}((\sigma^\gamma)^k) = 2 \delta_{k,\mathrm{even}}$
for $\gamma \in \{1, 2, 3\}$. -/
theorem singlePauli_pow_trace (a : Fin 4) (k : ℕ) :
    (singlePauli a ^ k).trace = if a = 0 then 2 else 2 * deltaEven k := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hpow : singlePauli a ^ (2 * m) = 1 := by
      rw [pow_mul, singlePauli_sq, one_pow]
    have hdelta : 2 * deltaEven (2 * m) = 2 := by
      rw [two_mul_deltaEven, pow_mul]; norm_num
    rw [hpow, hdelta]
    split_ifs <;> norm_num [Matrix.trace, Fin.sum_univ_two]
  · have hpow : singlePauli a ^ (2 * m + 1) = singlePauli a := by
      rw [pow_add, pow_mul, singlePauli_sq, one_pow, one_mul, pow_one]
    have hdelta : 2 * deltaEven (2 * m + 1) = 0 := by
      rw [two_mul_deltaEven, pow_add, pow_mul]; norm_num
    rw [hpow, hdelta, singlePauli_trace]

/-- The $k$-th power trace $M_{a,b}^{(k)} = \mathrm{Tr}[(\sigma^a \sigma^b)^k]$ of a pair of
single-qubit Pauli matrices. -/
@[nolint defsWithUnderscore]
noncomputable def singlePauliPairPowerTrace (a b : Fin 4) (k : ℕ) : ℂ :=
  ((singlePauli a * singlePauli b) ^ k).trace

/-- Definitional unfolding of `singlePauliPairPowerTrace`. -/
lemma singlePauliPairPowerTrace_def (a b : Fin 4) (k : ℕ) :
    singlePauliPairPowerTrace a b k = ((singlePauli a * singlePauli b) ^ k).trace := by rfl

/-- Closed-form evaluation of the $4 \times 4$ power-trace table
$M_{a,b}^{(k)} = \mathrm{Tr}[(\sigma^a \sigma^b)^k]$ in terms of $\delta_{k,\mathrm{even}}$ and
the fourth-root-of-unity phases $\omega_{a,b}^k \in \{1, (\pm i)^k\}$. -/
theorem singlePauliPairPowerTrace_eq (a b : Fin 4) (k : ℕ) :
    singlePauliPairPowerTrace a b k =
      2 * if a = b then 1 else singlePauliMulPhase a b ^ k * deltaEven k := by
  rw [singlePauliPairPowerTrace_def, singlePauli_mul_eq, smul_pow, Matrix.trace_smul,
    singlePauli_pow_trace, smul_eq_mul]
  have hidx : (singlePauliMulIdx a b = 0) ↔ (a = b) := by
    fin_cases a <;> fin_cases b <;> decide
  have hdiag : a = b → singlePauliMulPhase a b = 1 := by
    fin_cases a <;> fin_cases b <;> simp [singlePauliMulPhase]
  by_cases hab : a = b
  · subst hab
    simp [hidx.mpr rfl, hdiag rfl]
  · simp only [mt hidx.mp hab, hab, ↓reduceIte]
    ring

private def pauliPhaseExp (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 1, 2 => 1
  | 2, 3 => 1
  | 3, 1 => 1
  | 2, 1 => 3
  | 3, 2 => 3
  | 1, 3 => 3
  | _, _ => 0

private lemma singlePauliMulPhase_eq_I_pow (a b : Fin 4) :
    singlePauliMulPhase a b = Complex.I ^ (pauliPhaseExp a b : ℕ) := by
  fin_cases a <;> fin_cases b <;>
    norm_num [singlePauliMulPhase, pauliPhaseExp, pow_succ]

private lemma I_pow_four_eq_one : (Complex.I ^ 4 : ℂ) = 1 := by
  norm_num [pow_succ]

private lemma I_pow_add_fin4 (e₁ e₂ : Fin 4) :
    Complex.I ^ (e₁ : ℕ) * Complex.I ^ (e₂ : ℕ) =
      Complex.I ^ (((e₁ + e₂ : Fin 4) : ℕ)) := by
  fin_cases e₁ <;> fin_cases e₂ <;> norm_num [pow_succ]

private lemma I_pow_smul_singlePauli_mul (e a b : Fin 4) :
    (Complex.I ^ (e : ℕ) • singlePauli a) * singlePauli b =
      Complex.I ^ (((e + pauliPhaseExp a b : Fin 4) : ℕ)) •
        singlePauli (singlePauliMulIdx a b) := by
  rw [smul_mul_assoc, singlePauli_mul_eq, singlePauliMulPhase_eq_I_pow, smul_smul,
    I_pow_add_fin4]

private lemma I_pow_smul_singlePauli_pow_four (e γ : Fin 4) :
    (Complex.I ^ (e : ℕ) • singlePauli γ) ^ 4 = 1 := by
  rw [smul_pow, singlePauli_pow_four, ← pow_mul, mul_comm (e : ℕ) 4, pow_mul,
    I_pow_four_eq_one, one_pow, one_smul]

private lemma pow_eq_pow_mod_four_of_pow_four_eq_one
    {M : Type*} [Monoid M] {x : M} (hx : x ^ 4 = 1) (k : ℕ) :
    x ^ k = x ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

private def pauliTraceRe (e γ r : Fin 4) : ℤ :=
  match r.1 with
  | 0 => 2
  | 1 => if γ = 0 then (if e = 0 then 2 else if e = 2 then -2 else 0) else 0
  | 2 => if e = 0 ∨ e = 2 then 2 else -2
  | _ => if γ = 0 then (if e = 0 then 2 else if e = 2 then -2 else 0) else 0

private def pauliTraceIm (e γ r : Fin 4) : ℤ :=
  match r.1 with
  | 0 => 0
  | 1 => if γ = 0 then (if e = 1 then 2 else if e = 3 then -2 else 0) else 0
  | 2 => 0
  | _ => if γ = 0 then (if e = 1 then -2 else if e = 3 then 2 else 0) else 0

private lemma singlePauli_pow_fin4_trace (γ r : Fin 4) :
    (singlePauli γ ^ (r : ℕ)).trace =
      if r = 0 ∨ r = 2 ∨ γ = 0 then 2 else 0 := by
  fin_cases γ <;> fin_cases r <;>
    norm_num [singlePauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

private lemma trace_I_pow_smul_singlePauli_pow_fin4 (e γ r : Fin 4) :
    ((Complex.I ^ (e : ℕ) • singlePauli γ) ^ (r : ℕ)).trace =
      (pauliTraceRe e γ r : ℂ) + (pauliTraceIm e γ r : ℂ) * Complex.I := by
  rw [smul_pow, Matrix.trace_smul, singlePauli_pow_fin4_trace, smul_eq_mul]
  fin_cases e <;> fin_cases γ <;> fin_cases r <;>
    norm_num [pauliTraceRe, pauliTraceIm, pow_succ] <;> ring

private lemma trace_I_pow_smul_singlePauli_pow (e γ : Fin 4) (k : ℕ) :
    ((Complex.I ^ (e : ℕ) • singlePauli γ) ^ k).trace =
      (pauliTraceRe e γ ⟨k % 4, Nat.mod_lt k (by omega)⟩ : ℂ) +
        (pauliTraceIm e γ ⟨k % 4, Nat.mod_lt k (by omega)⟩ : ℂ) * Complex.I := by
  rw [pow_eq_pow_mod_four_of_pow_four_eq_one (I_pow_smul_singlePauli_pow_four e γ) k]
  exact trace_I_pow_smul_singlePauli_pow_fin4 e γ ⟨k % 4, Nat.mod_lt k (by omega)⟩

private lemma cos_pi_div_two_mul_nat (k : ℕ) :
    Real.cos (Real.pi / 2 * (k : ℝ)) =
      if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0 := by
  have hk : (k : ℝ) = 4 * ((k / 4 : ℕ) : ℝ) + ((k % 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k 4).symm
  have harg : Real.pi / 2 * (k : ℝ) =
      Real.pi / 2 * ((k % 4 : ℕ) : ℝ) + ((k / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hk]; ring
  rw [harg, Real.cos_add_nat_mul_two_pi]
  have hr : k % 4 < 4 := Nat.mod_lt k (by omega)
  interval_cases hmod : k % 4
  · simp
  · norm_num [Real.cos_pi_div_two]
  · have hpi : Real.pi / 2 * ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
    rw [hpi, Real.cos_pi]; norm_num
  · have hpi : Real.pi / 2 * ((3 : ℕ) : ℝ) = Real.pi + Real.pi / 2 := by push_cast; ring
    rw [hpi, Real.cos_add_pi_div_two]; norm_num

private lemma neg_one_pow_nat_eq_mod_four (k : ℕ) :
    (-1 : ℝ) ^ k = if k % 4 = 0 ∨ k % 4 = 2 then 1 else -1 := by
  have h4 : (-1 : ℝ) ^ 4 = 1 := by norm_num
  rw [pow_eq_pow_mod_four_of_pow_four_eq_one h4 k]
  have hr : k % 4 < 4 := Nat.mod_lt k (by omega)
  interval_cases (k % 4) <;> norm_num

private lemma fin4_mod_two_iff (r : Fin 4) : (r : ℕ) % 2 = 1 ↔ (r = 1 ∨ r = 3) := by
  fin_cases r <;> decide

private lemma sum_complex_ofInt_eq {α : Type*} [Fintype α]
    (reFn imFn : α → ℤ) (v : ℤ)
    (hre : ∑ x : α, reFn x = v) (him : ∑ x : α, imFn x = 0) :
    ∑ x : α, ((reFn x : ℂ) + (imFn x : ℂ) * Complex.I) = (v : ℂ) := by
  have hsplit :
      ∑ x : α, ((reFn x : ℂ) + (imFn x : ℂ) * Complex.I) =
        (((∑ x : α, reFn x) : ℤ) : ℂ) + (((∑ x : α, imFn x) : ℤ) : ℂ) * Complex.I := by
    push_cast
    simp [Finset.sum_add_distrib, Finset.sum_mul]
  rw [hsplit, hre, him]
  simp

/-- Single-qubit 2-Pauli power-trace sum identity (exact piecewise form):
$\sum_{a,b} \mathrm{Tr}[(\sigma^a \sigma^b)^k] = 32$ if $4 \mid k$ and $8$ otherwise. -/
theorem sum_singlePauliPairPowerTrace_ite (k : ℕ) :
    ∑ a : Fin 4, ∑ b : Fin 4, ((singlePauli a * singlePauli b) ^ k).trace =
      if 4 ∣ k then 32 else 8 := by
  have hterm (a b : Fin 4) :
      ((singlePauli a * singlePauli b) ^ k).trace =
        (pauliTraceRe (pauliPhaseExp a b) (singlePauliMulIdx a b)
          ⟨k % 4, Nat.mod_lt k (by omega)⟩ : ℂ) +
        (pauliTraceIm (pauliPhaseExp a b) (singlePauliMulIdx a b)
          ⟨k % 4, Nat.mod_lt k (by omega)⟩ : ℂ) * Complex.I := by
    rw [singlePauli_mul_eq, singlePauliMulPhase_eq_I_pow]
    exact trace_I_pow_smul_singlePauli_pow (pauliPhaseExp a b) (singlePauliMulIdx a b) k
  simp_rw [hterm]
  have hr_eq : ∀ r : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4,
        ((pauliTraceRe (pauliPhaseExp a b) (singlePauliMulIdx a b) r : ℂ) +
          (pauliTraceIm (pauliPhaseExp a b) (singlePauliMulIdx a b) r : ℂ) * Complex.I) =
      if r = 0 then 32 else 8 := by
    intro r
    rw [← Fintype.sum_prod_type']
    have hval := sum_complex_ofInt_eq
      (fun p : Fin 4 × Fin 4 ↦ pauliTraceRe (pauliPhaseExp p.1 p.2) (singlePauliMulIdx p.1 p.2) r)
      (fun p : Fin 4 × Fin 4 ↦ pauliTraceIm (pauliPhaseExp p.1 p.2) (singlePauliMulIdx p.1 p.2) r)
      (if r = 0 then 32 else 8)
      (by fin_cases r <;> decide)
      (by fin_cases r <;> decide)
    rw [hval]
    split_ifs <;> norm_num
  rw [hr_eq]
  have hdvd : (4 ∣ k) ↔ (⟨k % 4, Nat.mod_lt k (by omega)⟩ : Fin 4) = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero, Fin.ext_iff]; rfl
  simp only [hdvd]

/-- Single-qubit 2-Pauli power-trace sum identity (trigonometric form):
$\sum_{a,b} \mathrm{Tr}[(\sigma^a \sigma^b)^k] = 14 + 6(-1)^k + 12 \cos(\frac{\pi}{2} k)$. -/
theorem sum_singlePauliPairPowerTrace (k : ℕ) :
    ∑ a : Fin 4, ∑ b : Fin 4, ((singlePauli a * singlePauli b) ^ k).trace =
      ((14 + 6 * (-1 : ℝ) ^ k + 12 * Real.cos (Real.pi / 2 * k) : ℝ) : ℂ) := by
  rw [sum_singlePauliPairPowerTrace_ite, cos_pi_div_two_mul_nat, neg_one_pow_nat_eq_mod_four]
  simp only [Nat.dvd_iff_mod_eq_zero]
  have hr : k % 4 < 4 := Nat.mod_lt k (by omega)
  interval_cases (k % 4) <;> norm_num

/-- Single-qubit 3-Pauli power-trace sum identity (exact piecewise form):
$\sum_{a,b,c} \mathrm{Tr}[(\sigma^a \sigma^b \sigma^c)^k]$ equals $20$ for odd $k$, $128$ when
$4 \mid k$, and $32$ when $k \equiv 2 \pmod 4$. -/
theorem sum_singlePauliTriplePowerTrace_ite (k : ℕ) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      ((singlePauli a * singlePauli b * singlePauli c) ^ k).trace =
      if k % 2 = 1 then 20 else if 4 ∣ k then 128 else 32 := by
  let e₃ (a b c : Fin 4) : Fin 4 :=
    pauliPhaseExp a b + pauliPhaseExp (singlePauliMulIdx a b) c
  let γ₃ (a b c : Fin 4) : Fin 4 :=
    singlePauliMulIdx (singlePauliMulIdx a b) c
  have hterm (a b c : Fin 4) :
      ((singlePauli a * singlePauli b * singlePauli c) ^ k).trace =
        (pauliTraceRe (e₃ a b c) (γ₃ a b c) ⟨k % 4, Nat.mod_lt k (by omega)⟩ : ℂ) +
        (pauliTraceIm (e₃ a b c) (γ₃ a b c) ⟨k % 4, Nat.mod_lt k (by omega)⟩ : ℂ) * Complex.I := by
    have hmul : singlePauli a * singlePauli b * singlePauli c =
        Complex.I ^ ((e₃ a b c : ℕ)) • singlePauli (γ₃ a b c) := by
      rw [singlePauli_mul_eq a b, singlePauliMulPhase_eq_I_pow, I_pow_smul_singlePauli_mul]
    rw [hmul]
    exact trace_I_pow_smul_singlePauli_pow (e₃ a b c) (γ₃ a b c) k
  simp_rw [hterm]
  have hr_eq : ∀ r : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        ((pauliTraceRe (e₃ a b c) (γ₃ a b c) r : ℂ) +
          (pauliTraceIm (e₃ a b c) (γ₃ a b c) r : ℂ) * Complex.I) =
      if r = 1 ∨ r = 3 then 20 else if r = 0 then 128 else 32 := by
    intro r
    simp_rw [← Fintype.sum_prod_type']
    have hval := sum_complex_ofInt_eq
      (fun p : Fin 4 × Fin 4 × Fin 4 ↦ pauliTraceRe (e₃ p.1 p.2.1 p.2.2) (γ₃ p.1 p.2.1 p.2.2) r)
      (fun p : Fin 4 × Fin 4 × Fin 4 ↦ pauliTraceIm (e₃ p.1 p.2.1 p.2.2) (γ₃ p.1 p.2.1 p.2.2) r)
      (if r = 1 ∨ r = 3 then 20 else if r = 0 then 128 else 32)
      (by simp_rw [Fintype.sum_prod_type]; fin_cases r <;> decide)
      (by simp_rw [Fintype.sum_prod_type]; fin_cases r <;> decide)
    rw [hval]
    split_ifs <;> norm_num
  rw [hr_eq]
  have hdvd : (4 ∣ k) ↔ (⟨k % 4, Nat.mod_lt k (by omega)⟩ : Fin 4) = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero, Fin.ext_iff]; rfl
  have hodd : (k % 2 = 1) ↔
      ((⟨k % 4, Nat.mod_lt k (by omega)⟩ : Fin 4) = 1 ∨
        (⟨k % 4, Nat.mod_lt k (by omega)⟩ : Fin 4) = 3) := by
    rw [← Nat.mod_mod_of_dvd k (by decide : 2 ∣ 4)]
    exact fin4_mod_two_iff ⟨k % 4, Nat.mod_lt k (by omega)⟩
  simp only [hdvd, hodd]

/-- Single-qubit 3-Pauli power-trace sum identity (trigonometric form):
$\sum_{a,b,c} \mathrm{Tr}[(\sigma^a \sigma^b \sigma^c)^k] =
50 + 30(-1)^k + 48 \cos(\frac{\pi}{2} k)$. -/
theorem sum_singlePauliTriplePowerTrace (k : ℕ) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      ((singlePauli a * singlePauli b * singlePauli c) ^ k).trace =
      ((50 + 30 * (-1 : ℝ) ^ k + 48 * Real.cos (Real.pi / 2 * k) : ℝ) : ℂ) := by
  rw [sum_singlePauliTriplePowerTrace_ite, cos_pi_div_two_mul_nat, neg_one_pow_nat_eq_mod_four]
  simp only [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd k (by decide : 2 ∣ 4)]
  have hr : k % 4 < 4 := Nat.mod_lt k (by omega)
  interval_cases (k % 4) <;> norm_num

/-- Single-qubit 4-Pauli power-trace sum identity (exact piecewise form):
$\sum_{a,b,c,d} \mathrm{Tr}[(\sigma^a \sigma^b \sigma^c \sigma^d)^k]$ equals $56$ for odd $k$,
$512$ when $4 \mid k$, and $32$ when $k \equiv 2 \pmod 4$. -/
theorem sum_singlePauliQuadPowerTrace_ite (k : ℕ) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ((singlePauli a * singlePauli b * singlePauli c * singlePauli d) ^ k).trace =
      if k % 2 = 1 then 56 else if 4 ∣ k then 512 else 32 := by
  let e₃ (a b c : Fin 4) : Fin 4 :=
    pauliPhaseExp a b + pauliPhaseExp (singlePauliMulIdx a b) c
  let γ₃ (a b c : Fin 4) : Fin 4 :=
    singlePauliMulIdx (singlePauliMulIdx a b) c
  let e₄ (a b c d : Fin 4) : Fin 4 :=
    e₃ a b c + pauliPhaseExp (γ₃ a b c) d
  let γ₄ (a b c d : Fin 4) : Fin 4 :=
    singlePauliMulIdx (γ₃ a b c) d
  have hterm (a b c d : Fin 4) :
      ((singlePauli a * singlePauli b * singlePauli c * singlePauli d) ^ k).trace =
        (pauliTraceRe (e₄ a b c d) (γ₄ a b c d) ⟨k % 4, Nat.mod_lt k (by omega)⟩ : ℂ) +
        (pauliTraceIm (e₄ a b c d) (γ₄ a b c d) ⟨k % 4, Nat.mod_lt k (by omega)⟩ : ℂ) *
          Complex.I := by
    have hmul : singlePauli a * singlePauli b * singlePauli c * singlePauli d =
        Complex.I ^ ((e₄ a b c d : ℕ)) • singlePauli (γ₄ a b c d) := by
      rw [singlePauli_mul_eq a b, singlePauliMulPhase_eq_I_pow,
        I_pow_smul_singlePauli_mul, I_pow_smul_singlePauli_mul]
    rw [hmul]
    exact trace_I_pow_smul_singlePauli_pow (e₄ a b c d) (γ₄ a b c d) k
  simp_rw [hterm]
  have hr_eq : ∀ r : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ((pauliTraceRe (e₄ a b c d) (γ₄ a b c d) r : ℂ) +
          (pauliTraceIm (e₄ a b c d) (γ₄ a b c d) r : ℂ) * Complex.I) =
      if r = 1 ∨ r = 3 then 56 else if r = 0 then 512 else 32 := by
    intro r
    simp_rw [← Fintype.sum_prod_type']
    have hval := sum_complex_ofInt_eq
      (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
        pauliTraceRe (e₄ p.1 p.2.1 p.2.2.1 p.2.2.2) (γ₄ p.1 p.2.1 p.2.2.1 p.2.2.2) r)
      (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
        pauliTraceIm (e₄ p.1 p.2.1 p.2.2.1 p.2.2.2) (γ₄ p.1 p.2.1 p.2.2.1 p.2.2.2) r)
      (if r = 1 ∨ r = 3 then 56 else if r = 0 then 512 else 32)
      (by simp_rw [Fintype.sum_prod_type]; fin_cases r <;> decide)
      (by simp_rw [Fintype.sum_prod_type]; fin_cases r <;> decide)
    rw [hval]
    split_ifs <;> norm_num
  rw [hr_eq]
  have hdvd : (4 ∣ k) ↔ (⟨k % 4, Nat.mod_lt k (by omega)⟩ : Fin 4) = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero, Fin.ext_iff]; rfl
  have hodd : (k % 2 = 1) ↔
      ((⟨k % 4, Nat.mod_lt k (by omega)⟩ : Fin 4) = 1 ∨
        (⟨k % 4, Nat.mod_lt k (by omega)⟩ : Fin 4) = 3) := by
    rw [← Nat.mod_mod_of_dvd k (by decide : 2 ∣ 4)]
    exact fin4_mod_two_iff ⟨k % 4, Nat.mod_lt k (by omega)⟩
  simp only [hdvd, hodd]

/-- Single-qubit 4-Pauli power-trace sum identity (trigonometric form):
$\sum_{a,b,c,d} \mathrm{Tr}[(\sigma^a \sigma^b \sigma^c \sigma^d)^k] =
164 + 108(-1)^k + 240 \cos(\frac{\pi}{2} k)$. -/
theorem sum_singlePauliQuadPowerTrace (k : ℕ) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ((singlePauli a * singlePauli b * singlePauli c * singlePauli d) ^ k).trace =
      ((164 + 108 * (-1 : ℝ) ^ k + 240 * Real.cos (Real.pi / 2 * k) : ℝ) : ℂ) := by
  rw [sum_singlePauliQuadPowerTrace_ite, cos_pi_div_two_mul_nat, neg_one_pow_nat_eq_mod_four]
  simp only [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd k (by decide : 2 ∣ 4)]
  have hr : k % 4 < 4 := Nat.mod_lt k (by omega)
  interval_cases (k % 4) <;> norm_num

/-! ### Part 2: Multi-Qubit Pauli Strings, Power Traces, and Completeness -/

/-- The $n$-qubit computational basis index type $\mathrm{Fin}\,n \to \mathrm{Fin}\,2$ of
cardinality $d = 2^n$. -/
@[nolint defsWithUnderscore]
abbrev QubitIdx (n : ℕ) : Type := Fin n → Fin 2

/-- The $n$-qubit Pauli string label type $\mathrm{Fin}\,n \to \mathrm{Fin}\,4$ of
cardinality $d^2 = 4^n$. -/
@[nolint defsWithUnderscore]
abbrev PauliLabel (n : ℕ) : Type := Fin n → Fin 4

/-- The cardinality of the $n$-qubit computational basis index type is $2^n$. -/
theorem card_qubitIdx (n : ℕ) : Fintype.card (QubitIdx n) = 2 ^ n := by
  simp [QubitIdx]

/-- The cardinality of the $n$-qubit Pauli string label type is $4^n$. -/
theorem card_pauliLabel (n : ℕ) : Fintype.card (PauliLabel n) = 4 ^ n := by
  simp [PauliLabel]

/-- The $n$-qubit tensor product $\bigotimes_{i=0}^{n-1} A_i$ of a family of single-qubit
matrices $A : \mathrm{Fin}\,n \to \mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
@[expose, nolint defsWithUnderscore]
def qubitTensorProd {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  Matrix.of fun x y ↦ ∏ i : Fin n, A i (x i) (y i)

/-- Definitional unfolding of `qubitTensorProd`. -/
lemma qubitTensorProd_def {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    qubitTensorProd A = Matrix.of fun x y ↦ ∏ i : Fin n, A i (x i) (y i) := by rfl

/-- Entrywise evaluation of `qubitTensorProd`. -/
@[simp, grind =]
lemma qubitTensorProd_apply {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (x y : QubitIdx n) :
    qubitTensorProd A x y = ∏ i : Fin n, A i (x i) (y i) := by rfl

/-- The $n$-qubit tensor product of identity matrices is the $2^n \times 2^n$ identity matrix. -/
@[simp]
theorem qubitTensorProd_one {n : ℕ} :
    qubitTensorProd (fun _ : Fin n ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [qubitTensorProd_apply, Matrix.one_apply, Fintype.prod_boole, ← funext_iff]

/-- Multiplicativity of the $n$-qubit tensor product:
$(\bigotimes_i A_i)(\bigotimes_i B_i) = \bigotimes_i (A_i B_i)$. -/
theorem qubitTensorProd_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    qubitTensorProd A * qubitTensorProd B = qubitTensorProd (fun i ↦ A i * B i) := by
  ext x y
  simp only [qubitTensorProd_apply, Matrix.mul_apply, Fintype.prod_sum, ← Finset.prod_mul_distrib]

/-- Power homomorphism property of the $n$-qubit tensor product:
$(\bigotimes_i A_i)^k = \bigotimes_i A_i^k$. -/
theorem qubitTensorProd_pow {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    qubitTensorProd A ^ k = qubitTensorProd (fun i ↦ A i ^ k) := by
  induction k with
  | zero => simp [qubitTensorProd_one]
  | succ k ih => simp [pow_succ, ih, qubitTensorProd_mul]

/-- Conjugate-transpose of an $n$-qubit tensor product:
$(\bigotimes_i A_i)^{\dagger} = \bigotimes_i A_i^{\dagger}$. -/
@[simp]
theorem qubitTensorProd_conjTranspose {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitTensorProd A)ᴴ = qubitTensorProd (fun i ↦ (A i)ᴴ) := by
  ext x y
  simp [qubitTensorProd_apply, star_prod]

/-- Sitewise scalar multiplication of an $n$-qubit tensor product factors out the product of the
scalars: $\bigotimes_i (c_i A_i) = (\prod_i c_i) \bigotimes_i A_i$. -/
theorem qubitTensorProd_smul {n : ℕ} (c : Fin n → ℂ)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    qubitTensorProd (fun i ↦ c i • A i) = (∏ i : Fin n, c i) • qubitTensorProd A := by
  ext x y
  simp [qubitTensorProd_apply, Finset.prod_mul_distrib]

/-- Trace of an $n$-qubit tensor product:
$\mathrm{Tr}(\bigotimes_i A_i) = \prod_i \mathrm{Tr}(A_i)$. -/
@[simp]
theorem qubitTensorProd_trace {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitTensorProd A).trace = ∏ i : Fin n, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, qubitTensorProd_apply]
  exact (Fintype.prod_sum fun (i : Fin n) (b : Fin 2) ↦ A i b b).symm

/-- The $n$-qubit Pauli string $P_\alpha = \bigotimes_{i=0}^{n-1} \sigma^{\alpha_i}$ for
$\alpha \in \mathrm{PauliLabel}\,n$. -/
@[expose, nolint defsWithUnderscore] noncomputable def pauliString {n : ℕ} (α : PauliLabel n) :
    Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  qubitTensorProd (fun i ↦ singlePauli (α i))

/-- Definitional unfolding of `pauliString`. -/
lemma pauliString_def {n : ℕ} (α : PauliLabel n) :
    pauliString α = qubitTensorProd (fun i ↦ singlePauli (α i)) := by rfl

/-- Entrywise evaluation of an $n$-qubit Pauli string $P_\alpha$. -/
@[simp, grind =]
lemma pauliString_apply {n : ℕ} (α : PauliLabel n) (x y : QubitIdx n) :
    pauliString α x y = ∏ i : Fin n, singlePauli (α i) (x i) (y i) := by rfl

/-- The all-zero Pauli label $0$ gives the $2^n \times 2^n$ identity matrix $I_{2^n}$. -/
@[simp]
theorem pauliString_zero {n : ℕ} : pauliString (0 : PauliLabel n) = 1 := by
  simp [pauliString, qubitTensorProd_one]

/-- Every $n$-qubit Pauli string is Hermitian: $P_\alpha^{\dagger} = P_\alpha$. -/
@[simp]
theorem pauliString_conjTranspose {n : ℕ} (α : PauliLabel n) :
    (pauliString α)ᴴ = pauliString α := by
  simp [pauliString, qubitTensorProd_conjTranspose, singlePauli_conjTranspose]

/-- Every $n$-qubit Pauli string satisfies `Matrix.IsHermitian`. -/
theorem pauliString_isHermitian {n : ℕ} (α : PauliLabel n) :
    (pauliString α).IsHermitian :=
  pauliString_conjTranspose α

/-- Every $n$-qubit Pauli string is an involution: $P_\alpha P_\alpha = I_{2^n}$. -/
@[simp]
theorem pauliString_mul_self {n : ℕ} (α : PauliLabel n) :
    pauliString α * pauliString α = 1 := by
  rw [pauliString, qubitTensorProd_mul]
  simp [singlePauli_mul_self, qubitTensorProd_one]

/-- Every $n$-qubit Pauli string belongs to the unitary group $\mathrm{U}(2^n)$. -/
theorem pauliString_mem_unitaryGroup {n : ℕ} (α : PauliLabel n) :
    pauliString α ∈ Matrix.unitaryGroup (QubitIdx n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliString_conjTranspose,
    pauliString_mul_self]

/-- The trace of an $n$-qubit Pauli string $P_\alpha$ equals $2^n$ if $\alpha = 0$ and $0$
otherwise. -/
@[simp]
theorem pauliString_trace {n : ℕ} (α : PauliLabel n) :
    (pauliString α).trace = if α = 0 then (2 : ℂ) ^ n else 0 := by
  rw [pauliString, qubitTensorProd_trace]
  simp only [singlePauli_trace]
  by_cases hα : α = 0
  · subst hα
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra! h
      exact hα (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h ↦ absurd h hi)

/-- Hilbert–Schmidt orthogonality of $n$-qubit Pauli strings:
$\mathrm{Tr}(P_\alpha P_\beta) = 2^n \delta_{\alpha,\beta}$. -/
@[simp]
theorem pauliString_trace_mul {n : ℕ} (α β : PauliLabel n) :
    (pauliString α * pauliString β).trace = if α = β then (2 : ℂ) ^ n else 0 := by
  rw [pauliString, pauliString, qubitTensorProd_mul, qubitTensorProd_trace]
  simp only [singlePauli_trace_mul]
  by_cases h : α = β
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
      by_contra! h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun heq ↦ absurd heq hi)

/-- Explicit multiplication law for two $n$-qubit Pauli strings:
$P_\alpha P_\beta = (\prod_i \omega_{\alpha_i, \beta_i}) P_{\gamma(\alpha, \beta)}$. -/
theorem pauliString_mul_eq {n : ℕ} (α β : PauliLabel n) :
    pauliString α * pauliString β =
      (∏ i : Fin n, singlePauliMulPhase (α i) (β i)) •
        pauliString (fun i ↦ singlePauliMulIdx (α i) (β i)) := by
  rw [pauliString, pauliString, qubitTensorProd_mul]
  simp_rw [singlePauli_mul_eq]
  rw [qubitTensorProd_smul, pauliString]

private lemma sum_pauliLabel_prod_eq {n : ℕ} (f : Fin n → Fin 4 → ℂ) :
    ∑ α : PauliLabel n, ∏ i : Fin n, f i (α i) = ∏ i : Fin n, ∑ a : Fin 4, f i a :=
  (Fintype.prod_sum f).symm

private lemma sum_pauliLabel2_prod_eq {n : ℕ} (f : Fin 4 → Fin 4 → ℂ) :
    ∑ α : PauliLabel n, ∑ β : PauliLabel n, ∏ i : Fin n, f (α i) (β i) =
      (∑ a : Fin 4, ∑ b : Fin 4, f a b) ^ n := by
  calc
    ∑ α : PauliLabel n, ∑ β : PauliLabel n, ∏ i : Fin n, f (α i) (β i)
        = ∑ α : PauliLabel n, ∏ i : Fin n, ∑ b : Fin 4, f (α i) b := by
      refine Finset.sum_congr rfl fun α _ ↦ sum_pauliLabel_prod_eq (fun i b ↦ f (α i) b)
    _ = ∏ _i : Fin n, ∑ a : Fin 4, ∑ b : Fin 4, f a b :=
      sum_pauliLabel_prod_eq (fun _ a ↦ ∑ b : Fin 4, f a b)
    _ = (∑ a : Fin 4, ∑ b : Fin 4, f a b) ^ n := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma sum_pauliLabel3_prod_eq {n : ℕ} (f : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ α : PauliLabel n, ∑ β : PauliLabel n, ∑ γ : PauliLabel n,
        ∏ i : Fin n, f (α i) (β i) (γ i) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c) ^ n := by
  calc
    ∑ α : PauliLabel n, ∑ β : PauliLabel n, ∑ γ : PauliLabel n,
        ∏ i : Fin n, f (α i) (β i) (γ i)
        = ∑ α : PauliLabel n, ∑ β : PauliLabel n,
            ∏ i : Fin n, ∑ c : Fin 4, f (α i) (β i) c := by
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        sum_pauliLabel_prod_eq (fun i c ↦ f (α i) (β i) c)
    _ = (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c) ^ n :=
      sum_pauliLabel2_prod_eq (fun a b ↦ ∑ c : Fin 4, f a b c)

private lemma sum_pauliLabel4_prod_eq {n : ℕ} (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ α : PauliLabel n, ∑ β : PauliLabel n, ∑ γ : PauliLabel n, ∑ δ : PauliLabel n,
        ∏ i : Fin n, f (α i) (β i) (γ i) (δ i) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d) ^ n := by
  calc
    ∑ α : PauliLabel n, ∑ β : PauliLabel n, ∑ γ : PauliLabel n, ∑ δ : PauliLabel n,
        ∏ i : Fin n, f (α i) (β i) (γ i) (δ i)
        = ∑ α : PauliLabel n, ∑ β : PauliLabel n, ∑ γ : PauliLabel n,
            ∏ i : Fin n, ∑ d : Fin 4, f (α i) (β i) (γ i) d := by
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun γ _ ↦ sum_pauliLabel_prod_eq (fun i d ↦ f (α i) (β i) (γ i) d)
    _ = (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d) ^ n :=
      sum_pauliLabel3_prod_eq (fun a b c ↦ ∑ d : Fin 4, f a b c d)

/-- Multi-qubit 2-Pauli power-trace sum theorem (trigonometric form):
$\sum_{\alpha,\beta} \mathrm{Tr}[(P_\alpha P_\beta)^k] =
(14 + 6(-1)^k + 12 \cos(\frac{\pi}{2} k))^n$. -/
theorem sum_trace_pauliString_mul_pow_trig (n k : ℕ) :
    ∑ α : PauliLabel n, ∑ β : PauliLabel n, ((pauliString α * pauliString β) ^ k).trace =
      (((14 + 6 * (-1 : ℝ) ^ k + 12 * Real.cos (Real.pi / 2 * k)) ^ n : ℝ) : ℂ) := by
  have hprod (α β : PauliLabel n) :
      ((pauliString α * pauliString β) ^ k).trace =
        ∏ i : Fin n, ((singlePauli (α i) * singlePauli (β i)) ^ k).trace := by
    rw [pauliString, pauliString, qubitTensorProd_mul, qubitTensorProd_pow, qubitTensorProd_trace]
  simp_rw [hprod]
  rw [sum_pauliLabel2_prod_eq (fun a b ↦ ((singlePauli a * singlePauli b) ^ k).trace),
    sum_singlePauliPairPowerTrace]
  push_cast
  rfl

/-- Multi-qubit 2-Pauli power-trace sum theorem (exact piecewise form):
$\sum_{\alpha,\beta} \mathrm{Tr}[(P_\alpha P_\beta)^k] = (2^n)^5$ if $4 \mid k$ and $(2^n)^3$
otherwise. -/
theorem sum_trace_pauliString_mul_pow (n k : ℕ) :
    ∑ α : PauliLabel n, ∑ β : PauliLabel n, ((pauliString α * pauliString β) ^ k).trace =
      if 4 ∣ k then ((2 : ℂ) ^ n) ^ 5 else ((2 : ℂ) ^ n) ^ 3 := by
  have hprod (α β : PauliLabel n) :
      ((pauliString α * pauliString β) ^ k).trace =
        ∏ i : Fin n, ((singlePauli (α i) * singlePauli (β i)) ^ k).trace := by
    rw [pauliString, pauliString, qubitTensorProd_mul, qubitTensorProd_pow, qubitTensorProd_trace]
  simp_rw [hprod]
  rw [sum_pauliLabel2_prod_eq (fun a b ↦ ((singlePauli a * singlePauli b) ^ k).trace),
    sum_singlePauliPairPowerTrace_ite]
  split_ifs
  · rw [← pow_mul, mul_comm n 5, pow_mul]; norm_num
  · rw [← pow_mul, mul_comm n 3, pow_mul]; norm_num

/-- Multi-qubit 3-Pauli power-trace sum theorem (trigonometric form):
$\sum_{\alpha,\beta,\gamma} \mathrm{Tr}[(P_\alpha P_\beta P_\gamma)^k] =
(50 + 30(-1)^k + 48 \cos(\frac{\pi}{2} k))^n$. -/
theorem sum_trace_pauliString_mul3_pow_trig (n k : ℕ) :
    ∑ α : PauliLabel n, ∑ β : PauliLabel n, ∑ γ : PauliLabel n,
      ((pauliString α * pauliString β * pauliString γ) ^ k).trace =
      (((50 + 30 * (-1 : ℝ) ^ k + 48 * Real.cos (Real.pi / 2 * k)) ^ n : ℝ) : ℂ) := by
  have hprod (α β γ : PauliLabel n) :
      ((pauliString α * pauliString β * pauliString γ) ^ k).trace =
        ∏ i : Fin n, ((singlePauli (α i) * singlePauli (β i) * singlePauli (γ i)) ^ k).trace := by
    rw [pauliString, pauliString, pauliString, qubitTensorProd_mul, qubitTensorProd_mul,
      qubitTensorProd_pow, qubitTensorProd_trace]
  simp_rw [hprod]
  rw [sum_pauliLabel3_prod_eq
    (fun a b c ↦ ((singlePauli a * singlePauli b * singlePauli c) ^ k).trace),
    sum_singlePauliTriplePowerTrace]
  push_cast
  rfl

/-- Multi-qubit 3-Pauli power-trace sum theorem (exact piecewise form):
$\sum_{\alpha,\beta,\gamma} \mathrm{Tr}[(P_\alpha P_\beta P_\gamma)^k]$ equals $(2^n)^2 \cdot 5^n$
for odd $k$, $(2^n)^7$ when $4 \mid k$, and $(2^n)^5$ otherwise. -/
theorem sum_trace_pauliString_mul3_pow (n k : ℕ) :
    ∑ α : PauliLabel n, ∑ β : PauliLabel n, ∑ γ : PauliLabel n,
      ((pauliString α * pauliString β * pauliString γ) ^ k).trace =
      if k % 2 = 1 then ((2 : ℂ) ^ n) ^ 2 * (5 : ℂ) ^ n
      else if 4 ∣ k then ((2 : ℂ) ^ n) ^ 7 else ((2 : ℂ) ^ n) ^ 5 := by
  have hprod (α β γ : PauliLabel n) :
      ((pauliString α * pauliString β * pauliString γ) ^ k).trace =
        ∏ i : Fin n, ((singlePauli (α i) * singlePauli (β i) * singlePauli (γ i)) ^ k).trace := by
    rw [pauliString, pauliString, pauliString, qubitTensorProd_mul, qubitTensorProd_mul,
      qubitTensorProd_pow, qubitTensorProd_trace]
  simp_rw [hprod]
  rw [sum_pauliLabel3_prod_eq
    (fun a b c ↦ ((singlePauli a * singlePauli b * singlePauli c) ^ k).trace),
    sum_singlePauliTriplePowerTrace_ite]
  split_ifs
  · rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num
  · rw [← pow_mul, mul_comm n 7, pow_mul]; norm_num
  · rw [← pow_mul, mul_comm n 5, pow_mul]; norm_num

/-- Multi-qubit 4-Pauli power-trace sum theorem (trigonometric form):
$\sum_{\alpha,\beta,\gamma,\delta} \mathrm{Tr}[(P_\alpha P_\beta P_\gamma P_\delta)^k] =
(164 + 108(-1)^k + 240 \cos(\frac{\pi}{2} k))^n$. -/
theorem sum_trace_pauliString_mul4_pow_trig (n k : ℕ) :
    ∑ α : PauliLabel n, ∑ β : PauliLabel n, ∑ γ : PauliLabel n, ∑ δ : PauliLabel n,
      ((pauliString α * pauliString β * pauliString γ * pauliString δ) ^ k).trace =
      (((164 + 108 * (-1 : ℝ) ^ k + 240 * Real.cos (Real.pi / 2 * k)) ^ n : ℝ) : ℂ) := by
  have hprod (α β γ δ : PauliLabel n) :
      ((pauliString α * pauliString β * pauliString γ * pauliString δ) ^ k).trace =
        ∏ i : Fin n,
          ((singlePauli (α i) * singlePauli (β i) *
            singlePauli (γ i) * singlePauli (δ i)) ^ k).trace := by
    rw [pauliString, pauliString, pauliString, pauliString, qubitTensorProd_mul,
      qubitTensorProd_mul, qubitTensorProd_mul, qubitTensorProd_pow, qubitTensorProd_trace]
  simp_rw [hprod]
  rw [sum_pauliLabel4_prod_eq
    (fun a b c d ↦ ((singlePauli a * singlePauli b * singlePauli c * singlePauli d) ^ k).trace),
    sum_singlePauliQuadPowerTrace]
  push_cast
  rfl

/-- Multi-qubit 4-Pauli power-trace sum theorem (exact piecewise form):
$\sum_{\alpha,\beta,\gamma,\delta} \mathrm{Tr}[(P_\alpha P_\beta P_\gamma P_\delta)^k]$ equals
$(2^n)^3 \cdot 7^n$ for odd $k$, $(2^n)^9$ when $4 \mid k$, and $(2^n)^5$ otherwise. -/
theorem sum_trace_pauliString_mul4_pow (n k : ℕ) :
    ∑ α : PauliLabel n, ∑ β : PauliLabel n, ∑ γ : PauliLabel n, ∑ δ : PauliLabel n,
      ((pauliString α * pauliString β * pauliString γ * pauliString δ) ^ k).trace =
      if k % 2 = 1 then ((2 : ℂ) ^ n) ^ 3 * (7 : ℂ) ^ n
      else if 4 ∣ k then ((2 : ℂ) ^ n) ^ 9 else ((2 : ℂ) ^ n) ^ 5 := by
  have hprod (α β γ δ : PauliLabel n) :
      ((pauliString α * pauliString β * pauliString γ * pauliString δ) ^ k).trace =
        ∏ i : Fin n,
          ((singlePauli (α i) * singlePauli (β i) *
            singlePauli (γ i) * singlePauli (δ i)) ^ k).trace := by
    rw [pauliString, pauliString, pauliString, pauliString, qubitTensorProd_mul,
      qubitTensorProd_mul, qubitTensorProd_mul, qubitTensorProd_pow, qubitTensorProd_trace]
  simp_rw [hprod]
  rw [sum_pauliLabel4_prod_eq
    (fun a b c d ↦ ((singlePauli a * singlePauli b * singlePauli c * singlePauli d) ^ k).trace),
    sum_singlePauliQuadPowerTrace_ite]
  split_ifs
  · rw [← pow_mul, mul_comm n 3, pow_mul, ← mul_pow]; norm_num
  · rw [← pow_mul, mul_comm n 9, pow_mul]; norm_num
  · rw [← pow_mul, mul_comm n 5, pow_mul]; norm_num

private lemma sum_singlePauli_entry_mul (x₀ y₀ u₀ v₀ : Fin 2) :
    ∑ a : Fin 4, singlePauli a x₀ y₀ * singlePauli a u₀ v₀ =
      if x₀ = v₀ ∧ y₀ = u₀ then 2 else 0 := by
  fin_cases x₀ <;> fin_cases y₀ <;> fin_cases u₀ <;> fin_cases v₀ <;>
    norm_num [singlePauli, Fin.sum_univ_four]

/-- Entrywise completeness (swap decomposition) of the $n$-qubit Pauli basis:
$\sum_\alpha (P_\alpha)_{x,y} (P_\alpha)_{u,v} = 2^n \delta_{x,v} \delta_{y,u}$. -/
theorem sum_pauliString_entry_mul {n : ℕ} (x y u v : QubitIdx n) :
    ∑ α : PauliLabel n, pauliString α x y * pauliString α u v =
      if x = v ∧ y = u then (2 : ℂ) ^ n else 0 := by
  have hprod (α : PauliLabel n) :
      pauliString α x y * pauliString α u v =
        ∏ i : Fin n, (singlePauli (α i) (x i) (y i) * singlePauli (α i) (u i) (v i)) := by
    simp [pauliString_apply, Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [sum_pauliLabel_prod_eq (fun i a ↦ singlePauli a (x i) (y i) * singlePauli a (u i) (v i))]
  simp_rw [sum_singlePauli_entry_mul]
  by_cases h : x = v ∧ y = u
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    have hex : ∃ i : Fin n, ¬(x i = v i ∧ y i = u i) := by
      by_contra! hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun heq ↦ absurd heq hi)

/-- Bilinear Pauli completeness identity for arbitrary $n$-qubit matrices $A, B$:
$\sum_\alpha \mathrm{Tr}(P_\alpha A) \mathrm{Tr}(P_\alpha B) = 2^n \mathrm{Tr}(A B)$. -/
theorem sum_trace_pauliString_mul_mul {n : ℕ}
    (A B : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    ∑ α : PauliLabel n, (pauliString α * A).trace * (pauliString α * B).trace =
      (2 : ℂ) ^ n * (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  calc
    ∑ α : PauliLabel n,
        (∑ x : QubitIdx n, ∑ y : QubitIdx n, pauliString α x y * A y x) *
          (∑ u : QubitIdx n, ∑ v : QubitIdx n, pauliString α u v * B v u)
        = ∑ x : QubitIdx n, ∑ y : QubitIdx n, ∑ u : QubitIdx n, ∑ v : QubitIdx n,
            (∑ α : PauliLabel n, pauliString α x y * pauliString α u v) * (A y x * B v u) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    _ = (2 : ℂ) ^ n * ∑ x : QubitIdx n, ∑ y : QubitIdx n, A x y * B y x := by
      simp_rw [sum_pauliString_entry_mul]
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hinner :
          ∑ u : QubitIdx n, ∑ v : QubitIdx n,
            (if x = v ∧ y = u then (2 : ℂ) ^ n else 0) * (A y x * B v u) =
            (2 : ℂ) ^ n * (A y x * B x y) := by
        simp [ite_mul, zero_mul, ite_and]
      exact hinner

/-- Pauli Parseval / completeness identity for any $n$-qubit matrix $A$:
$\sum_\alpha \mathrm{Tr}(P_\alpha A) \mathrm{Tr}(P_\alpha A^{\dagger}) =
2^n \mathrm{Tr}(A A^{\dagger})$. -/
theorem sum_trace_pauliString_mul_conjTranspose {n : ℕ}
    (A : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    ∑ α : PauliLabel n, (pauliString α * A).trace * (pauliString α * Aᴴ).trace =
      (2 : ℂ) ^ n * (A * Aᴴ).trace :=
  sum_trace_pauliString_mul_mul A Aᴴ

/-! ### Part 3: Pauli Group, Clifford Group, and Pure Stabilizer States -/

/-- Predicate characterizing elements of the $n$-qubit Pauli group
$\tilde{\mathcal{P}}_n = \{\pm 1, \pm i\} \times \{I_2, X, Y, Z\}^{\otimes n}$: matrices of the
form $U = \omega P_\alpha$ with $\omega^4 = 1$ and $\alpha \in \mathrm{PauliLabel}\,n$. -/
@[expose, nolint defsWithUnderscore]
def isPauliGroupElem {n : ℕ} (U : Matrix (QubitIdx n) (QubitIdx n) ℂ) : Prop :=
  ∃ (ω : ℂ) (α : PauliLabel n), ω ^ 4 = 1 ∧ U = ω • pauliString α

/-- Unfolding characterization of `isPauliGroupElem`. -/
@[simp, grind =]
lemma isPauliGroupElem_iff {n : ℕ} (U : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    isPauliGroupElem U ↔ ∃ (ω : ℂ) (α : PauliLabel n), ω ^ 4 = 1 ∧ U = ω • pauliString α :=
  Iff.rfl

/-- Every $n$-qubit Pauli string $P_\alpha$ belongs to the $n$-qubit Pauli group
$\tilde{\mathcal{P}}_n$. -/
theorem isPauliGroupElem_pauliString {n : ℕ} (α : PauliLabel n) :
    isPauliGroupElem (pauliString α) :=
  ⟨1, α, one_pow 4, (one_smul ℂ (pauliString α)).symm⟩

/-- The identity matrix belongs to the $n$-qubit Pauli group $\tilde{\mathcal{P}}_n$. -/
theorem isPauliGroupElem_one {n : ℕ} :
    isPauliGroupElem (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) := by
  rw [← pauliString_zero]
  exact isPauliGroupElem_pauliString 0

/-- The $n$-qubit Pauli group $\tilde{\mathcal{P}}_n$ is closed under matrix multiplication. -/
theorem isPauliGroupElem_mul {n : ℕ} {U V : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hU : isPauliGroupElem U) (hV : isPauliGroupElem V) :
    isPauliGroupElem (U * V) := by
  rcases hU with ⟨ω₁, α, hω₁, rfl⟩
  rcases hV with ⟨ω₂, β, hω₂, rfl⟩
  refine ⟨ω₁ * ω₂ * ∏ i : Fin n, singlePauliMulPhase (α i) (β i),
    fun i ↦ singlePauliMulIdx (α i) (β i), ?_, ?_⟩
  · rw [mul_pow, mul_pow, hω₁, hω₂, one_mul, one_mul, ← Finset.prod_pow]
    simp [singlePauliMulPhase_pow_four]
  · rw [smul_mul_smul_comm, pauliString_mul_eq, smul_smul]

/-- The $n$-qubit Clifford group $\mathcal{C}(2^n)$ defined as the normalizer of the $n$-qubit
Pauli group $\tilde{\mathcal{P}}_n$ inside the unitary group $\mathrm{U}(2^n)$. -/
@[expose, nolint defsWithUnderscore]
def cliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (QubitIdx n) ℂ) where
  carrier := {C | ∀ U, isPauliGroupElem U ↔
    isPauliGroupElem ((C : Matrix (QubitIdx n) (QubitIdx n) ℂ) * U *
      (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ)}
  one_mem' U := by simp
  mul_mem' {A B} hA hB U := by
    change isPauliGroupElem U ↔
      isPauliGroupElem ((A.1 * B.1) * U * (A.1 * B.1)ᴴ)
    rw [Matrix.conjTranspose_mul, mul_assoc A.1 B.1 U,
      show A.1 * (B.1 * U) * (B.1ᴴ * A.1ᴴ) = A.1 * (B.1 * U * B.1ᴴ) * A.1ᴴ by
        simp only [mul_assoc]]
    exact (hB U).trans (hA (B.1 * U * B.1ᴴ))
  inv_mem' {C} hC U := by
    have hCU : C.1 * (C.1ᴴ * U * C.1) * C.1ᴴ = U := by
      have h1 : C.1 * C.1ᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp C.2)
      calc
        C.1 * (C.1ᴴ * U * C.1) * C.1ᴴ
            = (C.1 * C.1ᴴ) * U * (C.1 * C.1ᴴ) := by simp only [mul_assoc]
        _ = U := by rw [h1, one_mul, mul_one]
    have hinv : (C⁻¹ : Matrix.unitaryGroup (QubitIdx n) ℂ).1 = C.1ᴴ := rfl
    change isPauliGroupElem U ↔
      isPauliGroupElem ((C⁻¹ : Matrix.unitaryGroup (QubitIdx n) ℂ).1 * U *
        (C⁻¹ : Matrix.unitaryGroup (QubitIdx n) ℂ).1ᴴ)
    rw [hinv, Matrix.conjTranspose_conjTranspose]
    exact ⟨fun h ↦ (hC (C.1ᴴ * U * C.1)).mpr (by rwa [hCU]),
      fun h ↦ hCU ▸ (hC (C.1ᴴ * U * C.1)).mp h⟩

/-- Membership characterization for `cliffordGroup n`. -/
@[simp, grind =]
lemma mem_cliffordGroup_iff {n : ℕ} (C : Matrix.unitaryGroup (QubitIdx n) ℂ) :
    C ∈ cliffordGroup n ↔ ∀ U, isPauliGroupElem U ↔
      isPauliGroupElem ((C : Matrix (QubitIdx n) (QubitIdx n) ℂ) * U *
        (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ) :=
  Iff.rfl

/-- Every $n$-qubit Pauli string unitary belongs to the $n$-qubit Clifford group
$\mathcal{C}(2^n)$. -/
theorem pauliString_mem_cliffordGroup {n : ℕ} (α : PauliLabel n) :
    ⟨pauliString α, pauliString_mem_unitaryGroup α⟩ ∈ cliffordGroup n := by
  intro U
  dsimp
  rw [pauliString_conjTranspose]
  constructor
  · intro hU
    exact isPauliGroupElem_mul (isPauliGroupElem_mul (isPauliGroupElem_pauliString α) hU)
      (isPauliGroupElem_pauliString α)
  · intro hconj
    have hU : U = pauliString α * (pauliString α * U * pauliString α) * pauliString α := by
      calc
        U = (pauliString α * pauliString α) * U * (pauliString α * pauliString α) := by
          rw [pauliString_mul_self, one_mul, mul_one]
        _ = pauliString α * (pauliString α * U * pauliString α) * pauliString α := by
          simp only [mul_assoc]
    rw [hU]
    exact isPauliGroupElem_mul (isPauliGroupElem_mul (isPauliGroupElem_pauliString α) hconj)
      (isPauliGroupElem_pauliString α)

/-- The rank-one computational basis density matrix $|x\rangle\langle x| = E_{x,x}$ on a finite
index type $\iota$. -/
@[expose, nolint defsWithUnderscore]
def compBasisState {ι : Type*} [DecidableEq ι] (x : ι) : Matrix ι ι ℂ :=
  Matrix.single x x 1

/-- Entrywise evaluation of `compBasisState`. -/
@[simp, grind =]
lemma compBasisState_apply {ι : Type*} [DecidableEq ι] (x i j : ι) :
    compBasisState x i j = if x = i ∧ x = j then 1 else 0 := by
  simp [compBasisState, Matrix.single]

/-- Trace of the product of any matrix $M$ with $|x\rangle\langle x|$ extracts the diagonal entry
$M_{x,x}$. -/
@[simp]
theorem trace_mul_compBasisState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (x : ι) :
    (M * compBasisState x).trace = M x x := by
  simp [Matrix.trace, Matrix.mul_apply, compBasisState_apply, mul_ite, ite_and]

/-- The set $\mathrm{STAB}$ of $n$-qubit pure stabilizer state density matrices, defined as the
Clifford orbit $\{C |x\rangle\langle x| C^{\dagger} \mid C \in \mathcal{C}(2^n), x \in \{0,1\}^n\}$
of the computational basis states. -/
@[expose, nolint defsWithUnderscore]
def stabilizerStates (n : ℕ) : Set (Matrix (QubitIdx n) (QubitIdx n) ℂ) :=
  {ρ | ∃ (C : Matrix.unitaryGroup (QubitIdx n) ℂ), C ∈ cliffordGroup n ∧
    ∃ x : QubitIdx n,
      ρ = (C : Matrix (QubitIdx n) (QubitIdx n) ℂ) * compBasisState x *
        (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ}

/-- Membership characterization for `stabilizerStates n`. -/
@[simp, grind =]
lemma mem_stabilizerStates_iff {n : ℕ} (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    ρ ∈ stabilizerStates n ↔
      ∃ (C : Matrix.unitaryGroup (QubitIdx n) ℂ), C ∈ cliffordGroup n ∧
        ∃ x : QubitIdx n,
          ρ = (C : Matrix (QubitIdx n) (QubitIdx n) ℂ) * compBasisState x *
            (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ :=
  Iff.rfl

/-- Every computational basis state $|x\rangle\langle x|$ is a stabilizer state. -/
theorem compBasisState_mem_stabilizerStates {n : ℕ} (x : QubitIdx n) :
    compBasisState x ∈ stabilizerStates n := by
  refine ⟨1, (cliffordGroup n).one_mem, x, ?_⟩
  simp

end Papers.arxiv_2501_19261
