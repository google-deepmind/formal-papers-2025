module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio Falcó, Daniela Falcó--Pomares, and Hermann G. Matthies, "A mathematical model for a
universal digital quantum computer with an application to the Grover-Rudolph algorithm",
arXiv:2503.13388 (v5), https://arxiv.org/abs/2503.13388. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2503_13388.LiouvilleDynamics
public import Papers.arxiv_2503_13388.QuantumProcessorModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Control Quantum Gates, Prefix Embeddings, and Single-Qubit Rotation Gates

Formalization of Section 4.2.1 (`Control quantum gates`, lines 1298--1441), the wire-product
identity of Figure `circuit02` (line 1057), and the time-$1$ Liouville bridge for Universal Digital
Quantum Computers (Section 3.3, line 882) of Antonio Falcó, Daniela Falcó--Pomares, and Hermann G.
Matthies, *"A mathematical model for a universal digital quantum computer with an application to
the Grover-Rudolph algorithm"* (`arXiv:2503.13388v5`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- **UDQC Liouville bridge & multi-wire product**:
  - `stateEvolution_eq_quantumStateEvolution`,
    `UniversalDigitalQuantumComputer.exists_liouvilleEvolution_evolve`.
  - `wireEmbedding_mul_wireEmbedding_of_ne` (Figure `circuit02`).
- **Punctured bit-strings & projection-tensored operators (`\rC_{\mathbf{z}}^{(\ell)}\rU`)**:
  - `bitPunctured`, `bitInsert`, `controlProjFactors`, `controlProjGate`.
  - `controlProjGate_conjTranspose` (`\eqref{P1}`), `controlProjGate_mul_same` (`\eqref{P2}`),
    `controlProjGate_conjTranspose_mul_self` (`\eqref{P3}`), `controlProjGate_mul_of_ne`
    (`\eqref{anhilator}`), `sum_controlProjGate_one`, `controlProjGate_mulVec_ketBits`.
- **Control quantum gates (`\rC\rC_{\mathbf{z}}^{(\ell)}\rU`) & CNOT example**:
  - `controlGateMat`, `controlGateMat_mul` (`\eqref{P4}`), `controlGateMat_conjTranspose`
    (`\eqref{P5}`), `controlGateMat_mulVec_ketBits`, `controlGateEmbedding`,
    `controlGateEmbedding_mem_elementaryQuantumGates`.
  - `controlGateEmbedding_two_zero_pauliX`, `cnotGate` (Example, lines 1403--1410, Figure
    `circuit03`).
- **Identity-tensored prefix control gates**:
  - `splitPrefixEquiv`, `prefixControlGateMat`, `prefixControlGateMat_eq_reindex_kronecker`,
    `prefixControlGateEmbedding`, `prefixControlGateEmbedding_mem_elementaryQuantumGates`,
    `prefixControlGateEmbedding_shift`, `kronecker_dim_mismatch_controlGates1`.
- **Single-qubit rotation & reflection gates**:
  - `rotUnitary` (`\rR(\alpha)`), `rotUnitary_zero`, `rotUnitary_ne_one_of_mem_Ioc`,
    `rotUnitary_mulVec_ketBit_zero`.
  - `reflRotUnitary`, `reflRotUnitary_ne_one`, `reflRotUnitary_mulVec_ketBit_zero`.

## Source correspondence

`article_v5.tex` (`arXiv:2503.13388v5`):
- Section 3.3 (line 882) & Section 3.4 (Figure `circuit02`, line 1057):
  `UniversalDigitalQuantumComputer.exists_liouvilleEvolution_evolve`,
  `wireEmbedding_mul_wireEmbedding_of_ne`.
- Section 4.2.1 (`Control quantum gates`, lines 1298--1441): `controlProjGate`, `controlGateMat`,
  `controlGateEmbedding`, `cnotGate` (Figure `circuit03`),
  `prefixControlGateEmbedding`, `rotUnitary`.

## Formalization Notes

1. **Control-bit dimension in Lemma 4.2** (`arXiv:2503.13388v5`,
   Sec. 4.2.1, lines 1412 & 1426): for $2 \le \ell \le n$, tensoring $\mathsf{I}_{2^{\ell-1}}$ on
   the left leaves $n - \ell + 1$ remaining qubits (1 target qubit and $n - \ell$ control qubits, as
   written in the summation index $\mathbf{z}' \in \mathbb{Z}_2^{n-\ell}$ on line 1415), whereas
   lines 1412 and 1426 write $\mathbf{z} \in \mathbb{Z}_2^{n-\ell+1}$, which produces dimension
   $2^{\ell-1} \cdot 2^{n-\ell+2} = 2^{n+1} \ne 2^n$ (`kronecker_dim_mismatch_controlGates1`). Both
   repairs $\mathsf{I}_{2^{\ell-1}} \otimes \mathsf{CC}_{\mathbf{z}}^{(1)}$ ($\mathbf{z} \in
   \mathbb{Z}_2^{n-\ell}$, `prefixControlGateEmbedding`) and
   $\mathsf{I}_{2^{\ell-2}} \otimes \mathsf{CC}_{\mathbf{z}}^{(1)}$ ($\mathbf{z} \in
   \mathbb{Z}_2^{n-\ell+1}$, `prefixControlGateEmbedding_shift`, matching line 1524) lie in
   $\mathrm{Emb}(\mathrm{U}(2), \mathrm{U}(2^n))$.
-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2503_13388

/-! ### 1. Liouville bridge for UDQC evolution and multi-wire product -/

/-- Identification of discrete unitary evolution `stateEvolution` with `quantumStateEvolution`. -/
theorem stateEvolution_eq_quantumStateEvolution {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) : stateEvolution U ρ = quantumStateEvolution U ρ := by
  rw [stateEvolution_def, quantumStateEvolution_apply]

/-- Every UDQC state evolution `Q.evolve U` is realized at $t = 1$ by the unique solution of the
Liouville--von Neumann equation under a Hermitian Hamiltonian $H \in \mathbb{M}_{2^n}(\mathbb{C})$.
-/
theorem UniversalDigitalQuantumComputer.exists_liouvilleEvolution_evolve {n : ℕ}
    (Q : UniversalDigitalQuantumComputer n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ∃ H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      H.IsHermitian ∧ liouvilleEvolution H Q.initState 1 = Q.evolve U := by
  rw [Q.initState_def, Q.evolve_eq, stateEvolution_def]
  exact exists_liouvilleEvolution_time_one U (udqcInitialState n)

/-- Product of two elementary wire gates on distinct wires $i \ne j$ (Figure `circuit02`):
$w_i^{(n)}(V)\, w_j^{(n)}(U)$ acts as $V$ on wire $i$, $U$ on wire $j$, and $I_2$ elsewhere. -/
theorem wireEmbedding_mul_wireEmbedding_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (V U : Matrix.unitaryGroup (Fin 2) ℂ) :
    wireEmbedding n i V * wireEmbedding n j U =
      qubitTensorUnitary (Function.update (Function.update 1 j U) i V) := by
  rw [wireEmbedding_apply, wireEmbedding_apply, ← qubitTensorUnitary_mul]
  congr 1
  ext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

/-! ### 2. Punctured bit-strings and projection operators $\mathsf{C}_{\mathbf{z}}^{(\ell)}$ -/

/-- Delete coordinate `ℓ` from an $n$-bit vector $u$, yielding $(u_0, \dots, \widehat{u_\ell},
\dots, u_{n-1}) \in \mathbb{Z}_2^{n-1}$. -/
def bitPunctured {n : ℕ} (ℓ : Fin n) (u : Fin n → Fin 2) : Fin (n - 1) → Fin 2 :=
  fun i => if i.val < ℓ.val then u ⟨i.val, by omega⟩ else u ⟨i.val + 1, by omega⟩

/-- Insert a bit `b` at coordinate `ℓ` into an $(n - 1)$-bit vector $z$. -/
def bitInsert {n : ℕ} (ℓ : Fin n) (b : Fin 2) (z : Fin (n - 1) → Fin 2) : Fin n → Fin 2 :=
  fun j =>
    if hj : j.val < ℓ.val then z ⟨j.val, by omega⟩
    else if hj_eq : j.val = ℓ.val then b
    else z ⟨j.val - 1, by omega⟩

@[simp]
theorem bitInsert_self {n : ℕ} (ℓ : Fin n) (b : Fin 2) (z : Fin (n - 1) → Fin 2) :
    bitInsert ℓ b z ℓ = b := by
  simp [bitInsert]

@[simp]
theorem bitPunctured_bitInsert {n : ℕ} (ℓ : Fin n) (b : Fin 2) (z : Fin (n - 1) → Fin 2) :
    bitPunctured ℓ (bitInsert ℓ b z) = z := by
  ext i
  have hi : i.val < n - 1 := i.isLt
  have hℓ : ℓ.val < n := ℓ.isLt
  by_cases hlt : i.val < ℓ.val
  · simp [bitPunctured, bitInsert, hlt]
  · have hnotlt : ¬ i.val + 1 < ℓ.val := by omega
    have hne : i.val + 1 ≠ ℓ.val := by omega
    simp [bitPunctured, bitInsert, hlt, hnotlt, hne]

@[simp]
theorem bitInsert_bitPunctured {n : ℕ} (ℓ : Fin n) (u : Fin n → Fin 2) :
    bitInsert ℓ (u ℓ) (bitPunctured ℓ u) = u := by
  ext j
  by_cases hlt : j.val < ℓ.val
  · simp [bitInsert, bitPunctured, hlt]
  · by_cases heq : j.val = ℓ.val
    · have hj : j = ℓ := Fin.ext heq
      subst hj; simp
    · have hlt' : ¬ j.val - 1 < ℓ.val := by omega
      have hsub : j.val - 1 + 1 = j.val := by omega
      simp [bitInsert, bitPunctured, hlt, heq, hlt', hsub]

@[simp]
theorem update_bitInsert_self {n : ℕ} (ℓ : Fin n) (b b' : Fin 2) (z : Fin (n - 1) → Fin 2) :
    Function.update (bitInsert ℓ b z) ℓ b' = bitInsert ℓ b' z := by
  ext j
  by_cases hj : j = ℓ
  · subst hj; simp
  · have hval : j.val ≠ ℓ.val := fun h => hj (Fin.ext h)
    simp [Function.update_of_ne hj, bitInsert, hval]

theorem bitPunctured_zero_eq_bitSuffix {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Fin 2) :
    bitPunctured ⟨0, hn⟩ u =
      fun i : Fin (n - 1) => bitSuffix u ⟨0, hn⟩ ⟨i.val, by dsimp; omega⟩ := by
  ext i
  simp [bitPunctured, bitSuffix_apply, Nat.add_comm]

/-- Wire-by-wire $2 \times 2$ factors of $\mathsf{C}_{\mathbf{z}}^{(\ell)} M$: $M$ on wire $\ell$
and rank-one computational-basis projectors $\ket{z_i}\bra{z_i}$ on all wires $j \ne \ell$. -/
def controlProjFactors {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  if hj : j.val < ℓ.val then ketBra (ketBit (z ⟨j.val, by omega⟩)) (ketBit (z ⟨j.val, by omega⟩))
  else if hj_eq : j.val = ℓ.val then M
  else ketBra (ketBit (z ⟨j.val - 1, by omega⟩)) (ketBit (z ⟨j.val - 1, by omega⟩))

@[simp]
theorem controlProjFactors_self {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : controlProjFactors ℓ z M ℓ = M := by
  simp [controlProjFactors]

theorem controlProjFactors_of_ne {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) {j : Fin n} (hj : j ≠ ℓ) :
    ∃ i : Fin (n - 1),
      (∀ u : Fin n → Fin 2, bitPunctured ℓ u i = u j) ∧
        controlProjFactors ℓ z M j = ketBra (ketBit (z i)) (ketBit (z i)) := by
  have hval : j.val ≠ ℓ.val := fun h => hj (Fin.ext h)
  by_cases hlt : j.val < ℓ.val
  · refine ⟨⟨j.val, by omega⟩, fun u => by simp [bitPunctured, hlt], ?_⟩
    simp [controlProjFactors, hlt]
  · refine ⟨⟨j.val - 1, by omega⟩, fun u => ?_, ?_⟩
    · have hlt' : ¬ j.val - 1 < ℓ.val := by omega
      have hsub : j.val - 1 + 1 = j.val := by omega
      simp [bitPunctured, hlt', hsub]
    · simp [controlProjFactors, hlt, hval]

/-- Projection-tensored operator $\mathsf{C}_{\mathbf{z}}^{(\ell)} M =
\ket{z_1\cdots z_{\ell-1}}\bra{z_1\cdots z_{\ell-1}} \otimes M \otimes
\ket{z_{\ell+1}\cdots z_n}\bra{z_{\ell+1}\cdots z_n} \in \mathbb{M}_{2^n}(\mathbb{C})$. -/
def controlProjGate {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  qubitTensorMat (controlProjFactors ℓ z M)

theorem controlProjGate_def {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    controlProjGate ℓ z M = qubitTensorMat (controlProjFactors ℓ z M) := by rfl

theorem controlProjGate_add {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    controlProjGate ℓ z (M + N) = controlProjGate ℓ z M + controlProjGate ℓ z N := by
  ext k l
  simp only [controlProjGate_def, qubitTensorMat_apply, Matrix.add_apply]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ ℓ),
    ← Finset.prod_erase_mul _ (fun j => controlProjFactors ℓ z M j _ _) (Finset.mem_univ ℓ),
    ← Finset.prod_erase_mul _ (fun j => controlProjFactors ℓ z N j _ _) (Finset.mem_univ ℓ)]
  have heq : ∏ j ∈ Finset.univ.erase ℓ,
        controlProjFactors ℓ z (M + N) j (binaryEquiv n k j) (binaryEquiv n l j) =
      ∏ j ∈ Finset.univ.erase ℓ,
        controlProjFactors ℓ z M j (binaryEquiv n k j) (binaryEquiv n l j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjne : j ≠ ℓ := Finset.ne_of_mem_erase hj
    have hval : j.val ≠ ℓ.val := fun h => hjne (Fin.ext h)
    simp [controlProjFactors, hval]
  have heq' : ∏ j ∈ Finset.univ.erase ℓ,
        controlProjFactors ℓ z N j (binaryEquiv n k j) (binaryEquiv n l j) =
      ∏ j ∈ Finset.univ.erase ℓ,
        controlProjFactors ℓ z M j (binaryEquiv n k j) (binaryEquiv n l j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjne : j ≠ ℓ := Finset.ne_of_mem_erase hj
    have hval : j.val ≠ ℓ.val := fun h => hjne (Fin.ext h)
    simp [controlProjFactors, hval]
  rw [heq, heq', controlProjFactors_self, controlProjFactors_self, controlProjFactors_self,
    Matrix.add_apply, mul_add]

theorem controlProjGate_sub {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    controlProjGate ℓ z (M - N) = controlProjGate ℓ z M - controlProjGate ℓ z N := by
  have h := controlProjGate_add ℓ z (M - N) N
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

@[simp]
theorem controlProjGate_zero {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2) :
    controlProjGate ℓ z 0 = 0 := by
  have h := controlProjGate_sub ℓ z 0 0
  simpa using h

/-- Adjoint property `(\mathsf{C}_{\mathbf{z}}^{(\ell)} M)^\star =
\mathsf{C}_{\mathbf{z}}^{(\ell)} M^\star` (`\eqref{P1}`). -/
@[simp]
theorem controlProjGate_conjTranspose {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (controlProjGate ℓ z M)ᴴ = controlProjGate ℓ z Mᴴ := by
  rw [controlProjGate_def, controlProjGate_def, qubitTensorMat_conjTranspose]
  congr 1; ext j : 1
  by_cases hlt : j.val < ℓ.val
  · simp [controlProjFactors, hlt]
  · by_cases heq : j.val = ℓ.val
    · simp [controlProjFactors, heq]
    · simp [controlProjFactors, hlt, heq]

/-- Multiplicativity `\mathsf{C}_{\mathbf{z}}^{(\ell)} M \cdot \mathsf{C}_{\mathbf{z}}^{(\ell)} N =
\mathsf{C}_{\mathbf{z}}^{(\ell)} (M N)` (`\eqref{P2}`). -/
theorem controlProjGate_mul_same {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    controlProjGate ℓ z M * controlProjGate ℓ z N = controlProjGate ℓ z (M * N) := by
  rw [controlProjGate_def, controlProjGate_def, controlProjGate_def, ← qubitTensorMat_mul]
  congr 1; ext j : 1
  by_cases hlt : j.val < ℓ.val
  · simp only [controlProjFactors, hlt, ↓reduceDIte, ketBra_mul_ketBra,
      star_ketBit_dotProduct_ketBit, ↓reduceIte, one_smul]
  · by_cases heq : j.val = ℓ.val
    · have hirr : ¬ ℓ.val < ℓ.val := Nat.lt_irrefl _
      simp only [controlProjFactors, heq, hirr, ↓reduceDIte]
    · simp only [controlProjFactors, hlt, heq, ↓reduceDIte, ketBra_mul_ketBra,
        star_ketBit_dotProduct_ketBit, ↓reduceIte, one_smul]

/-- Unitary projector identity `(\mathsf{C}_{\mathbf{z}}^{(\ell)} U)^\star \cdot
\mathsf{C}_{\mathbf{z}}^{(\ell)} U = \mathsf{C}_{\mathbf{z}}^{(\ell)} I_2` (`\eqref{P3}`). -/
theorem controlProjGate_conjTranspose_mul_self {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (controlProjGate ℓ z U.1)ᴴ * controlProjGate ℓ z U.1 = controlProjGate ℓ z 1 := by
  rw [controlProjGate_conjTranspose, controlProjGate_mul_same, ← Matrix.star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem U.2]

/-- Orthogonality `\mathsf{C}_{\mathbf{z}}^{(\ell)} M \cdot \mathsf{C}_{\mathbf{z}'}^{(\ell)} N = 0`
for $\mathbf{z} \ne \mathbf{z}'$ (`\eqref{anhilator}`). -/
theorem controlProjGate_mul_of_ne {n : ℕ} (ℓ : Fin n) {z z' : Fin (n - 1) → Fin 2} (hzz : z ≠ z')
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    controlProjGate ℓ z M * controlProjGate ℓ z' N = 0 := by
  rw [controlProjGate_def, controlProjGate_def, ← qubitTensorMat_mul]
  obtain ⟨i, hzi⟩ := Function.ne_iff.mp hzz
  let j : Fin n := if i.val < ℓ.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hj_fac : (controlProjFactors ℓ z M j * controlProjFactors ℓ z' N j) = 0 := by
    by_cases hlt : i.val < ℓ.val
    · have hj_eq : j = ⟨i.val, by omega⟩ := by simp [j, hlt]
      have hidx : (⟨i.val, by omega⟩ : Fin (n - 1)) = i := by ext; rfl
      rw [hj_eq]
      simp only [controlProjFactors, hlt, ↓reduceDIte, hidx, ketBra_mul_ketBra,
        star_ketBit_dotProduct_ketBit, hzi, ↓reduceIte, zero_smul]
    · have hj_eq : j = ⟨i.val + 1, by omega⟩ := by simp [j, hlt]
      have hjlt : ¬ (i.val + 1) < ℓ.val := by omega
      have hjeq : i.val + 1 ≠ ℓ.val := by omega
      have hidx : (⟨(i.val + 1) - 1, by omega⟩ : Fin (n - 1)) = i := by ext; simp
      rw [hj_eq]
      simp only [controlProjFactors, hjlt, hjeq, ↓reduceDIte, hidx, ketBra_mul_ketBra,
        star_ketBit_dotProduct_ketBit, hzi, ↓reduceIte, zero_smul]
  ext k l
  rw [qubitTensorMat_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj_fac]; rfl)

/-- Action of $\mathsf{C}_{\mathbf{z}}^{(\ell)} M$ on a computational basis vector $\ket{u}$. -/
theorem controlProjGate_mulVec_ketBits_raw {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin n → Fin 2) :
    controlProjGate ℓ z M *ᵥ ketBits u =
      if bitPunctured ℓ u = z then
        qubitTensorVec (Function.update (fun j => ketBit (u j)) ℓ (M *ᵥ ketBit (u ℓ)))
      else 0 := by
  rw [controlProjGate_def, qubitTensorMat_mulVec_ketBits]
  by_cases huz : bitPunctured ℓ u = z
  · simp only [huz, ↓reduceIte]
    congr 1; ext j : 1
    by_cases hj : j = ℓ
    · subst hj; simp
    · obtain ⟨i, hi, hfac⟩ := controlProjFactors_of_ne ℓ z M hj
      have hzi : z i = u j := by rw [← huz, hi u]
      rw [Function.update_of_ne hj, hfac, hzi, ketBra_mulVec, star_ketBit_dotProduct_ketBit]
      simp
  · simp only [huz, ↓reduceIte]
    obtain ⟨i, hzi⟩ := Function.ne_iff.mp huz
    let j : Fin n := if i.val < ℓ.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
    have hj_zero : controlProjFactors ℓ z M j *ᵥ ketBit (u j) = 0 := by
      by_cases hlt : i.val < ℓ.val
      · have hj_eq : j = ⟨i.val, by omega⟩ := by simp [j, hlt]
        have hidx : (⟨i.val, by omega⟩ : Fin (n - 1)) = i := by ext; rfl
        have hne : z i ≠ u ⟨i.val, by omega⟩ := fun h =>
          hzi (by simpa [bitPunctured, hlt] using h.symm)
        rw [hj_eq]
        simp only [controlProjFactors, hlt, ↓reduceDIte, hidx, ketBra_mulVec,
          star_ketBit_dotProduct_ketBit, hne, ↓reduceIte, zero_smul]
      · have hj_eq : j = ⟨i.val + 1, by omega⟩ := by simp [j, hlt]
        have hjlt : ¬ (i.val + 1) < ℓ.val := by omega
        have hjeq : i.val + 1 ≠ ℓ.val := by omega
        have hidx : (⟨(i.val + 1) - 1, by omega⟩ : Fin (n - 1)) = i := by ext; simp
        have hne : z i ≠ u ⟨i.val + 1, by omega⟩ := fun h =>
          hzi (by simpa [bitPunctured, hlt] using h.symm)
        rw [hj_eq]
        simp only [controlProjFactors, hjlt, hjeq, ↓reduceDIte, hidx, ketBra_mulVec,
          star_ketBit_dotProduct_ketBit, hne, ↓reduceIte, zero_smul]
    ext k
    rw [qubitTensorVec_apply, Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj_zero]; rfl)

/-- Action of $\mathsf{C}_{\mathbf{z}}^{(\ell)} U$ ($U \in \mathrm{U}(2)$) on $\ket{u}$: equals
$w_\ell^{(n)}(U)\ket{u}$ when `bitPunctured ℓ u = z` and $0$ otherwise (lines 1312--1319). -/
theorem controlProjGate_mulVec_ketBits {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (u : Fin n → Fin 2) :
    controlProjGate ℓ z U.1 *ᵥ ketBits u =
      if bitPunctured ℓ u = z then (wireEmbedding n ℓ U).1 *ᵥ ketBits u else 0 := by
  rw [controlProjGate_mulVec_ketBits_raw, wireEmbedding_apply, coe_qubitTensorUnitary,
    qubitTensorMat_mulVec_ketBits]
  split_ifs with huz
  · congr 2; ext j; by_cases hj : j = ℓ <;> simp [hj]
  · rfl

/-- Partition of unity $\sum_{\mathbf{z} \in \mathbb{Z}_2^{n-1}} \mathsf{C}_{\mathbf{z}}^{(\ell)}
I_2 = I_{2^n}$. -/
theorem sum_controlProjGate_one {n : ℕ} (ℓ : Fin n) :
    (∑ z : Fin (n - 1) → Fin 2, controlProjGate ℓ z 1) = 1 := by
  ext k l
  calc (∑ z : Fin (n - 1) → Fin 2, controlProjGate ℓ z 1) k l
    _ = ((∑ z : Fin (n - 1) → Fin 2, controlProjGate ℓ z 1) *ᵥ ketBasis n l) k := by
        simp [ketBasis_def]
    _ = ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *ᵥ ketBasis n l) k := by
        rw [Matrix.one_mulVec, Matrix.sum_mulVec, Finset.sum_apply, ← ketBits_binaryEquiv n l]
        have hterm : ∀ z : Fin (n - 1) → Fin 2,
            (controlProjGate ℓ z 1 *ᵥ ketBits (binaryEquiv n l)) k =
              if bitPunctured ℓ (binaryEquiv n l) = z then ketBits (binaryEquiv n l) k else 0 :=
          fun z => by
            have h := controlProjGate_mulVec_ketBits ℓ z 1 (binaryEquiv n l)
            have h1 : (wireEmbedding n ℓ 1).1 = 1 := by simp
            rw [Submonoid.coe_one, h1, Matrix.one_mulVec] at h
            rw [h]
            split_ifs <;> rfl
        simp_rw [hterm]
        rw [Finset.sum_eq_single (bitPunctured ℓ (binaryEquiv n l))
          (fun z _ hz => by simp [hz.symm]) (by simp)]
        simp
    _ = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) k l := by simp [ketBasis_def]

/-! ### 3. Control quantum gates $\mathsf{CC}_{\mathbf{z}}^{(\ell)}$ and the CNOT gate -/

/-- Control quantum gate matrix $\mathsf{CC}_{\mathbf{z}}^{(\ell)} M :=
\mathsf{C}_{\mathbf{z}}^{(\ell)} M + \sum_{\mathbf{z}' \ne \mathbf{z}}
\mathsf{C}_{\mathbf{z}'}^{(\ell)} I_2 \in \mathbb{M}_{2^n}(\mathbb{C})$ (lines 1341--1346). -/
def controlGateMat {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  controlProjGate ℓ z M +
    ∑ z' ∈ Finset.univ.filter (fun z' : Fin (n - 1) → Fin 2 => z' ≠ z),
      controlProjGate ℓ z' 1

theorem controlGateMat_def {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    controlGateMat ℓ z M =
      controlProjGate ℓ z M +
        ∑ z' ∈ Finset.univ.filter (fun z' : Fin (n - 1) → Fin 2 => z' ≠ z),
          controlProjGate ℓ z' 1 := by rfl

theorem controlGateMat_eq_one_add_sub {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    controlGateMat ℓ z M = 1 + controlProjGate ℓ z (M - 1) := by
  have hrest : (∑ z' ∈ Finset.univ.filter (fun z' : Fin (n - 1) → Fin 2 => z' ≠ z),
      controlProjGate ℓ z' 1) = 1 - controlProjGate ℓ z 1 := by
    have hsum := sum_controlProjGate_one ℓ
    have herase : Finset.univ.filter (fun z' : Fin (n - 1) → Fin 2 => z' ≠ z) =
        Finset.univ.erase z := by ext z'; simp
    rw [herase]
    have hsplit := Finset.add_sum_erase Finset.univ (fun z' => controlProjGate ℓ z' 1)
      (Finset.mem_univ z)
    exact eq_sub_of_add_eq' (hsplit.trans hsum)
  rw [controlGateMat_def, hrest, controlProjGate_sub]
  abel

@[simp]
theorem controlGateMat_one {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2) :
    controlGateMat ℓ z 1 = 1 := by
  rw [controlGateMat_eq_one_add_sub, sub_self, controlProjGate_zero, add_zero]

/-- Multiplicativity `(\mathsf{CC}_{\mathbf{z}}^{(\ell)} M)(\mathsf{CC}_{\mathbf{z}}^{(\ell)} N) =
\mathsf{CC}_{\mathbf{z}}^{(\ell)}(M N)` (`\eqref{P4}`). -/
theorem controlGateMat_mul {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    controlGateMat ℓ z M * controlGateMat ℓ z N = controlGateMat ℓ z (M * N) := by
  rw [controlGateMat_eq_one_add_sub ℓ z M, controlGateMat_eq_one_add_sub ℓ z N,
    controlGateMat_eq_one_add_sub ℓ z (M * N), Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, controlProjGate_mul_same, add_assoc, ← controlProjGate_add,
    ← controlProjGate_add]
  have halg : N - 1 + (M - 1 + (M - 1) * (N - 1)) = M * N - 1 := by noncomm_ring
  rw [halg]

/-- Adjoint property `(\mathsf{CC}_{\mathbf{z}}^{(\ell)} M)^\star =
\mathsf{CC}_{\mathbf{z}}^{(\ell)} M^\star` (`\eqref{P5}`). -/
@[simp]
theorem controlGateMat_conjTranspose {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (controlGateMat ℓ z M)ᴴ = controlGateMat ℓ z Mᴴ := by
  rw [controlGateMat_eq_one_add_sub, controlGateMat_eq_one_add_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, controlProjGate_conjTranspose, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one]

/-- Commutativity of control gates on the same target wire $\ell$ with distinct control patterns
$\mathbf{z} \ne \mathbf{z}'$. -/
theorem controlGateMat_mul_comm_of_ne {n : ℕ} (ℓ : Fin n) {z z' : Fin (n - 1) → Fin 2}
    (hzz : z ≠ z') (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    controlGateMat ℓ z M * controlGateMat ℓ z' N =
      controlGateMat ℓ z' N * controlGateMat ℓ z M := by
  rw [controlGateMat_eq_one_add_sub ℓ z M, controlGateMat_eq_one_add_sub ℓ z' N]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    controlProjGate_mul_of_ne ℓ hzz, controlProjGate_mul_of_ne ℓ hzz.symm, add_zero]
  abel

/-- Action of $\mathsf{CC}_{\mathbf{z}}^{(\ell)} U$ on a computational basis vector $\ket{u}$:
applies $w_\ell^{(n)}(U)$ when `bitPunctured ℓ u = z` and fixes $\ket{u}$ otherwise
(lines 1351--1358). -/
theorem controlGateMat_mulVec_ketBits {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (u : Fin n → Fin 2) :
    controlGateMat ℓ z U.1 *ᵥ ketBits u =
      if bitPunctured ℓ u = z then (wireEmbedding n ℓ U).1 *ᵥ ketBits u else ketBits u := by
  have h1 := controlProjGate_mulVec_ketBits ℓ z 1 u
  simp only [map_one, Submonoid.coe_one, Matrix.one_mulVec] at h1
  rw [controlGateMat_eq_one_add_sub, Matrix.add_mulVec, Matrix.one_mulVec, controlProjGate_sub,
    Matrix.sub_mulVec, controlProjGate_mulVec_ketBits, h1]
  split_ifs <;> abel

theorem controlGateMat_eq_one_iff {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : controlGateMat ℓ z M = 1 ↔ M = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ controlGateMat_one ℓ z⟩
  ext a b
  have hvec : controlProjGate ℓ z (M - 1) *ᵥ ketBits (bitInsert ℓ b z) = 0 := by
    have h0 : controlProjGate ℓ z (M - 1) = 0 := by
      have h1 : 1 + controlProjGate ℓ z (M - 1) = 1 :=
        (controlGateMat_eq_one_add_sub ℓ z M).symm.trans h
      simpa using eq_sub_of_add_eq' h1
    rw [h0, Matrix.zero_mulVec]
  rw [controlProjGate_mulVec_ketBits_raw] at hvec
  simp only [bitPunctured_bitInsert, ↓reduceIte, bitInsert_self] at hvec
  have heval := congrFun hvec ((binaryEquiv n).symm (bitInsert ℓ a z))
  simp only [qubitTensorVec_apply, Equiv.apply_symm_apply, Pi.zero_apply] at heval
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ ℓ)] at heval
  have hrest : (∏ j ∈ Finset.univ.erase ℓ,
      Function.update (fun j => ketBit (bitInsert ℓ b z j)) ℓ ((M - 1) *ᵥ ketBit b) j
        (bitInsert ℓ a z j)) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hjne : j ≠ ℓ := Finset.ne_of_mem_erase hj
    have hval : j.val ≠ ℓ.val := fun h => hjne (Fin.ext h)
    rw [Function.update_of_ne hjne]
    have hbit : bitInsert ℓ a z j = bitInsert ℓ b z j := by simp [bitInsert, hval]
    simp [hbit]
  rw [hrest, one_mul, Function.update_self, bitInsert_self] at heval
  have hsub : (M - 1) a b = 0 := by simpa [ketBit_def] using heval
  exact sub_eq_zero.mp hsub

/-- **Lemma 4.1**: for each $\mathbf{z} \in \mathbb{Z}_2^{n-1}$ and
$\ell \in \mathrm{Fin}\;n$, $\mathsf{CC}_{\mathbf{z}}^{(\ell)} \in
\mathrm{Emb}(\mathrm{U}(2), \mathrm{U}(2^n))$. -/
def controlGateEmbedding {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2) :
    UnitaryEmbedding 2 (2 ^ n) where
  toMonoidHom :=
    { toFun := fun U => ⟨controlGateMat ℓ z U.1, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          controlGateMat_conjTranspose, controlGateMat_mul, ← Matrix.star_eq_conjTranspose,
          Unitary.mul_star_self_of_mem U.2, controlGateMat_one]⟩
      map_one' := Subtype.ext (controlGateMat_one ℓ z)
      map_mul' := fun U V => Subtype.ext (controlGateMat_mul ℓ z U.1 V.1).symm }
  injective' U V h := Subtype.ext <| by
    have hval : controlGateMat ℓ z U.1 = controlGateMat ℓ z V.1 := congrArg Subtype.val h
    have hUV : U * star V = 1 := Subtype.ext <| by
      change (U * star V).1 = 1
      rw [← controlGateMat_eq_one_iff ℓ z, Submonoid.coe_mul, Unitary.coe_star,
        Matrix.star_eq_conjTranspose, ← controlGateMat_mul, ← controlGateMat_conjTranspose,
        hval, controlGateMat_conjTranspose, controlGateMat_mul,
        ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem V.2, controlGateMat_one]
    simpa [mul_assoc] using congrArg (· * V) hUV

@[simp]
theorem coe_controlGateEmbedding {n : ℕ} (ℓ : Fin n) (z : Fin (n - 1) → Fin 2)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (controlGateEmbedding ℓ z U).1 = controlGateMat ℓ z U.1 := by rfl

/-- Every control quantum gate $\mathsf{CC}_{\mathbf{z}}^{(\ell)} U$ belongs to
$\mathrm{QG}(2^n)$. -/
theorem controlGateEmbedding_mem_elementaryQuantumGates {n : ℕ} (ℓ : Fin n)
    (z : Fin (n - 1) → Fin 2) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    controlGateEmbedding ℓ z U ∈ elementaryQuantumGates (2 ^ n) :=
  mem_elementaryQuantumGates_iff.2 ⟨U, controlGateEmbedding ℓ z, rfl⟩

/-- Two-qubit Pauli-$X$ control gate decomposition (Example, lines 1403--1410):
$\mathsf{CC}_z^{(1)} X = X \otimes \ket{z}\bra{z} + I_2 \otimes \ket{1-z}\bra{1-z}$. -/
theorem controlGateEmbedding_two_zero_pauliX (z : Fin 2) :
    (controlGateEmbedding (0 : Fin 2) ![z] pauliXUnitary).1 =
      qubitTensorMat ![pauliXUnitary.1, ketBra (ketBit z) (ketBit z)] +
        qubitTensorMat ![1, ketBra (ketBit (1 - z)) (ketBit (1 - z))] ∧
    (controlGateEmbedding (0 : Fin 2) ![z] pauliXUnitary).1 =
      Matrix.reindex (splitLsbEquiv 1) (splitLsbEquiv 1)
        (pauliXUnitary.1 ⊗ₖ ketBra (ketBit z) (ketBit z) +
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ketBra (ketBit (1 - z)) (ketBit (1 - z))) := by
  have h1 : (controlGateEmbedding (0 : Fin 2) ![z] pauliXUnitary).1 =
      qubitTensorMat ![pauliXUnitary.1, ketBra (ketBit z) (ketBit z)] +
        qubitTensorMat ![1, ketBra (ketBit (1 - z)) (ketBit (1 - z))] := by
    rw [coe_controlGateEmbedding, controlGateMat_def]
    have hsingle : Finset.univ.filter (fun z' : Fin 1 → Fin 2 => z' ≠ ![z]) = {![1 - z]} := by
      ext z'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hz' : z' = ![z' 0] := by ext i; fin_cases i; rfl
      rw [hz']
      generalize z' 0 = b
      fin_cases z <;> fin_cases b <;> decide
    rw [hsingle, Finset.sum_singleton, controlProjGate_def, controlProjGate_def]
    congr 1 <;> (congr 1; ext j : 1; fin_cases j <;> rfl)
  refine ⟨h1, ?_⟩
  have htwo : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      qubitTensorMat ![A, B] =
        Matrix.reindex (splitLsbEquiv 1) (splitLsbEquiv 1) (A ⊗ₖ B) := fun A B => by
    rw [qubitTensorMat_succ_eq_reindex_kronecker ![A, B]]
    have htail : qubitTensorMat (Fin.tail ![A, B]) = B := by
      have hb1 : ∀ k : Fin (2 ^ 1), binaryEquiv 1 k 0 = k := fun k =>
        Fin.ext (by rw [binaryEquiv_apply]; simp; omega)
      ext k l
      simp [qubitTensorMat_apply, hb1]
    rw [htail]
    rfl
  rw [h1, htwo, htwo]
  ext k l; simp

/-- The 2-qubit CNOT elementary quantum gate $\mathsf{CC}_0^{(1)} X \in \mathrm{U}(4)$
(Figure `circuit03`). -/
def cnotGate : Matrix.unitaryGroup (Fin 4) ℂ :=
  controlGateEmbedding (0 : Fin 2) ![0] pauliXUnitary

theorem cnotGate_mem_elementaryQuantumGates :
    cnotGate ∈ elementaryQuantumGates 4 ∧ cnotGate ≠ 1 := by
  refine ⟨controlGateEmbedding_mem_elementaryQuantumGates (0 : Fin 2) ![0] pauliXUnitary, ?_⟩
  intro h1
  have hX : pauliXUnitary = 1 :=
    (controlGateEmbedding (0 : Fin 2) ![0]).injective (h1.trans (map_one _).symm)
  have h00 := congrFun (congrFun (congrArg Subtype.val hX) 0) 0
  simp at h00

/-! ### 4. Identity-tensored prefix control gates -/

/-- Index equivalence `Fin (2 ^ p) × Fin (2 ^ q) ≃ Fin (2 ^ (p + q))` splitting the $p$ least
significant bits from the $q$ most significant bits. -/
def splitPrefixEquiv (p q : ℕ) : Fin (2 ^ p) × Fin (2 ^ q) ≃ Fin (2 ^ (p + q)) where
  toFun kl := (binaryEquiv (p + q)).symm fun i =>
    if hi : i.val < p then binaryEquiv p kl.1 ⟨i.val, hi⟩
    else binaryEquiv q kl.2 ⟨i.val - p, by omega⟩
  invFun m :=
    ((binaryEquiv p).symm fun i => binaryEquiv (p + q) m ⟨i.val, by omega⟩,
     (binaryEquiv q).symm fun i => binaryEquiv (p + q) m ⟨p + i.val, by omega⟩)
  left_inv := fun ⟨k, l⟩ => by
    refine Prod.ext ?_ ?_
    · apply (binaryEquiv p).injective
      rw [Equiv.apply_symm_apply]
      ext i
      simp only [Equiv.apply_symm_apply, i.isLt, ↓reduceDIte]
    · apply (binaryEquiv q).injective
      rw [Equiv.apply_symm_apply]
      ext i
      have hnot : ¬ (p + i.val) < p := by omega
      have hidx : (⟨p + i.val - p, by omega⟩ : Fin q) = i := by ext; dsimp; omega
      simp only [Equiv.apply_symm_apply, hnot, ↓reduceDIte, hidx]
  right_inv m := by
    apply (binaryEquiv (p + q)).injective
    rw [Equiv.apply_symm_apply]
    ext i
    by_cases hi : i.val < p
    · simp only [hi, ↓reduceDIte, Equiv.apply_symm_apply]
    · have hidx : (⟨p + (i.val - p), by omega⟩ : Fin (p + q)) = i := by ext; dsimp; omega
      simp only [hi, ↓reduceDIte, Equiv.apply_symm_apply, hidx]

/-- Wire-by-wire factors of $I_{2^j} \otimes \mathsf{C}_w^{(1)} M$: $I_2$ on prefix wires
$< j$, $M$ on target wire $j$, and $\ket{w_i}\bra{w_i}$ on suffix wires $> j$. -/
def prefixControlProjFactors {n : ℕ} (j : Fin n) (w : Fin (n - 1 - j.val) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  if hi_lt : i.val < j.val then 1
  else if hi_eq : i.val = j.val then M
  else ketBra (ketBit (w ⟨i.val - 1 - j.val, by omega⟩))
    (ketBit (w ⟨i.val - 1 - j.val, by omega⟩))

/-- Matrix $I_{2^j} \otimes \mathsf{CC}_w^{(1)} M \in \mathbb{M}_{2^n}(\mathbb{C})$ acting on
target qubit $j$ controlled by suffix bit-string $w \in \mathbb{Z}_2^{n - 1 - j}$. -/
def prefixControlGateMat {n : ℕ} (j : Fin n) (w : Fin (n - 1 - j.val) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  1 + qubitTensorMat (prefixControlProjFactors j w (M - 1))

theorem prefixControlGateMat_def {n : ℕ} (j : Fin n) (w : Fin (n - 1 - j.val) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    prefixControlGateMat j w M = 1 + qubitTensorMat (prefixControlProjFactors j w (M - 1)) := by
  rfl

/-- Explicit block-Kronecker factorization: `prefixControlGateMat j w M` is literally
$I_{2^j} \otimes \mathsf{CC}_w^{(1)} M$ reindexed along `splitPrefixEquiv j (n - j)`. -/
theorem prefixControlGateMat_eq_reindex_kronecker {n : ℕ} (j : Fin n)
    (w : Fin (n - 1 - j.val) → Fin 2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    prefixControlGateMat j w M =
      Matrix.reindex
        ((splitPrefixEquiv j.val (n - j.val)).trans (finCongr (congrArg (2 ^ ·) (by omega))))
        ((splitPrefixEquiv j.val (n - j.val)).trans (finCongr (congrArg (2 ^ ·) (by omega))))
        ((1 : Matrix (Fin (2 ^ j.val)) (Fin (2 ^ j.val)) ℂ) ⊗ₖ
          controlGateMat ⟨0, by omega⟩ (fun i => w ⟨i.val, by omega⟩) M) := by
  let q := n - j.val
  let e := (splitPrefixEquiv j.val q).trans
    (finCongr (congrArg (2 ^ ·) (show j.val + q = n by omega)))
  let w' : Fin (q - 1) → Fin 2 := fun i => w ⟨i.val, by omega⟩
  rw [controlGateMat_eq_one_add_sub ⟨0, by omega⟩ w' M, Matrix.kronecker_add,
    Matrix.one_kronecker_one, prefixControlGateMat_def]
  have h1 : Matrix.reindex e e 1 = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
    rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ e, map_one]
  have hadd : Matrix.reindex e e (1 + (1 : Matrix (Fin (2 ^ j.val)) (Fin (2 ^ j.val)) ℂ) ⊗ₖ
        controlProjGate ⟨0, by omega⟩ w' (M - 1)) =
      Matrix.reindex e e 1 + Matrix.reindex e e
        ((1 : Matrix (Fin (2 ^ j.val)) (Fin (2 ^ j.val)) ℂ) ⊗ₖ
          controlProjGate ⟨0, by omega⟩ w' (M - 1)) := by
    simp only [← Matrix.coe_reindexAlgEquiv ℂ ℂ e, map_add]
  rw [hadd, h1]
  congr 1
  rw [← qubitTensorMat_one j.val, controlProjGate_def]
  ext k l
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    qubitTensorMat_apply]
  have hsplit : ∀ (f : Fin n → ℂ),
      (∏ i : Fin n, f i) =
        (∏ a : Fin j.val, f ⟨a.val, by omega⟩) * (∏ b : Fin q, f ⟨j.val + b.val, by omega⟩) := by
    intro f
    rw [← Equiv.prod_comp (finCongr (show j.val + q = n by omega)),
      ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
    congr 1
  rw [hsplit]
  have he_fst : ∀ (m : Fin (2 ^ n)) (a : Fin j.val),
      binaryEquiv j.val (e.symm m).1 a = binaryEquiv n m ⟨a.val, by omega⟩ := fun m a => by
    dsimp [e, splitPrefixEquiv]
    rw [Equiv.apply_symm_apply]
    simp [binaryEquiv_apply]
  have he_snd : ∀ (m : Fin (2 ^ n)) (b : Fin q),
      binaryEquiv q (e.symm m).2 b = binaryEquiv n m ⟨j.val + b.val, by omega⟩ := fun m b => by
    dsimp [e, splitPrefixEquiv]
    rw [Equiv.apply_symm_apply]
    simp [binaryEquiv_apply]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [he_fst, he_fst]
    simp [prefixControlProjFactors, a.isLt]
  · refine Finset.prod_congr rfl fun b _ => ?_
    rw [he_snd, he_snd]
    by_cases hb0 : b.val = 0
    · simp [prefixControlProjFactors, controlProjFactors, hb0]
    · have hnotlt : ¬ (j.val + b.val) < j.val := by omega
      have hbnot0 : ¬ b.val < 0 := Nat.not_lt_zero _
      have hidx : j.val + b.val - 1 - j.val = b.val - 1 := by omega
      simp [prefixControlProjFactors, controlProjFactors, hb0, hbnot0, hnotlt, w', hidx]

@[simp]
theorem prefixControlGateMat_one {n : ℕ} (j : Fin n) (w : Fin (n - 1 - j.val) → Fin 2) :
    prefixControlGateMat j w 1 = 1 := by
  rw [prefixControlGateMat_eq_reindex_kronecker, controlGateMat_one, Matrix.one_kronecker_one,
    ← Matrix.coe_reindexAlgEquiv ℂ ℂ, map_one]

theorem prefixControlGateMat_mul {n : ℕ} (j : Fin n) (w : Fin (n - 1 - j.val) → Fin 2)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    prefixControlGateMat j w M * prefixControlGateMat j w N =
      prefixControlGateMat j w (M * N) := by
  rw [prefixControlGateMat_eq_reindex_kronecker j w M,
    prefixControlGateMat_eq_reindex_kronecker j w N,
    prefixControlGateMat_eq_reindex_kronecker j w (M * N),
    ← Matrix.coe_reindexAlgEquiv ℂ ℂ, ← map_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    controlGateMat_mul]

@[simp]
theorem prefixControlGateMat_conjTranspose {n : ℕ} (j : Fin n) (w : Fin (n - 1 - j.val) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (prefixControlGateMat j w M)ᴴ = prefixControlGateMat j w Mᴴ := by
  rw [prefixControlGateMat_def, prefixControlGateMat_def, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, qubitTensorMat_conjTranspose]
  congr 2; ext i : 1
  by_cases hlt : i.val < j.val
  · simp [prefixControlProjFactors, hlt]
  · by_cases heq : i.val = j.val
    · simp [prefixControlProjFactors, heq]
    · simp [prefixControlProjFactors, hlt, heq]

theorem prefixControlGateMat_mul_comm_of_ne {n : ℕ} (j : Fin n)
    {w₁ w₂ : Fin (n - 1 - j.val) → Fin 2} (hw : w₁ ≠ w₂)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    prefixControlGateMat j w₁ M * prefixControlGateMat j w₂ N =
      prefixControlGateMat j w₂ N * prefixControlGateMat j w₁ M := by
  have hw' : (fun i : Fin (n - j.val - 1) => w₁ ⟨i.val, by omega⟩) ≠
      (fun i : Fin (n - j.val - 1) => w₂ ⟨i.val, by omega⟩) := fun h =>
    hw (funext fun i => congrFun h ⟨i.val, by omega⟩)
  rw [prefixControlGateMat_eq_reindex_kronecker j w₁ M,
    prefixControlGateMat_eq_reindex_kronecker j w₂ N,
    ← Matrix.coe_reindexAlgEquiv ℂ ℂ, ← map_mul, ← map_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, controlGateMat_mul_comm_of_ne _ hw']

/-- Action of $I_{2^j} \otimes \mathsf{CC}_w^{(1)} U$ on a computational basis vector $\ket{u}$:
applies $w_j^{(n)}(U)$ when `bitSuffix u j = w` and fixes $\ket{u}$ otherwise. -/
theorem prefixControlGateMat_mulVec_ketBits {n : ℕ} (j : Fin n) (w : Fin (n - 1 - j.val) → Fin 2)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (u : Fin n → Fin 2) :
    prefixControlGateMat j w U.1 *ᵥ ketBits u =
      if bitSuffix u j = w then (wireEmbedding n j U).1 *ᵥ ketBits u else ketBits u := by
  rw [prefixControlGateMat_def, Matrix.add_mulVec, Matrix.one_mulVec,
    qubitTensorMat_mulVec_ketBits]
  by_cases huw : bitSuffix u j = w
  · simp only [huw, ↓reduceIte]
    rw [wireEmbedding_apply, coe_qubitTensorUnitary, qubitTensorMat_mulVec_ketBits,
      ← qubitTensorVec_ketBit]
    have hfac : ∀ i : Fin n, i ≠ j →
        prefixControlProjFactors j w (U.1 - 1) i *ᵥ ketBit (u i) = ketBit (u i) := by
      intro i hij
      have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hlt : i.val < j.val
      · simp [prefixControlProjFactors, hlt]
      · have hwi : w ⟨i.val - 1 - j.val, by omega⟩ = u i := by
          rw [← huw, bitSuffix_apply]
          congr 1; ext; dsimp; omega
        simp only [prefixControlProjFactors, hlt, hval, ↓reduceDIte, hwi, ketBra_mulVec,
          star_ketBit_dotProduct_ketBit, ↓reduceIte, one_smul]
    ext k
    simp only [Pi.add_apply, qubitTensorVec_apply]
    rw [← Finset.prod_erase_mul _ (fun i => ketBit (u i) _) (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ (fun i => (prefixControlProjFactors j w (U.1 - 1) i *ᵥ _) _)
        (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ (fun i => (Function.update (1 : Fin n → _) j U i).1 *ᵥ _ <| _)
        (Finset.mem_univ j)]
    have hp1 : (∏ i ∈ Finset.univ.erase j,
        (prefixControlProjFactors j w (U.1 - 1) i *ᵥ ketBit (u i)) (binaryEquiv n k i)) =
        ∏ i ∈ Finset.univ.erase j, ketBit (u i) (binaryEquiv n k i) :=
      Finset.prod_congr rfl fun i hi => by rw [hfac i (Finset.ne_of_mem_erase hi)]
    have hp2 : (∏ i ∈ Finset.univ.erase j,
        ((Function.update (1 : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) j U i).1 *ᵥ ketBit (u i))
          (binaryEquiv n k i)) =
        ∏ i ∈ Finset.univ.erase j, ketBit (u i) (binaryEquiv n k i) :=
      Finset.prod_congr rfl fun i hi => by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hp1, hp2]
    have hj_self : prefixControlProjFactors j w (U.1 - 1) j = U.1 - 1 := by
      simp [prefixControlProjFactors]
    rw [hj_self, Function.update_self, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    ring
  · simp only [huw, ↓reduceIte]
    obtain ⟨r, hr⟩ := Function.ne_iff.mp huw
    let i : Fin n := ⟨j.val + 1 + r.val, by omega⟩
    have hi_zero : prefixControlProjFactors j w (U.1 - 1) i *ᵥ ketBit (u i) = 0 := by
      have hnotlt : ¬ i.val < j.val := by dsimp [i]; omega
      have hne : i.val ≠ j.val := by dsimp [i]; omega
      have hidx : (⟨i.val - 1 - j.val, by omega⟩ : Fin (n - 1 - j.val)) = r := by
        ext; dsimp [i]; omega
      have hwne : w r ≠ u i := fun h => hr (by simpa [bitSuffix_apply, i] using h.symm)
      simp only [prefixControlProjFactors, hnotlt, hne, ↓reduceDIte, hidx, ketBra_mulVec,
        star_ketBit_dotProduct_ketBit, hwne, ↓reduceIte, zero_smul]
    have hvec0 : qubitTensorVec (fun m => prefixControlProjFactors j w (U.1 - 1) m *ᵥ
        ketBit (u m)) = 0 := by
      ext k; rw [qubitTensorVec_apply, Pi.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi_zero]; rfl)
    rw [hvec0, add_zero]

theorem prefixControlGateMat_eq_one_iff {n : ℕ} (j : Fin n) (w : Fin (n - 1 - j.val) → Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    prefixControlGateMat j w M = 1 ↔ M = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ prefixControlGateMat_one j w⟩
  have hj : j.val < n := j.isLt
  let e := (splitPrefixEquiv j.val (n - j.val)).trans
    (finCongr (congrArg (2 ^ ·) (show j.val + (n - j.val) = n by omega)))
  have h1 : (1 : Matrix (Fin (2 ^ j.val)) (Fin (2 ^ j.val)) ℂ) ⊗ₖ
      controlGateMat (n := n - j.val) ⟨0, by omega⟩ (fun i => w ⟨i.val, by omega⟩) M = 1 := by
    apply (Matrix.reindexAlgEquiv ℂ ℂ e).injective
    rw [map_one, Matrix.coe_reindexAlgEquiv]
    exact (prefixControlGateMat_eq_reindex_kronecker j w M).symm.trans h
  rw [← controlGateMat_eq_one_iff (n := n - j.val) ⟨0, by omega⟩ (fun i => w ⟨i.val, by omega⟩) M]
  ext p q
  have hpq := congrFun (congrFun h1 (0, p)) (0, q)
  by_cases heq : p = q <;> simpa [Matrix.kroneckerMap_apply, Matrix.one_apply, heq] using hpq

/-- **Lemma 4.2**: for every target wire $j \in \mathrm{Fin}\;n$
(corresponding to $\mathsf{I}_{2^{\ell-1}} \otimes \mathsf{CC}_{\mathbf{z}}^{(1)}$ with
$j = \ell - 1$) and suffix $\mathbf{z} \in \mathbb{Z}_2^{n - 1 - j}$, the map
$U \mapsto I_{2^j} \otimes \mathsf{CC}_{\mathbf{z}}^{(1)} U$ belongs to
$\mathrm{Emb}(\mathrm{U}(2), \mathrm{U}(2^n))$. -/
def prefixControlGateEmbedding {n : ℕ} (j : Fin n) (w : Fin (n - 1 - j.val) → Fin 2) :
    UnitaryEmbedding 2 (2 ^ n) where
  toMonoidHom :=
    { toFun := fun U => ⟨prefixControlGateMat j w U.1, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          prefixControlGateMat_conjTranspose, prefixControlGateMat_mul,
          ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2,
          prefixControlGateMat_one]⟩
      map_one' := Subtype.ext (prefixControlGateMat_one j w)
      map_mul' := fun U V => Subtype.ext (prefixControlGateMat_mul j w U.1 V.1).symm }
  injective' U V h := Subtype.ext <| by
    have hval : prefixControlGateMat j w U.1 = prefixControlGateMat j w V.1 :=
      congrArg Subtype.val h
    have hUV : U * star V = 1 := Subtype.ext <| by
      change (U * star V).1 = 1
      rw [← prefixControlGateMat_eq_one_iff j w, Submonoid.coe_mul, Unitary.coe_star,
        Matrix.star_eq_conjTranspose, ← prefixControlGateMat_mul,
        ← prefixControlGateMat_conjTranspose, hval,
        prefixControlGateMat_conjTranspose, prefixControlGateMat_mul,
        ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem V.2, prefixControlGateMat_one]
    simpa [mul_assoc] using congrArg (· * V) hUV

@[simp]
theorem coe_prefixControlGateEmbedding {n : ℕ} (j : Fin n) (w : Fin (n - 1 - j.val) → Fin 2)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (prefixControlGateEmbedding j w U).1 = prefixControlGateMat j w U.1 := by rfl

theorem prefixControlGateEmbedding_mem_elementaryQuantumGates {n : ℕ} (j : Fin n)
    (w : Fin (n - 1 - j.val) → Fin 2) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    prefixControlGateEmbedding j w U ∈ elementaryQuantumGates (2 ^ n) :=
  mem_elementaryQuantumGates_iff.2 ⟨U, prefixControlGateEmbedding j w, rfl⟩

/-- Shifted indexing of Lemma 4.2 matching line 1524: for $2 \le \ell \le n$ and
$\mathbf{z} \in \mathbb{Z}_2^{n - \ell + 1}$, $\mathsf{I}_{2^{\ell - 2}} \otimes
\mathsf{CC}_{\mathbf{z}}^{(1)} \in \mathrm{Emb}(\mathrm{U}(2), \mathrm{U}(2^n))$. -/
def prefixControlGateEmbedding_shift {n ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ n)
    (z : Fin (n - ℓ + 1) → Fin 2) : UnitaryEmbedding 2 (2 ^ n) :=
  prefixControlGateEmbedding ⟨ℓ - 2, by omega⟩ (fun i => z ⟨i.val, by dsimp; omega⟩)

/-- Dimension discrepancy witness for line 1426: tensoring $\mathsf{I}_{2^{\ell-1}}$ with
$\mathsf{CC}_{\mathbf{z}}^{(1)}$ for $\mathbf{z} \in \mathbb{Z}_2^{n-\ell+1}$ (acting on
$(n - \ell + 1) + 1 = n - \ell + 2$ qubits) produces dimension $2^{n+1} \ne 2^n$. -/
theorem kronecker_dim_mismatch_controlGates1 {n ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ n) :
    2 ^ (ℓ - 1) * 2 ^ ((n - ℓ + 1) + 1) = 2 ^ (n + 1) ∧
      2 ^ (ℓ - 1) * 2 ^ ((n - ℓ + 1) + 1) ≠ 2 ^ n := by
  have heq : 2 ^ (ℓ - 1) * 2 ^ ((n - ℓ + 1) + 1) = 2 ^ (n + 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  refine ⟨heq, ?_⟩
  rw [heq, Nat.pow_succ]
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

/-- On the last qubit $j = n - 1$ (empty suffix), `prefixControlGateEmbedding` coincides with
`wireEmbedding n ⟨n - 1, _⟩` ($I_{2^{n-1}} \otimes U$). -/
theorem prefixControlGateEmbedding_last {n : ℕ} (hn : 1 ≤ n)
    (w : Fin (n - 1 - (n - 1)) → Fin 2) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    prefixControlGateEmbedding (⟨n - 1, by omega⟩ : Fin n) w U =
      wireEmbedding n ⟨n - 1, by omega⟩ U := by
  apply Subtype.ext
  ext k l
  calc (prefixControlGateEmbedding (⟨n - 1, by omega⟩ : Fin n) w U).1 k l
    _ = ((prefixControlGateEmbedding (⟨n - 1, by omega⟩ : Fin n) w U).1 *ᵥ ketBasis n l) k := by
        simp [ketBasis_def]
    _ = ((wireEmbedding n ⟨n - 1, by omega⟩ U).1 *ᵥ ketBasis n l) k := by
        rw [← ketBits_binaryEquiv n l, coe_prefixControlGateEmbedding,
          prefixControlGateMat_mulVec_ketBits]
        have heq : bitSuffix (binaryEquiv n l) ⟨n - 1, by omega⟩ = w := by
          ext i; exact Fin.elim0 (finCongr (by dsimp; omega) i)
        simp only [heq, ↓reduceIte]
    _ = (wireEmbedding n ⟨n - 1, by omega⟩ U).1 k l := by simp [ketBasis_def]

/-! ### 5. Single-qubit rotation and reflection gates -/

/-- Single-qubit rotation gate $\mathsf{R}(\alpha) = \begin{bmatrix} \cos\alpha & -\sin\alpha \\
\sin\alpha & \cos\alpha \end{bmatrix} \in \mathrm{U}(2)$ (lines 1434--1440). -/
noncomputable def rotUnitary (α : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(Real.cos α : ℂ), -(Real.sin α : ℂ)], ![(Real.sin α : ℂ), (Real.cos α : ℂ)]], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        ↓reduceIte, star_neg, Complex.star_def, Complex.conj_ofReal]
    · norm_cast; linear_combination Real.cos_sq_add_sin_sq α
    · ring
    · ring
    · norm_cast; linear_combination Real.cos_sq_add_sin_sq α⟩

@[simp]
theorem coe_rotUnitary (α : ℝ) :
    (rotUnitary α).1 =
      Matrix.of ![![(Real.cos α : ℂ), -(Real.sin α : ℂ)], ![(Real.sin α : ℂ), (Real.cos α : ℂ)]] :=
  by rfl

@[simp]
theorem rotUnitary_zero : rotUnitary 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem rotUnitary_ne_one_of_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    rotUnitary α ≠ 1 := by
  intro h1
  have h10 := congrFun (congrFun (congrArg Subtype.val h1) 1) 0
  simp only [coe_rotUnitary, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Submonoid.coe_one, Matrix.one_apply, one_ne_zero, ↓reduceIte, Complex.ofReal_eq_zero] at h10
  have hpos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  linarith

theorem rotUnitary_mulVec_ketBit_zero (α : ℝ) :
    (rotUnitary α).1 *ᵥ ketBit 0 =
      (trigAmp 0 α : ℂ) • ketBit 0 + (trigAmp 1 α : ℂ) • ketBit 1 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Single-qubit Householder reflection gate $\widetilde{\mathsf{R}}(\alpha) =
\begin{bmatrix} \cos\alpha & \sin\alpha \\ \sin\alpha & -\cos\alpha \end{bmatrix} \in
\mathrm{U}(2)$, agreeing with $\mathsf{R}(\alpha)$ on $\ket{0}$ while never equaling $I_2$. -/
noncomputable def reflRotUnitary (α : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(Real.cos α : ℂ), (Real.sin α : ℂ)], ![(Real.sin α : ℂ), -(Real.cos α : ℂ)]], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        ↓reduceIte, star_neg, Complex.star_def, Complex.conj_ofReal]
    · norm_cast; linear_combination Real.cos_sq_add_sin_sq α
    · ring
    · ring
    · norm_cast; linear_combination Real.cos_sq_add_sin_sq α⟩

@[simp]
theorem coe_reflRotUnitary (α : ℝ) :
    (reflRotUnitary α).1 =
      Matrix.of ![![(Real.cos α : ℂ), (Real.sin α : ℂ)], ![(Real.sin α : ℂ), -(Real.cos α : ℂ)]] :=
  by rfl

theorem reflRotUnitary_ne_one (α : ℝ) : reflRotUnitary α ≠ 1 := by
  intro h1
  have h00 := congrFun (congrFun (congrArg Subtype.val h1) 0) 0
  have h11 := congrFun (congrFun (congrArg Subtype.val h1) 1) 1
  simp only [coe_reflRotUnitary, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Submonoid.coe_one, Matrix.one_apply, ↓reduceIte] at h00 h11
  have hcos1 : Real.cos α = 1 := Complex.ofReal_injective h00
  rw [hcos1] at h11
  norm_num at h11

theorem reflRotUnitary_mulVec_ketBit_zero (α : ℝ) :
    (reflRotUnitary α).1 *ᵥ ketBit 0 =
      (trigAmp 0 α : ℂ) • ketBit 0 + (trigAmp 1 α : ℂ) • ketBit 1 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

end Papers.arxiv_2503_13388
