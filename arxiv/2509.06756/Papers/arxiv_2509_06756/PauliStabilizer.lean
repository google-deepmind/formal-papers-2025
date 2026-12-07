module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Tian, Y. Zheng, Xiaoting Wang, Ching-Yi
   Lai, "Enhancing Fault-Tolerant Surface Code Decoding with Iterative Lattice Reweighting",
   arXiv:2509.06756 (v2), https://arxiv.org/abs/2509.06756. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

/-!
# Multi-Qubit Pauli Support, Weight, Symplectic Commutation, and CSS Stabilizer Codes

Formalizes the binary-exponent representation $E = i^k X^{\mathbf{a}} Z^{\mathbf{b}}$ on the
canonical $n$-qubit Pauli group `QuantumInformation.pauliQubitGroup n`, Pauli support and weight
$\mathrm{wt}(E)$, Hamming weight $\mathrm{wt}(\mathbf{a})$, symplectic commutation, and CSS
stabilizer codes of minimum distance $d$.

## Main declarations

- `Papers.arxiv_2509_06756.pauliPhaseCoord`, `Papers.arxiv_2509_06756.pauliXVec`,
  `Papers.arxiv_2509_06756.pauliZVec`, `Papers.arxiv_2509_06756.pauliXComponent`,
  `Papers.arxiv_2509_06756.pauliZComponent`,
  `Papers.arxiv_2509_06756.pauli_eq_phase_mul_X_mul_Z`.
- `Papers.arxiv_2509_06756.pauliSupport`, `Papers.arxiv_2509_06756.pauliWeight`,
  `Papers.arxiv_2509_06756.hammingWeightBool`, `Papers.arxiv_2509_06756.pauliWeight_mul_le`.
- `Papers.arxiv_2509_06756.symplecticInner`,
  `Papers.arxiv_2509_06756.commute_mkPauli_iff`.
- `Papers.arxiv_2509_06756.CSSCode`, `Papers.arxiv_2509_06756.CSSCode.stabilizerGroup`,
  `Papers.arxiv_2509_06756.CSSCode.InStabilizerModPhase`,
  `Papers.arxiv_2509_06756.CSSCode.hasTrivialSyndrome`,
  `Papers.arxiv_2509_06756.CSSCode.IsCodeDistance`.

## Source correspondence

- `main_v1.4.tex` (`arXiv:2509.06756v2`,
  Section IV.A.1): binary-exponent factorization $E = E_X E_Z$, Pauli support and weight
  $\mathrm{wt}(E)$, Hamming weight $\mathrm{wt}(\mathbf{a})$, stabilizer syndromes, and code
  distance $d$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_06756

open QuantumInformation

/-! ### 1. Binary Exponent Coordinates and $E = E_X E_Z$ Decomposition -/

section PauliCoordinates

/-- Phase coordinate $k \in \mathrm{ZMod}\,4$ of an $n$-qubit Pauli operator
`E : pauliQubitGroup n` under `equivPauliQubitGroup n`. -/
noncomputable def pauliPhaseCoord {n : ℕ} (E : pauliQubitGroup n) : ZMod 4 :=
  ((equivPauliQubitGroup n).symm E).1

/-- Binary $X$-exponent vector $\mathbf{a} \in \mathrm{Fin}\,n \to \mathrm{Bool}$ of an
$n$-qubit Pauli operator `E : pauliQubitGroup n`. -/
noncomputable def pauliXVec {n : ℕ} (E : pauliQubitGroup n) : Fin n → Bool :=
  ((equivPauliQubitGroup n).symm E).2.1

/-- Binary $Z$-exponent vector $\mathbf{b} \in \mathrm{Fin}\,n \to \mathrm{Bool}$ of an
$n$-qubit Pauli operator `E : pauliQubitGroup n`. -/
noncomputable def pauliZVec {n : ℕ} (E : pauliQubitGroup n) : Fin n → Bool :=
  ((equivPauliQubitGroup n).symm E).2.2

/-- Construct an element of `pauliQubitGroup n` from `(k, x, z)`. -/
noncomputable def mkPauli {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) : pauliQubitGroup n :=
  ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩

@[simp]
lemma pauliPhaseCoord_mkPauli {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliPhaseCoord (mkPauli k x z) = k := by
  simp [pauliPhaseCoord, mkPauli]

@[simp]
lemma pauliXVec_mkPauli {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliXVec (mkPauli k x z) = x := by
  simp [pauliXVec, mkPauli]

@[simp]
lemma pauliZVec_mkPauli {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliZVec (mkPauli k x z) = z := by
  simp [pauliZVec, mkPauli]

lemma mkPauli_coords {n : ℕ} (E : pauliQubitGroup n) :
    mkPauli (pauliPhaseCoord E) (pauliXVec E) (pauliZVec E) = E :=
  (equivPauliQubitGroup n).apply_symm_apply E

@[simp]
lemma pauliPhaseCoord_one {n : ℕ} : pauliPhaseCoord (1 : pauliQubitGroup n) = 0 := by
  have h1 : (1 : pauliQubitGroup n) = mkPauli 0 (fun _ ↦ false) (fun _ ↦ false) :=
    Subtype.ext pauliNUnitary_zero_false_false.symm
  rw [h1, pauliPhaseCoord_mkPauli]

@[simp]
lemma pauliXVec_one {n : ℕ} : pauliXVec (1 : pauliQubitGroup n) = fun _ ↦ false := by
  have h1 : (1 : pauliQubitGroup n) = mkPauli 0 (fun _ ↦ false) (fun _ ↦ false) :=
    Subtype.ext pauliNUnitary_zero_false_false.symm
  rw [h1, pauliXVec_mkPauli]

@[simp]
lemma pauliZVec_one {n : ℕ} : pauliZVec (1 : pauliQubitGroup n) = fun _ ↦ false := by
  have h1 : (1 : pauliQubitGroup n) = mkPauli 0 (fun _ ↦ false) (fun _ ↦ false) :=
    Subtype.ext pauliNUnitary_zero_false_false.symm
  rw [h1, pauliZVec_mkPauli]

lemma mkPauli_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    mkPauli k₁ x₁ z₁ * mkPauli k₂ x₂ z₂ =
      mkPauli (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) :=
  Subtype.ext (pauliNUnitary_mul k₁ k₂ x₁ z₁ x₂ z₂)

@[simp]
lemma pauliXVec_mul {n : ℕ} (E₁ E₂ : pauliQubitGroup n) :
    pauliXVec (E₁ * E₂) = fun i ↦ xor (pauliXVec E₁ i) (pauliXVec E₂ i) := by
  conv_lhs => rw [← mkPauli_coords E₁, ← mkPauli_coords E₂, mkPauli_mul, pauliXVec_mkPauli]

@[simp]
lemma pauliZVec_mul {n : ℕ} (E₁ E₂ : pauliQubitGroup n) :
    pauliZVec (E₁ * E₂) = fun i ↦ xor (pauliZVec E₁ i) (pauliZVec E₂ i) := by
  conv_lhs => rw [← mkPauli_coords E₁, ← mkPauli_coords E₂, mkPauli_mul, pauliZVec_mkPauli]

@[simp]
lemma pauliXVec_inv {n : ℕ} (E : pauliQubitGroup n) : pauliXVec E⁻¹ = pauliXVec E := by
  have h : E⁻¹ = mkPauli (-pauliPhaseCoord E) (pauliXVec E) (pauliZVec E) := by
    conv_lhs => rw [← mkPauli_coords E]
    exact Subtype.ext (pauliNUnitary_inv _ _ _)
  rw [h, pauliXVec_mkPauli]

@[simp]
lemma pauliZVec_inv {n : ℕ} (E : pauliQubitGroup n) : pauliZVec E⁻¹ = pauliZVec E := by
  have h : E⁻¹ = mkPauli (-pauliPhaseCoord E) (pauliXVec E) (pauliZVec E) := by
    conv_lhs => rw [← mkPauli_coords E]
    exact Subtype.ext (pauliNUnitary_inv _ _ _)
  rw [h, pauliZVec_mkPauli]

/-- Pure-$X$ component $E_X = X^{\mathbf{a}}$ of an $n$-qubit Pauli operator $E$. -/
noncomputable def pauliXComponent {n : ℕ} (E : pauliQubitGroup n) : pauliQubitGroup n :=
  mkPauli 0 (pauliXVec E) (fun _ ↦ false)

lemma pauliXComponent_def {n : ℕ} (E : pauliQubitGroup n) :
    pauliXComponent E = mkPauli 0 (pauliXVec E) (fun _ ↦ false) := rfl

/-- Pure-$Z$ component $E_Z = Z^{\mathbf{b}}$ of an $n$-qubit Pauli operator $E$. -/
noncomputable def pauliZComponent {n : ℕ} (E : pauliQubitGroup n) : pauliQubitGroup n :=
  mkPauli 0 (fun _ ↦ false) (pauliZVec E)

lemma pauliZComponent_def {n : ℕ} (E : pauliQubitGroup n) :
    pauliZComponent E = mkPauli 0 (fun _ ↦ false) (pauliZVec E) := rfl

@[simp]
lemma pauliXVec_pauliXComponent {n : ℕ} (E : pauliQubitGroup n) :
    pauliXVec (pauliXComponent E) = pauliXVec E :=
  pauliXVec_mkPauli _ _ _

@[simp]
lemma pauliZVec_pauliXComponent {n : ℕ} (E : pauliQubitGroup n) :
    pauliZVec (pauliXComponent E) = fun _ ↦ false :=
  pauliZVec_mkPauli _ _ _

@[simp]
lemma pauliXVec_pauliZComponent {n : ℕ} (E : pauliQubitGroup n) :
    pauliXVec (pauliZComponent E) = fun _ ↦ false :=
  pauliXVec_mkPauli _ _ _

@[simp]
lemma pauliZVec_pauliZComponent {n : ℕ} (E : pauliQubitGroup n) :
    pauliZVec (pauliZComponent E) = pauliZVec E :=
  pauliZVec_mkPauli _ _ _

/-- Factorization $E = i^{k'} E_X E_Z$ up to global phase in `pauliQubitGroup n`. -/
theorem pauli_eq_phase_mul_X_mul_Z {n : ℕ} (E : pauliQubitGroup n) :
    ∃ k' : ZMod 4,
      E = mkPauli k' (fun _ ↦ false) (fun _ ↦ false) * pauliXComponent E * pauliZComponent E := by
  let k₀ : ZMod 4 :=
    ∑ i : Fin n, pauliMulPhase (pauliXVec E i) false false (pauliZVec E i)
  refine ⟨pauliPhaseCoord E - k₀, ?_⟩
  rw [pauliXComponent, pauliZComponent, mkPauli_mul, mkPauli_mul]
  simp only [pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor,
    Bool.xor_false]
  have hk : pauliPhaseCoord E - k₀ + k₀ = pauliPhaseCoord E := sub_add_cancel _ _
  rw [hk, mkPauli_coords]

end PauliCoordinates

/-! ### 2. Support, Pauli Weight, and Hamming Weight -/

section SupportAndWeight

/-- Support of an $n$-qubit Pauli operator $E$: the set of qubits where $E$ acts nontrivially. -/
noncomputable def pauliSupport {n : ℕ} (E : pauliQubitGroup n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ pauliXVec E j || pauliZVec E j

/-- Weight $\mathrm{wt}(E)$ of an $n$-qubit Pauli operator $E$, equal to the cardinality of its
support. -/
noncomputable def pauliWeight {n : ℕ} (E : pauliQubitGroup n) : ℕ :=
  (pauliSupport E).card

/-- Hamming weight $\mathrm{wt}(\mathbf{a})$ of a binary vector `a : Fin n → Bool`, bridged to
`hammingNorm`. -/
def hammingWeightBool {n : ℕ} (a : Fin n → Bool) : ℕ :=
  hammingNorm fun j : Fin n ↦ if a j then (1 : ZMod 2) else 0

lemma hammingWeightBool_eq_card {n : ℕ} (a : Fin n → Bool) :
    hammingWeightBool a = (Finset.univ.filter fun j ↦ a j = true).card := by
  simp only [hammingWeightBool, hammingNorm]
  congr 1
  ext j
  cases a j <;> simp

@[simp]
lemma hammingWeightBool_zero {n : ℕ} :
    hammingWeightBool (fun _ : Fin n ↦ false) = 0 := by
  simp [hammingWeightBool_eq_card]

@[simp]
lemma pauliWeight_one {n : ℕ} : pauliWeight (1 : pauliQubitGroup n) = 0 := by
  simp [pauliWeight, pauliSupport]

@[simp]
lemma pauliWeight_inv {n : ℕ} (E : pauliQubitGroup n) : pauliWeight E⁻¹ = pauliWeight E := by
  simp [pauliWeight, pauliSupport]

lemma pauliWeight_mkPauli {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliWeight (mkPauli k x z) = (Finset.univ.filter fun j ↦ x j || z j).card := by
  simp [pauliWeight, pauliSupport]

lemma pauliWeight_eq_zero_iff {n : ℕ} (E : pauliQubitGroup n) :
    pauliWeight E = 0 ↔ pauliXVec E = (fun _ ↦ false) ∧ pauliZVec E = (fun _ ↦ false) := by
  simp only [pauliWeight, pauliSupport, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, forall_true_left, Bool.or_eq_true, not_or, Bool.not_eq_true, funext_iff,
    forall_and]

@[simp]
lemma pauliWeight_pauliXComponent {n : ℕ} (E : pauliQubitGroup n) :
    pauliWeight (pauliXComponent E) = hammingWeightBool (pauliXVec E) := by
  rw [pauliWeight, pauliSupport, hammingWeightBool_eq_card]
  congr 1
  ext j
  simp

@[simp]
lemma pauliWeight_pauliZComponent {n : ℕ} (E : pauliQubitGroup n) :
    pauliWeight (pauliZComponent E) = hammingWeightBool (pauliZVec E) := by
  rw [pauliWeight, pauliSupport, hammingWeightBool_eq_card]
  congr 1
  ext j
  simp

lemma pauliWeight_pauliXComponent_le {n : ℕ} (E : pauliQubitGroup n) :
    pauliWeight (pauliXComponent E) ≤ pauliWeight E := by
  rw [pauliWeight_pauliXComponent, hammingWeightBool_eq_card]
  exact Finset.card_le_card fun j hj ↦ by
    simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true] at hj ⊢
    exact Or.inl hj

lemma pauliWeight_pauliZComponent_le {n : ℕ} (E : pauliQubitGroup n) :
    pauliWeight (pauliZComponent E) ≤ pauliWeight E := by
  rw [pauliWeight_pauliZComponent, hammingWeightBool_eq_card]
  exact Finset.card_le_card fun j hj ↦ by
    simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true] at hj ⊢
    exact Or.inr hj

lemma pauliWeight_le_add_components {n : ℕ} (E : pauliQubitGroup n) :
    pauliWeight E ≤ pauliWeight (pauliXComponent E) + pauliWeight (pauliZComponent E) := by
  rw [pauliWeight_pauliXComponent, pauliWeight_pauliZComponent,
    hammingWeightBool_eq_card, hammingWeightBool_eq_card]
  calc
    pauliWeight E ≤
        ((Finset.univ.filter fun j ↦ pauliXVec E j = true) ∪
          (Finset.univ.filter fun j ↦ pauliZVec E j = true)).card := by
      refine Finset.card_le_card fun j hj ↦ ?_
      simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
        Finset.mem_union] at hj ⊢
      exact hj
    _ ≤ (Finset.univ.filter fun j ↦ pauliXVec E j = true).card +
          (Finset.univ.filter fun j ↦ pauliZVec E j = true).card :=
      Finset.card_union_le _ _

/-- Triangle inequality (subadditivity) for Pauli weight under group multiplication. -/
theorem pauliWeight_mul_le {n : ℕ} (E₁ E₂ : pauliQubitGroup n) :
    pauliWeight (E₁ * E₂) ≤ pauliWeight E₁ + pauliWeight E₂ := by
  calc
    pauliWeight (E₁ * E₂) ≤ (pauliSupport E₁ ∪ pauliSupport E₂).card := by
      refine Finset.card_le_card fun j hj ↦ ?_
      simp only [pauliSupport, pauliXVec_mul, pauliZVec_mul, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_union] at hj ⊢
      cases hx1 : pauliXVec E₁ j <;> cases hz1 : pauliZVec E₁ j <;>
        cases hx2 : pauliXVec E₂ j <;> cases hz2 : pauliZVec E₂ j <;>
        simp_all
    _ ≤ (pauliSupport E₁).card + (pauliSupport E₂).card :=
      Finset.card_union_le _ _

end SupportAndWeight

/-! ### 3. Symplectic Commutation and CSS Stabilizer Codes -/

section SymplecticAndCSS

/-- Conversion from `Bool` to `ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

lemma boolToZMod2_def (b : Bool) : boolToZMod2 b = if b then 1 else 0 := rfl

@[simp]
lemma boolToZMod2_false : boolToZMod2 false = 0 := rfl

@[simp]
lemma boolToZMod2_true : boolToZMod2 true = 1 := rfl

lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- Binary inner product $\mathbf{a} \cdot \mathbf{b} \in \mathrm{ZMod}\,2$. -/
def binaryDot {n : ℕ} (a b : Fin n → Bool) : ZMod 2 :=
  ∑ j : Fin n, boolToZMod2 (a j && b j)

lemma binaryDot_def {n : ℕ} (a b : Fin n → Bool) :
    binaryDot a b = ∑ j : Fin n, boolToZMod2 (a j && b j) := rfl

/-- Symplectic inner product $\langle (x_1, z_1), (x_2, z_2) \rangle \in \mathrm{ZMod}\,2$. -/
def symplecticInner {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) : ZMod 2 :=
  binaryDot x₁ z₂ + binaryDot z₁ x₂

lemma symplecticInner_def {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    symplecticInner x₁ z₁ x₂ z₂ = binaryDot x₁ z₂ + binaryDot z₁ x₂ := rfl

private lemma pauliMulPhase_sub_symm (x₁ z₁ x₂ z₂ : Bool) :
    pauliMulPhase x₁ z₁ x₂ z₂ - pauliMulPhase x₂ z₂ x₁ z₁ =
      if xor (x₁ && z₂) (z₁ && x₂) then (2 : ZMod 4) else 0 := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> decide

private lemma sum_if_two_eq_zero_iff {n : ℕ} (f : Fin n → Bool) :
    (∑ j : Fin n, (if f j then (2 : ZMod 4) else 0)) = 0 ↔
      (∑ j : Fin n, boolToZMod2 (f j)) = 0 := by
  have hcast : ∀ b : Bool, (if b then (2 : ZMod 4) else 0) = 2 * (boolToZMod2 b).val := by
    intro b; cases b <;> decide
  have hsum :
      (∑ j : Fin n, (if f j then (2 : ZMod 4) else 0)) =
        (((2 * ∑ j : Fin n, (boolToZMod2 (f j)).val) : ℕ) : ZMod 4) := by
    simp_rw [hcast]
    push_cast
    rw [Finset.mul_sum]
  have hsum2 :
      (∑ j : Fin n, boolToZMod2 (f j)) =
        (((∑ j : Fin n, (boolToZMod2 (f j)).val) : ℕ) : ZMod 2) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (ZMod.natCast_zmod_val _).symm
  rw [hsum, hsum2, CharP.cast_eq_zero_iff (ZMod 4) 4, CharP.cast_eq_zero_iff (ZMod 2) 2]
  omega

/-- Two $n$-qubit Pauli operators commute iff their symplectic inner product vanishes mod 2. -/
theorem commute_mkPauli_iff {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    Commute (mkPauli k₁ x₁ z₁) (mkPauli k₂ x₂ z₂) ↔ symplecticInner x₁ z₁ x₂ z₂ = 0 := by
  rw [Commute, SemiconjBy, mkPauli_mul, mkPauli_mul]
  have hxor_x : (fun i ↦ xor (x₁ i) (x₂ i)) = fun i ↦ xor (x₂ i) (x₁ i) :=
    funext fun i ↦ Bool.xor_comm _ _
  have hxor_z : (fun i ↦ xor (z₁ i) (z₂ i)) = fun i ↦ xor (z₂ i) (z₁ i) :=
    funext fun i ↦ Bool.xor_comm _ _
  rw [hxor_x, hxor_z]
  constructor
  · intro h
    have hk := congrArg pauliPhaseCoord h
    simp only [pauliPhaseCoord_mkPauli] at hk
    have hdiff :
        (∑ j : Fin n, (pauliMulPhase (x₁ j) (z₁ j) (x₂ j) (z₂ j) -
          pauliMulPhase (x₂ j) (z₂ j) (x₁ j) (z₁ j))) = 0 := by
      rw [Finset.sum_sub_distrib]
      linear_combination hk
    simp_rw [pauliMulPhase_sub_symm] at hdiff
    rw [sum_if_two_eq_zero_iff] at hdiff
    simpa [symplecticInner, binaryDot, boolToZMod2_xor, Finset.sum_add_distrib] using hdiff
  · intro h
    congr 1
    have hdiff :
        (∑ j : Fin n, (if xor (x₁ j && z₂ j) (z₁ j && x₂ j) then (2 : ZMod 4) else 0)) = 0 := by
      rw [sum_if_two_eq_zero_iff]
      simpa [symplecticInner, binaryDot, boolToZMod2_xor, Finset.sum_add_distrib] using h
    simp_rw [← pauliMulPhase_sub_symm, Finset.sum_sub_distrib] at hdiff
    linear_combination hdiff

/-- An $n$-qubit CSS stabilizer code specified by $X$-type and $Z$-type check rows whose
supports have even pairwise overlap (so all $X$- and $Z$-stabilizer generators commute). -/
structure CSSCode (n : ℕ) where
  /-- Number of $X$-stabilizer generators. -/
  numXChecks : ℕ
  /-- Number of $Z$-stabilizer generators. -/
  numZChecks : ℕ
  /-- Binary supports of the $X$-stabilizer generators. -/
  xChecks : Fin numXChecks → (Fin n → Bool)
  /-- Binary supports of the $Z$-stabilizer generators. -/
  zChecks : Fin numZChecks → (Fin n → Bool)
  /-- Orthogonality of $X$- and $Z$-checks mod 2, ensuring commutativity. -/
  checks_commute : ∀ (i : Fin numXChecks) (j : Fin numZChecks),
    binaryDot (xChecks i) (zChecks j) = 0

namespace CSSCode

/-- The $i$-th $X$-stabilizer generator in `pauliQubitGroup n`. -/
noncomputable def xGenerator {n : ℕ} (C : CSSCode n) (i : Fin C.numXChecks) :
    pauliQubitGroup n :=
  mkPauli 0 (C.xChecks i) (fun _ ↦ false)

lemma xGenerator_def {n : ℕ} (C : CSSCode n) (i : Fin C.numXChecks) :
    C.xGenerator i = mkPauli 0 (C.xChecks i) (fun _ ↦ false) := rfl

/-- The $j$-th $Z$-stabilizer generator in `pauliQubitGroup n`. -/
noncomputable def zGenerator {n : ℕ} (C : CSSCode n) (j : Fin C.numZChecks) :
    pauliQubitGroup n :=
  mkPauli 0 (fun _ ↦ false) (C.zChecks j)

lemma zGenerator_def {n : ℕ} (C : CSSCode n) (j : Fin C.numZChecks) :
    C.zGenerator j = mkPauli 0 (fun _ ↦ false) (C.zChecks j) := rfl

/-- The $X$-stabilizer subgroup generated by all $X$-type check operators. -/
noncomputable def xStabilizerSubgroup {n : ℕ} (C : CSSCode n) : Subgroup (pauliQubitGroup n) :=
  Subgroup.closure (Set.range C.xGenerator)

/-- The $Z$-stabilizer subgroup generated by all $Z$-type check operators. -/
noncomputable def zStabilizerSubgroup {n : ℕ} (C : CSSCode n) : Subgroup (pauliQubitGroup n) :=
  Subgroup.closure (Set.range C.zGenerator)

/-- The full stabilizer subgroup $\mathcal{S} \le P_n$ generated by all $X$- and $Z$-checks. -/
noncomputable def stabilizerGroup {n : ℕ} (C : CSSCode n) : Subgroup (pauliQubitGroup n) :=
  Subgroup.closure (Set.range C.xGenerator ∪ Set.range C.zGenerator)

lemma xStabilizerSubgroup_le {n : ℕ} (C : CSSCode n) :
    C.xStabilizerSubgroup ≤ C.stabilizerGroup :=
  Subgroup.closure_mono Set.subset_union_left

lemma zStabilizerSubgroup_le {n : ℕ} (C : CSSCode n) :
    C.zStabilizerSubgroup ≤ C.stabilizerGroup :=
  Subgroup.closure_mono Set.subset_union_right

/-- Membership in the stabilizer group up to global phase $i^k \in \{\pm 1, \pm i\}$. -/
def InStabilizerModPhase {n : ℕ} (C : CSSCode n) (E : pauliQubitGroup n) : Prop :=
  ∃ k : ZMod 4, mkPauli k (fun _ ↦ false) (fun _ ↦ false) * E ∈ C.stabilizerGroup

lemma inStabilizerModPhase_of_mem {n : ℕ} (C : CSSCode n) {E : pauliQubitGroup n}
    (hE : E ∈ C.stabilizerGroup) : C.InStabilizerModPhase E := by
  refine ⟨0, ?_⟩
  have h1 : mkPauli 0 (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) = 1 :=
    Subtype.ext pauliNUnitary_zero_false_false
  rw [h1, one_mul]
  exact hE

lemma inStabilizerModPhase_of_components {n : ℕ} (C : CSSCode n) {E : pauliQubitGroup n}
    (hx : pauliXComponent E ∈ C.xStabilizerSubgroup)
    (hz : pauliZComponent E ∈ C.zStabilizerSubgroup) :
    C.InStabilizerModPhase E := by
  obtain ⟨k', hfac⟩ := pauli_eq_phase_mul_X_mul_Z E
  refine ⟨-k', ?_⟩
  have hprod : pauliXComponent E * pauliZComponent E ∈ C.stabilizerGroup :=
    C.stabilizerGroup.mul_mem (C.xStabilizerSubgroup_le hx) (C.zStabilizerSubgroup_le hz)
  have hid :
      mkPauli (-k') (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) * E =
        pauliXComponent E * pauliZComponent E := by
    conv_lhs => rw [hfac]
    rw [← mul_assoc, ← mul_assoc, mkPauli_mul]
    simp only [pauliMulPhase_false_false_left, Finset.sum_const_zero, neg_add_cancel, add_zero,
      Bool.false_xor]
    have h1 : mkPauli 0 (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) = 1 :=
      Subtype.ext pauliNUnitary_zero_false_false
    rw [h1, one_mul]
  rwa [hid]

lemma inStabilizerModPhase_mul {n : ℕ} (C : CSSCode n) {E₁ E₂ : pauliQubitGroup n}
    (h₁ : C.InStabilizerModPhase E₁) (h₂ : C.InStabilizerModPhase E₂) :
    C.InStabilizerModPhase (E₁ * E₂) := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  refine ⟨k₁ + k₂, ?_⟩
  have hcomm : Commute E₁ (mkPauli k₂ (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false)) := by
    conv_lhs => rw [← mkPauli_coords E₁]
    rw [commute_mkPauli_iff]
    simp [symplecticInner, binaryDot]
  have hphase_mul :
      mkPauli (k₁ + k₂) (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) =
        mkPauli k₁ (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) *
          mkPauli k₂ (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) := by
    rw [mkPauli_mul]
    simp
  have heq :
      mkPauli (k₁ + k₂) (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) * (E₁ * E₂) =
        (mkPauli k₁ (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) * E₁) *
          (mkPauli k₂ (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) * E₂) := by
    rw [hphase_mul, mul_assoc (mkPauli k₁ _ _), ← mul_assoc (mkPauli k₂ _ _), ← hcomm.eq,
      mul_assoc (mkPauli k₁ _ _), ← mul_assoc E₁]
  rw [heq]
  exact C.stabilizerGroup.mul_mem hk₁ hk₂

/-- Syndrome of $X$-type errors measured by the $Z$-stabilizer checks. -/
noncomputable def zSyndrome {n : ℕ} (C : CSSCode n) (E : pauliQubitGroup n) :
    Fin C.numZChecks → ZMod 2 :=
  fun j ↦ binaryDot (pauliXVec E) (C.zChecks j)

lemma zSyndrome_apply {n : ℕ} (C : CSSCode n) (E : pauliQubitGroup n) (j : Fin C.numZChecks) :
    C.zSyndrome E j = binaryDot (pauliXVec E) (C.zChecks j) := rfl

/-- Syndrome of $Z$-type errors measured by the $X$-stabilizer checks. -/
noncomputable def xSyndrome {n : ℕ} (C : CSSCode n) (E : pauliQubitGroup n) :
    Fin C.numXChecks → ZMod 2 :=
  fun i ↦ binaryDot (C.xChecks i) (pauliZVec E)

lemma xSyndrome_apply {n : ℕ} (C : CSSCode n) (E : pauliQubitGroup n) (i : Fin C.numXChecks) :
    C.xSyndrome E i = binaryDot (C.xChecks i) (pauliZVec E) := rfl

/-- A Pauli operator has trivial syndrome iff it commutes with every $X$- and $Z$-check. -/
def hasTrivialSyndrome {n : ℕ} (C : CSSCode n) (E : pauliQubitGroup n) : Prop :=
  C.zSyndrome E = 0 ∧ C.xSyndrome E = 0

lemma binaryDot_xor_left {n : ℕ} (a₁ a₂ b : Fin n → Bool) :
    binaryDot (fun j ↦ xor (a₁ j) (a₂ j)) b = binaryDot a₁ b + binaryDot a₂ b := by
  simp only [binaryDot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases a₁ j <;> cases a₂ j <;> cases b j <;> decide

lemma binaryDot_xor_right {n : ℕ} (a b₁ b₂ : Fin n → Bool) :
    binaryDot a (fun j ↦ xor (b₁ j) (b₂ j)) = binaryDot a b₁ + binaryDot a b₂ := by
  simp only [binaryDot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases a j <;> cases b₁ j <;> cases b₂ j <;> decide

@[simp]
lemma zSyndrome_mul {n : ℕ} (C : CSSCode n) (E₁ E₂ : pauliQubitGroup n) :
    C.zSyndrome (E₁ * E₂) = C.zSyndrome E₁ + C.zSyndrome E₂ := by
  ext j
  simp [zSyndrome, binaryDot_xor_left]

@[simp]
lemma xSyndrome_mul {n : ℕ} (C : CSSCode n) (E₁ E₂ : pauliQubitGroup n) :
    C.xSyndrome (E₁ * E₂) = C.xSyndrome E₁ + C.xSyndrome E₂ := by
  ext i
  simp [xSyndrome, binaryDot_xor_right]

@[simp]
lemma zSyndrome_inv {n : ℕ} (C : CSSCode n) (E : pauliQubitGroup n) :
    C.zSyndrome E⁻¹ = C.zSyndrome E := by
  ext j
  simp [zSyndrome]

@[simp]
lemma xSyndrome_inv {n : ℕ} (C : CSSCode n) (E : pauliQubitGroup n) :
    C.xSyndrome E⁻¹ = C.xSyndrome E := by
  ext i
  simp [xSyndrome]

lemma hasTrivialSyndrome_mul {n : ℕ} (C : CSSCode n) {E₁ E₂ : pauliQubitGroup n}
    (h₁ : C.hasTrivialSyndrome E₁) (h₂ : C.hasTrivialSyndrome E₂) :
    C.hasTrivialSyndrome (E₁ * E₂) :=
  ⟨by rw [zSyndrome_mul, h₁.1, h₂.1, add_zero],
   by rw [xSyndrome_mul, h₁.2, h₂.2, add_zero]⟩

lemma hasTrivialSyndrome_inv {n : ℕ} (C : CSSCode n) {E : pauliQubitGroup n}
    (h : C.hasTrivialSyndrome E) :
    C.hasTrivialSyndrome E⁻¹ :=
  ⟨by rw [zSyndrome_inv, h.1], by rw [xSyndrome_inv, h.2]⟩

lemma hasTrivialSyndrome_of_mem_stabilizerGroup {n : ℕ} (C : CSSCode n) {S : pauliQubitGroup n}
    (hS : S ∈ C.stabilizerGroup) : C.hasTrivialSyndrome S := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hS
  · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨funext fun j ↦ ?_, funext fun i' ↦ ?_⟩
      · simpa [zSyndrome, xGenerator] using C.checks_commute i j
      · simp [xSyndrome, xGenerator, binaryDot]
    · refine ⟨funext fun j' ↦ ?_, funext fun i ↦ ?_⟩
      · simp [zSyndrome, zGenerator, binaryDot]
      · simpa [xSyndrome, zGenerator] using C.checks_commute i j
  · exact ⟨funext fun _ ↦ by simp [zSyndrome, binaryDot],
      funext fun _ ↦ by simp [xSyndrome, binaryDot]⟩
  · intro _ _ _ _ h₁ h₂
    exact C.hasTrivialSyndrome_mul h₁ h₂
  · intro _ _ h
    exact C.hasTrivialSyndrome_inv h

lemma hasTrivialSyndrome_of_inStabilizerModPhase {n : ℕ} (C : CSSCode n) {S : pauliQubitGroup n}
    (hS : C.InStabilizerModPhase S) : C.hasTrivialSyndrome S := by
  obtain ⟨k, hk⟩ := hS
  obtain ⟨hz, hx⟩ := C.hasTrivialSyndrome_of_mem_stabilizerGroup hk
  rw [zSyndrome_mul] at hz
  rw [xSyndrome_mul] at hx
  have hz0 : C.zSyndrome (mkPauli k (fun _ ↦ false) (fun _ ↦ false)) = 0 := by
    ext j; simp [zSyndrome, binaryDot]
  have hx0 : C.xSyndrome (mkPauli k (fun _ ↦ false) (fun _ ↦ false)) = 0 := by
    ext i; simp [xSyndrome, binaryDot]
  rw [hz0, zero_add] at hz
  rw [hx0, zero_add] at hx
  exact ⟨hz, hx⟩

/-- Two Pauli operators have the same syndrome iff their product `E₁ * E₂` has trivial
syndrome. -/
theorem hasTrivialSyndrome_mul_iff_eq_syndrome {n : ℕ} (C : CSSCode n)
    (E₁ E₂ : pauliQubitGroup n) :
    C.hasTrivialSyndrome (E₁ * E₂) ↔
      C.zSyndrome E₁ = C.zSyndrome E₂ ∧ C.xSyndrome E₁ = C.xSyndrome E₂ := by
  have hz2 : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  simp only [hasTrivialSyndrome, zSyndrome_mul, xSyndrome_mul, funext_iff, Pi.add_apply,
    Pi.zero_apply, hz2]

/-- A CSS code has minimum distance `d` when `1 ≤ d`, every trivial-syndrome Pauli operator of
weight `< d` belongs to `C.stabilizerGroup` up to global phase, and there exists a
non-stabilizer trivial-syndrome logical operator of weight `d`. -/
def IsCodeDistance {n : ℕ} (C : CSSCode n) (d : ℕ) : Prop :=
  1 ≤ d ∧
    (∀ E : pauliQubitGroup n, C.hasTrivialSyndrome E → pauliWeight E < d →
      C.InStabilizerModPhase E) ∧
    (∃ L : pauliQubitGroup n, C.hasTrivialSyndrome L ∧ pauliWeight L = d ∧
      ¬C.InStabilizerModPhase L)

/-- A correction operator `E_hat` corrects a Pauli error `E` iff `E_hat * E` lies in the
stabilizer group up to global phase. -/
def Corrects {n : ℕ} (C : CSSCode n) (E_hat E : pauliQubitGroup n) : Prop :=
  C.InStabilizerModPhase (E_hat * E)

end CSSCode

end SymplecticAndCSS

end Papers.arxiv_2509_06756
