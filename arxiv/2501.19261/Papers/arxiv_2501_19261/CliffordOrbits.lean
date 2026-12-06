module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v1), https://arxiv.org/abs/2501.19261v1, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19261.StabilizerStates

/-!
# Clifford Transvections, Pauli Commutation Counts, and Symplectic Transitivity

This module formalizes the $n$-qubit Pauli product label algebra, the commutation/anticommutation
dichotomy for Pauli strings, Clifford transvections $V_\gamma = \frac{1}{\sqrt{2}}(I + i P_\gamma)$,
exact commutation counts in the $n$-qubit Pauli group, and transitivity of the Clifford group
$\mathcal{C}(2^n)$ on non-identity Pauli strings, anticommuting pairs, and distinct non-identity
commuting pairs.

## Main declarations

- `Papers.arxiv_2501_19261.pauliMulLabel`,
  `Papers.arxiv_2501_19261.pauliString_commute_or_anticommute`,
  `Papers.arxiv_2501_19261.commute_pauliString_pauliMulLabel_iff`:
  componentwise Pauli product labels, the commuting/anticommuting dichotomy with real vs.
  imaginary phases, and bilinear commutation parity.
- `Papers.arxiv_2501_19261.cliffordTransvection`,
  `Papers.arxiv_2501_19261.cliffordTransvection_conj_of_commute`,
  `Papers.arxiv_2501_19261.cliffordTransvection_conj_of_not_commute`,
  `Papers.arxiv_2501_19261.cliffordTransvection_mem_cliffordGroup`:
  Clifford transvection unitaries $V_\gamma \in \mathcal{C}(2^n)$ and their conjugation action on
  commuting and anticommuting Pauli strings.
- `Papers.arxiv_2501_19261.exists_not_commute_pauliString`,
  `Papers.arxiv_2501_19261.exists_commute_and_not_commute_pauliString`,
  `Papers.arxiv_2501_19261.card_commute_pauliString`,
  `Papers.arxiv_2501_19261.card_not_commute_pauliString`,
  `Papers.arxiv_2501_19261.card_commute_commute_pauliString`:
  existence of anticommuting witnesses and exact centralizer cardinalities ($4^n / 2$ and
  $4^n / 4$).
- `Papers.arxiv_2501_19261.cliffordGroup_conj_pauliString_real_sign`,
  `Papers.arxiv_2501_19261.cliffordGroup_signed_transitive_nonidentity`,
  `Papers.arxiv_2501_19261.cliffordGroup_transitive_nonidentity`,
  `Papers.arxiv_2501_19261.cliffordGroup_transitive_anticommuting`,
  `Papers.arxiv_2501_19261.cliffordGroup_transitive_commuting`:
  real-sign conjugation property and symplectic transitivity of $\mathcal{C}(2^n)$.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v1`):
  - Section 2.2, Eqs. (3)–(5) (lines 249–266): Pauli group multiplication, Clifford normalizer
    transvections, and symplectic transitivity on Pauli strings and commuting/anticommuting pairs.

## Formalization Notes

None.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Pauli Commutation Dichotomy, Clifford Transvections, and Symplectic Transitivity -/

/-- Componentwise Pauli product label
$\gamma(\alpha, \beta)_i = \mathrm{singlePauliMulIdx}(\alpha_i, \beta_i)$ satisfying
$P_\alpha P_\beta = \omega_{\alpha,\beta} P_{\gamma(\alpha,\beta)}$. -/
@[nolint defsWithUnderscore]
def pauliMulLabel {n : ℕ} (α β : PauliLabel n) : PauliLabel n :=
  fun i ↦ singlePauliMulIdx (α i) (β i)

/-- Definitional unfolding of `pauliMulLabel`. -/
lemma pauliMulLabel_def {n : ℕ} (α β : PauliLabel n) :
    pauliMulLabel α β = fun i ↦ singlePauliMulIdx (α i) (β i) := by
  rfl

/-- Componentwise evaluation of `pauliMulLabel`. -/
@[simp, grind =]
lemma pauliMulLabel_apply {n : ℕ} (α β : PauliLabel n) (i : Fin n) :
    pauliMulLabel α β i = singlePauliMulIdx (α i) (β i) := by
  rfl

@[simp] private lemma singlePauliMulIdx_zero_left (a : Fin 4) : singlePauliMulIdx 0 a = a := by
  fin_cases a <;> decide

@[simp] private lemma singlePauliMulIdx_zero_right (a : Fin 4) : singlePauliMulIdx a 0 = a := by
  fin_cases a <;> decide

@[simp] private lemma singlePauliMulIdx_self (a : Fin 4) : singlePauliMulIdx a a = 0 := by
  fin_cases a <;> decide

private lemma singlePauliMulIdx_comm (a b : Fin 4) :
    singlePauliMulIdx a b = singlePauliMulIdx b a := by fin_cases a <;> fin_cases b <;> decide

private lemma singlePauliMulIdx_assoc (a b c : Fin 4) :
    singlePauliMulIdx (singlePauliMulIdx a b) c =
      singlePauliMulIdx a (singlePauliMulIdx b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Left identity for `pauliMulLabel`. -/
@[simp] theorem pauliMulLabel_zero_left {n : ℕ} (α : PauliLabel n) : pauliMulLabel 0 α = α := by
  funext i
  simp only [pauliMulLabel_apply, Pi.zero_apply, singlePauliMulIdx_zero_left]

/-- Right identity for `pauliMulLabel`. -/
@[simp] theorem pauliMulLabel_zero_right {n : ℕ} (α : PauliLabel n) : pauliMulLabel α 0 = α := by
  funext i
  simp only [pauliMulLabel_apply, Pi.zero_apply, singlePauliMulIdx_zero_right]

/-- Every Pauli label is an involution under `pauliMulLabel`. -/
@[simp] theorem pauliMulLabel_self {n : ℕ} (α : PauliLabel n) : pauliMulLabel α α = 0 := by
  funext i
  simp only [pauliMulLabel_apply, Pi.zero_apply, singlePauliMulIdx_self]

/-- Commutativity of `pauliMulLabel`. -/
theorem pauliMulLabel_comm {n : ℕ} (α β : PauliLabel n) :
    pauliMulLabel α β = pauliMulLabel β α := by
  funext i
  simp only [pauliMulLabel_apply]
  exact singlePauliMulIdx_comm (α i) (β i)

/-- Associativity of `pauliMulLabel`. -/
theorem pauliMulLabel_assoc {n : ℕ} (α β γ : PauliLabel n) :
    pauliMulLabel (pauliMulLabel α β) γ = pauliMulLabel α (pauliMulLabel β γ) := by
  funext i
  simp only [pauliMulLabel_apply]
  exact singlePauliMulIdx_assoc (α i) (β i) (γ i)

/-- Left cancellation involution for `pauliMulLabel`. -/
@[simp] theorem pauliMulLabel_cancel_left {n : ℕ} (α β : PauliLabel n) :
    pauliMulLabel α (pauliMulLabel α β) = β := by
  rw [← pauliMulLabel_assoc, pauliMulLabel_self, pauliMulLabel_zero_left]

private lemma unitaryConj_one {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    unitaryConj 1 ρ = ρ := by simp [unitaryConj_def]

private lemma unitaryConj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix.unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    unitaryConj (A * B) ρ = unitaryConj A (unitaryConj B ρ) := by
  simp [unitaryConj_def, Matrix.conjTranspose_mul, mul_assoc]

private lemma unitaryConj_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    unitaryConj U (c • ρ) = c • unitaryConj U ρ := by
  simp [unitaryConj_def]

private lemma unitaryConj_mul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (X Y : Matrix ι ι ℂ) :
    unitaryConj U (X * Y) = unitaryConj U X * unitaryConj U Y := by
  have hU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  calc
    U.1 * (X * Y) * U.1ᴴ = U.1 * (X * (U.1ᴴ * U.1) * Y) * U.1ᴴ := by rw [hU, mul_one]
    _ = (U.1 * X * U.1ᴴ) * (U.1 * Y * U.1ᴴ) := by simp only [mul_assoc]

private lemma unitaryConj_inv_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    unitaryConj U⁻¹ (unitaryConj U ρ) = ρ := by
  rw [← unitaryConj_mul, inv_mul_cancel, unitaryConj_one]

private lemma complex_pow_four_eq_one_iff {ω : ℂ} :
    ω ^ 4 = 1 ↔ ω = 1 ∨ ω = -1 ∨ ω = Complex.I ∨ ω = -Complex.I := by
  constructor
  · intro h
    have hfac : (ω - 1) * (ω + 1) * (ω - Complex.I) * (ω + Complex.I) = 0 := by
      calc
        (ω - 1) * (ω + 1) * (ω - Complex.I) * (ω + Complex.I)
            = (ω ^ 2 - 1) * (ω ^ 2 - Complex.I ^ 2) := by ring
        _ = ω ^ 4 - 1 := by rw [Complex.I_sq]; ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
    · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4)))
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num [pow_succ]

private lemma pauliString_ne_zero {n : ℕ} (α : PauliLabel n) : pauliString α ≠ 0 := by
  intro h0
  have htr := congrArg Matrix.trace (show (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) = 0 by
    rw [← pauliString_mul_self α, h0, zero_mul])
  simp only [Matrix.trace_one, card_qubitIdx, Matrix.trace_zero, Nat.cast_pow,
    Nat.cast_ofNat] at htr
  exact pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0) htr

private lemma smul_pauliString_inj {n : ℕ} {ω₁ ω₂ : ℂ} {α β : PauliLabel n}
    (hω₁ : ω₁ ≠ 0) (h : ω₁ • pauliString α = ω₂ • pauliString β) :
    α = β ∧ ω₁ = ω₂ := by
  have hab : α = β := by
    by_contra hne
    have htr := congrArg (fun M ↦ (M * pauliString α).trace) h
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      pauliString_mul_self, pauliString_trace_mul,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne,
      smul_zero, Matrix.trace_one, card_qubitIdx, smul_eq_mul] at htr
    exact mul_ne_zero hω₁ (Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))) htr
  subst hab
  refine ⟨rfl, ?_⟩
  rcases smul_eq_zero.mp (show (ω₁ - ω₂) • pauliString α = 0 by rw [sub_smul, h, sub_self]) with
    h0 | hP
  · exact sub_eq_zero.mp h0
  · exact absurd hP (pauliString_ne_zero α)

private lemma pauliString_mul_phase_dichotomy {n : ℕ} (α β : PauliLabel n) :
    (Commute (pauliString α) (pauliString β) ∧
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        pauliString α * pauliString β = s • pauliString (pauliMulLabel α β)) ∨
    (pauliString α * pauliString β = -(pauliString β * pauliString α) ∧
      ∃ s : ℂ, (s = Complex.I ∨ s = -Complex.I) ∧
        pauliString α * pauliString β = s • pauliString (pauliMulLabel α β)) := by
  let ω : ℂ := ∏ i : Fin n, singlePauliMulPhase (α i) (β i)
  have hω4 : ω ^ 4 = 1 := by
    dsimp [ω]; rw [← Finset.prod_pow]; simp [singlePauliMulPhase_pow_four]
  have hmul : pauliString α * pauliString β = ω • pauliString (pauliMulLabel α β) :=
    pauliString_mul_eq α β
  have hrev : pauliString β * pauliString α = star ω • pauliString (pauliMulLabel α β) := by
    calc
      pauliString β * pauliString α = (pauliString α * pauliString β)ᴴ := by
        rw [Matrix.conjTranspose_mul, pauliString_conjTranspose, pauliString_conjTranspose]
      _ = star ω • pauliString (pauliMulLabel α β) := by
        rw [hmul, Matrix.conjTranspose_smul, pauliString_conjTranspose]
  rcases complex_pow_four_eq_one_iff.mp hω4 with h1 | h2 | h3 | h4
  · left
    refine ⟨?_, 1, Or.inl rfl, by rw [hmul, h1]⟩
    change pauliString α * pauliString β = pauliString β * pauliString α
    rw [hmul, hrev, h1]; simp
  · left
    refine ⟨?_, -1, Or.inr rfl, by rw [hmul, h2]⟩
    change pauliString α * pauliString β = pauliString β * pauliString α
    rw [hmul, hrev, h2]; simp
  · right
    refine ⟨?_, Complex.I, Or.inl rfl, by rw [hmul, h3]⟩
    rw [hmul, hrev, h3]; simp [neg_smul]
  · right
    refine ⟨?_, -Complex.I, Or.inr rfl, by rw [hmul, h4]⟩
    rw [hmul, hrev, h4]; simp [neg_smul]

/-- Any two $n$-qubit Pauli strings either commute or anticommute. -/
theorem pauliString_commute_or_anticommute {n : ℕ} (α β : PauliLabel n) :
    Commute (pauliString α) (pauliString β) ∨
      pauliString α * pauliString β = -(pauliString β * pauliString α) :=
  (pauliString_mul_phase_dichotomy α β).imp And.left And.left

/-- Two $n$-qubit Pauli strings cannot simultaneously commute and anticommute. -/
theorem not_commute_and_anticommute_pauliString {n : ℕ} (α β : PauliLabel n) :
    ¬ (Commute (pauliString α) (pauliString β) ∧
      pauliString α * pauliString β = -(pauliString β * pauliString α)) := by
  rintro ⟨hcomm, hanti⟩
  have h2 : (2 : ℂ) • (pauliString α * pauliString β) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (by simpa [hcomm.eq] using hanti)
  rcases smul_eq_zero.mp h2 with h20 | hprod0
  · norm_num at h20
  · have h1 : (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) = 0 := by
      calc
        (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ)
            = (pauliString α * pauliString β) * (pauliString β * pauliString α) := by
          rw [mul_assoc (pauliString α), ← mul_assoc (pauliString β),
            pauliString_mul_self, one_mul, pauliString_mul_self]
        _ = 0 := by rw [hprod0, zero_mul]
    exact pauliString_ne_zero (0 : PauliLabel n) (by rw [pauliString_zero, h1])

/-- Non-commutation of two $n$-qubit Pauli strings is equivalent to anticommutation. -/
theorem not_commute_pauliString_iff {n : ℕ} (α β : PauliLabel n) :
    ¬ Commute (pauliString α) (pauliString β) ↔
      pauliString α * pauliString β = -(pauliString β * pauliString α) :=
  ⟨fun hnc ↦ (pauliString_commute_or_anticommute α β).resolve_left hnc,
    fun hanti hc ↦ not_commute_and_anticommute_pauliString α β ⟨hc, hanti⟩⟩

/-- Commuting Pauli strings multiply with a real sign $\pm 1$. -/
theorem pauliString_mul_eq_real_sign_of_commute {n : ℕ} {α β : PauliLabel n}
    (h : Commute (pauliString α) (pauliString β)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      pauliString α * pauliString β = s • pauliString (pauliMulLabel α β) := by
  rcases pauliString_mul_phase_dichotomy α β with ⟨_, hs⟩ | ⟨hanti, _⟩
  · exact hs
  · exact absurd ⟨h, hanti⟩ (not_commute_and_anticommute_pauliString α β)

/-- Anticommuting Pauli strings multiply with a purely imaginary phase $\pm i$. -/
theorem pauliString_mul_eq_imag_sign_of_not_commute {n : ℕ} {α β : PauliLabel n}
    (h : ¬ Commute (pauliString α) (pauliString β)) :
    ∃ s : ℂ, (s = Complex.I ∨ s = -Complex.I) ∧
      pauliString α * pauliString β = s • pauliString (pauliMulLabel α β) := by
  rcases pauliString_mul_phase_dichotomy α β with ⟨hc, _⟩ | ⟨_, hs⟩
  · exact absurd hc h
  · exact hs

/-- Bilinear parity of commutation with respect to `pauliMulLabel`. -/
theorem commute_pauliString_pauliMulLabel_iff {n : ℕ} (α β γ : PauliLabel n) :
    Commute (pauliString α) (pauliString (pauliMulLabel β γ)) ↔
      (Commute (pauliString α) (pauliString β) ↔ Commute (pauliString α) (pauliString γ)) := by
  let ω : ℂ := ∏ i : Fin n, singlePauliMulPhase (β i) (γ i)
  have hω4 : ω ^ 4 = 1 := by
    dsimp [ω]; rw [← Finset.prod_pow]; simp [singlePauliMulPhase_pow_four]
  have hω0 : ω ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hω4; exact zero_ne_one hω4
  have hmul : pauliString β * pauliString γ = ω • pauliString (pauliMulLabel β γ) :=
    pauliString_mul_eq β γ
  have hcomm_prod :
      Commute (pauliString α) (pauliString (pauliMulLabel β γ)) ↔
        Commute (pauliString α) (pauliString β * pauliString γ) := by
    simp only [Commute, SemiconjBy, hmul, Matrix.mul_smul, Matrix.smul_mul]
    exact ⟨fun h ↦ by rw [h], fun h ↦ smul_right_injective _ hω0 h⟩
  rw [hcomm_prod]
  by_cases hb : Commute (pauliString α) (pauliString β) <;>
    by_cases hc : Commute (pauliString α) (pauliString γ)
  · simp [hb, hc, hb.mul_right hc]
  · refine ⟨fun hbc ↦ absurd ?_ hc, fun h ↦ False.elim ((iff_false_right hc).mp h hb)⟩
    change pauliString α * pauliString γ = pauliString γ * pauliString α
    calc
      pauliString α * pauliString γ
          = pauliString β * (pauliString α * (pauliString β * pauliString γ)) := by
        rw [← mul_assoc (pauliString α), hb.eq]
        simp only [← mul_assoc, pauliString_mul_self, one_mul]
      _ = pauliString γ * pauliString α := by
        rw [hbc.eq]; simp only [← mul_assoc, pauliString_mul_self, one_mul]
  · refine ⟨fun hbc ↦ absurd ?_ hb, fun h ↦ False.elim ((iff_true_right hc).mp h |> hb)⟩
    change pauliString α * pauliString β = pauliString β * pauliString α
    calc
      pauliString α * pauliString β
          = (pauliString α * (pauliString β * pauliString γ)) * pauliString γ := by
        simp only [mul_assoc, pauliString_mul_self, mul_one]
      _ = pauliString β * pauliString α := by
        rw [hbc.eq, mul_assoc (pauliString β) (pauliString γ), ← hc.eq]
        simp only [mul_assoc, pauliString_mul_self, mul_one]
  · refine ⟨fun _ ↦ by simp [hb, hc], fun _ ↦ ?_⟩
    have hab := (not_commute_pauliString_iff α β).mp hb
    have hac := (not_commute_pauliString_iff α γ).mp hc
    change pauliString α * (pauliString β * pauliString γ) =
      (pauliString β * pauliString γ) * pauliString α
    rw [← mul_assoc, hab, neg_mul, mul_assoc, hac, mul_neg, neg_neg, mul_assoc]

private lemma inv_sqrt_two_mul_self_complex :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]
  congr 1
  norm_cast
  exact Real.mul_self_sqrt (by norm_num)

private lemma star_inv_sqrt_two_complex :
    star ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]

private lemma cliffordTransvection_mem_unitaryGroup {n : ℕ} (γ : PauliLabel n) :
    (((Real.sqrt 2 : ℂ))⁻¹ • (1 + Complex.I • pauliString γ)) ∈
      Matrix.unitaryGroup (QubitIdx n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    pauliString_conjTranspose, star_inv_sqrt_two_complex, Complex.star_def, Complex.conj_I,
    smul_mul_smul_comm, inv_sqrt_two_mul_self_complex]
  have hprod :
      (1 + Complex.I • pauliString γ) * (1 + (-Complex.I) • pauliString γ) =
        (2 : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) := by
    calc
      (1 + Complex.I • pauliString γ) * (1 + (-Complex.I) • pauliString γ)
          = 1 + (-Complex.I) • pauliString γ + Complex.I • pauliString γ +
              (Complex.I * (-Complex.I)) • (pauliString γ * pauliString γ) := by
        rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm]
        abel
      _ = (2 : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) := by
        rw [pauliString_mul_self, show Complex.I * (-Complex.I) = (1 : ℂ) by simp, one_smul,
          neg_smul, add_assoc 1 (-(Complex.I • pauliString γ)), neg_add_cancel, add_zero, two_smul]
  rw [hprod, smul_smul]
  norm_num

/-- The Clifford transvection unitary $V_\gamma = \frac{1}{\sqrt{2}}(I + i P_\gamma) \in
\mathrm{U}(2^n)$ associated with a Pauli label $\gamma \in \mathrm{PauliLabel}\,n$. -/
@[nolint defsWithUnderscore]
noncomputable def cliffordTransvection {n : ℕ} (γ : PauliLabel n) :
    Matrix.unitaryGroup (QubitIdx n) ℂ :=
  ⟨((Real.sqrt 2 : ℂ))⁻¹ • (1 + Complex.I • pauliString γ),
    cliffordTransvection_mem_unitaryGroup γ⟩

/-- Underlying matrix of `cliffordTransvection`. -/
@[simp, grind =]
lemma coe_cliffordTransvection {n : ℕ} (γ : PauliLabel n) :
    ((cliffordTransvection γ : Matrix.unitaryGroup (QubitIdx n) ℂ) :
      Matrix (QubitIdx n) (QubitIdx n) ℂ) =
      ((Real.sqrt 2 : ℂ))⁻¹ • (1 + Complex.I • pauliString γ) := by
  simp [cliffordTransvection]

private lemma cliffordTransvection_conjTranspose {n : ℕ} (γ : PauliLabel n) :
    (cliffordTransvection γ : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ =
      ((Real.sqrt 2 : ℂ))⁻¹ • (1 + (-Complex.I) • pauliString γ) := by
  rw [coe_cliffordTransvection, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, pauliString_conjTranspose,
    star_inv_sqrt_two_complex, Complex.star_def, Complex.conj_I]

private lemma cliffordTransvection_conj_expand {n : ℕ} (s : ℂ) (hs : s ^ 2 = -1)
    (γ α : PauliLabel n) :
    (((Real.sqrt 2 : ℂ))⁻¹ • (1 + s • pauliString γ)) * pauliString α *
        (((Real.sqrt 2 : ℂ))⁻¹ • (1 + (-s) • pauliString γ)) =
      (2 : ℂ)⁻¹ •
        (pauliString α + s • (pauliString γ * pauliString α - pauliString α * pauliString γ) +
          pauliString γ * pauliString α * pauliString γ) := by
  rw [smul_mul_assoc, smul_mul_smul_comm, inv_sqrt_two_mul_self_complex]
  congr 1
  have h1 : (1 + s • pauliString γ) * pauliString α =
      pauliString α + s • (pauliString γ * pauliString α) := by
    rw [add_mul, one_mul, smul_mul_assoc]
  rw [h1, mul_add, add_mul, mul_one, mul_one, mul_smul_comm, add_mul, smul_mul_assoc,
    smul_add, smul_smul, neg_smul, neg_mul, ← sq, hs, neg_neg, one_smul, smul_sub]
  abel

private lemma cliffordTransvection_conj_aux_comm {n : ℕ} (s : ℂ) (hs : s ^ 2 = -1)
    {γ α : PauliLabel n} (hcomm : Commute (pauliString γ) (pauliString α)) :
    (((Real.sqrt 2 : ℂ))⁻¹ • (1 + s • pauliString γ)) * pauliString α *
        (((Real.sqrt 2 : ℂ))⁻¹ • (1 + (-s) • pauliString γ)) = pauliString α := by
  rw [cliffordTransvection_conj_expand s hs γ α, sub_eq_zero.mpr hcomm.eq, smul_zero, add_zero,
    hcomm.eq, mul_assoc, pauliString_mul_self, mul_one, ← two_smul ℂ (pauliString α), smul_smul]
  norm_num

private lemma cliffordTransvection_conj_aux_not_comm {n : ℕ} (s : ℂ) (hs : s ^ 2 = -1)
    {γ α : PauliLabel n} (hcomm : ¬ Commute (pauliString γ) (pauliString α)) :
    (((Real.sqrt 2 : ℂ))⁻¹ • (1 + s • pauliString γ)) * pauliString α *
        (((Real.sqrt 2 : ℂ))⁻¹ • (1 + (-s) • pauliString γ)) =
      s • (pauliString γ * pauliString α) := by
  rw [cliffordTransvection_conj_expand s hs γ α]
  have hanti' : pauliString α * pauliString γ = -(pauliString γ * pauliString α) := by
    rw [(not_commute_pauliString_iff γ α).mp hcomm, neg_neg]
  have h2 : pauliString γ * pauliString α * pauliString γ = -pauliString α := by
    rw [mul_assoc, hanti', mul_neg, ← mul_assoc, pauliString_mul_self, one_mul]
  rw [hanti', sub_neg_eq_add, ← two_smul ℂ (pauliString γ * pauliString α), h2,
    add_comm (pauliString α), add_assoc, add_neg_cancel, add_zero, smul_smul, smul_smul,
    show (2 : ℂ)⁻¹ * s * 2 = s by ring]

/-- Conjugating a commuting Pauli string $P_\alpha$ by `cliffordTransvection γ` fixes $P_\alpha$. -/
theorem cliffordTransvection_conj_of_commute {n : ℕ} {γ α : PauliLabel n}
    (h : Commute (pauliString γ) (pauliString α)) :
    (cliffordTransvection γ : Matrix (QubitIdx n) (QubitIdx n) ℂ) * pauliString α *
      (cliffordTransvection γ : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ = pauliString α := by
  rw [cliffordTransvection_conjTranspose, coe_cliffordTransvection]
  exact cliffordTransvection_conj_aux_comm Complex.I Complex.I_sq h

/-- Conjugating an anticommuting Pauli string $P_\alpha$ by `cliffordTransvection γ` yields
$i P_\gamma P_\alpha$. -/
theorem cliffordTransvection_conj_of_not_commute {n : ℕ} {γ α : PauliLabel n}
    (h : ¬ Commute (pauliString γ) (pauliString α)) :
    (cliffordTransvection γ : Matrix (QubitIdx n) (QubitIdx n) ℂ) * pauliString α *
      (cliffordTransvection γ : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ =
      Complex.I • (pauliString γ * pauliString α) := by
  rw [cliffordTransvection_conjTranspose, coe_cliffordTransvection]
  exact cliffordTransvection_conj_aux_not_comm Complex.I Complex.I_sq h

private lemma isPauliGroupElem_smul {n : ℕ} {ω : ℂ} (hω : ω ^ 4 = 1)
    {U : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hU : isPauliGroupElem U) :
    isPauliGroupElem (ω • U) := by
  rcases hU with ⟨ω', α, hω', rfl⟩
  exact ⟨ω * ω', α, by rw [mul_pow, hω, hω', one_mul], smul_smul ω ω' _⟩

/-- Every Clifford transvection $V_\gamma$ belongs to the $n$-qubit Clifford group
$\mathcal{C}(2^n)$. -/
theorem cliffordTransvection_mem_cliffordGroup {n : ℕ} (γ : PauliLabel n) :
    cliffordTransvection γ ∈ cliffordGroup n := by
  intro U
  constructor
  · rintro ⟨ω, α, hω, rfl⟩
    change isPauliGroupElem (unitaryConj (cliffordTransvection γ) (ω • pauliString α))
    rw [unitaryConj_smul]
    refine isPauliGroupElem_smul hω ?_
    by_cases hc : Commute (pauliString γ) (pauliString α)
    · rw [unitaryConj_def, cliffordTransvection_conj_of_commute hc]
      exact isPauliGroupElem_pauliString α
    · rw [unitaryConj_def, cliffordTransvection_conj_of_not_commute hc]
      exact isPauliGroupElem_smul (by norm_num [pow_succ])
        (isPauliGroupElem_mul (isPauliGroupElem_pauliString γ) (isPauliGroupElem_pauliString α))
  · rintro ⟨ω, α, hω, hEq⟩
    have hU : U = unitaryConj (cliffordTransvection γ)⁻¹ (ω • pauliString α) := by
      rw [← hEq]; exact (unitaryConj_inv_cancel (cliffordTransvection γ) U).symm
    rw [hU, unitaryConj_smul]
    refine isPauliGroupElem_smul hω ?_
    change isPauliGroupElem ((cliffordTransvection γ).1ᴴ * pauliString α *
      (cliffordTransvection γ).1ᴴᴴ)
    rw [Matrix.conjTranspose_conjTranspose, cliffordTransvection_conjTranspose,
      coe_cliffordTransvection]
    have hs : (-Complex.I) ^ 2 = -1 := by simp
    by_cases hc : Commute (pauliString γ) (pauliString α)
    · have haux := cliffordTransvection_conj_aux_comm (-Complex.I) hs hc
      rw [neg_neg] at haux
      rw [haux]
      exact isPauliGroupElem_pauliString α
    · have haux := cliffordTransvection_conj_aux_not_comm (-Complex.I) hs hc
      rw [neg_neg] at haux
      rw [haux]
      exact isPauliGroupElem_smul (by norm_num [pow_succ])
        (isPauliGroupElem_mul (isPauliGroupElem_pauliString γ) (isPauliGroupElem_pauliString α))

private def anticommFin4 : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 1

private lemma singlePauli_anticomm_of_ne {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    singlePauli a * singlePauli b = -(singlePauli b * singlePauli a) := by
  obtain ⟨h12, h21, h13, h31, h23, h32⟩ := singlePauli_mul_offDiag
  have ha' : a = 1 ∨ a = 2 ∨ a = 3 := by
    fin_cases a
    · exact absurd rfl ha
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hb' : b = 1 ∨ b = 2 ∨ b = 3 := by
    fin_cases b
    · exact absurd rfl hb
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  · exact absurd rfl hab
  · rw [h12, h21, ← neg_smul, neg_neg]
  · rw [h13, h31, ← neg_smul]
  · rw [h21, h12, ← neg_smul]
  · exact absurd rfl hab
  · rw [h23, h32, ← neg_smul, neg_neg]
  · rw [h31, h13, ← neg_smul, neg_neg]
  · rw [h32, h23, ← neg_smul]
  · exact absurd rfl hab

private lemma commute_singlePauli_iff (a b : Fin 4) :
    Commute (singlePauli a) (singlePauli b) ↔ a = 0 ∨ b = 0 ∨ a = b := by
  constructor
  · intro hc
    by_contra! hne
    have hanti := singlePauli_anticomm_of_ne hne.1 hne.2.1 hne.2.2
    have h2 : (2 : ℂ) • (singlePauli a * singlePauli b) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (by rw [← hc.eq] at hanti; exact hanti)
    rcases smul_eq_zero.mp h2 with h20 | hprod0
    · norm_num at h20
    · have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
        calc
          (1 : Matrix (Fin 2) (Fin 2) ℂ)
              = (singlePauli a * singlePauli b) * (singlePauli b * singlePauli a) := by
            rw [mul_assoc (singlePauli a), ← mul_assoc (singlePauli b),
              singlePauli_mul_self, one_mul, singlePauli_mul_self]
          _ = 0 := by rw [hprod0, zero_mul]
      have htr := congrArg Matrix.trace h1
      norm_num [Matrix.trace, Fin.sum_univ_two] at htr
  · rintro (rfl | rfl | rfl)
    · rw [singlePauli_zero]; exact Commute.one_left _
    · rw [singlePauli_zero]; exact Commute.one_right _
    · exact Commute.refl _

private lemma pauliString_update_zero_anticommute {n : ℕ} (α : PauliLabel n) (i₀ : Fin n)
    (c : Fin 4) (hc : ¬ Commute (singlePauli (α i₀)) (singlePauli c)) :
    ¬ Commute (pauliString α) (pauliString (Function.update (0 : PauliLabel n) i₀ c)) := by
  rw [not_commute_pauliString_iff]
  have hne : α i₀ ≠ 0 ∧ c ≠ 0 ∧ α i₀ ≠ c := by
    rw [commute_singlePauli_iff] at hc
    push Not at hc
    exact hc
  have hanti : singlePauli (α i₀) * singlePauli c = -(singlePauli c * singlePauli (α i₀)) :=
    singlePauli_anticomm_of_ne hne.1 hne.2.1 hne.2.2
  rw [pauliString_def, pauliString_def, qubitTensorProd_mul, qubitTensorProd_mul]
  have hfn :
      (fun i : Fin n ↦
          singlePauli (α i) * singlePauli (Function.update (0 : PauliLabel n) i₀ c i)) =
        fun i : Fin n ↦
          (if i = i₀ then (-1 : ℂ) else 1) •
            (singlePauli (Function.update (0 : PauliLabel n) i₀ c i) * singlePauli (α i)) := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [hanti]
    · simp [hi]
  rw [hfn, qubitTensorProd_smul, show (∏ i : Fin n, if i = i₀ then (-1 : ℂ) else 1) = -1 by simp,
    neg_one_smul]

private lemma pauliString_update_zero_commute {n : ℕ} (α : PauliLabel n) (i₀ : Fin n)
    (c : Fin 4) (hc : Commute (singlePauli (α i₀)) (singlePauli c)) :
    Commute (pauliString α) (pauliString (Function.update (0 : PauliLabel n) i₀ c)) := by
  change pauliString α * pauliString (Function.update (0 : PauliLabel n) i₀ c) =
    pauliString (Function.update (0 : PauliLabel n) i₀ c) * pauliString α
  rw [pauliString_def, pauliString_def, qubitTensorProd_mul, qubitTensorProd_mul]
  congr 1
  funext i
  by_cases hi : i = i₀
  · subst hi; simp [hc.eq]
  · simp [Function.update_of_ne hi]

private lemma not_commute_singlePauli_anticommFin4 {a : Fin 4} (ha : a ≠ 0) :
    ¬ Commute (singlePauli a) (singlePauli (anticommFin4 a)) := by
  rw [commute_singlePauli_iff]
  fin_cases a <;> simp_all [anticommFin4]

/-- For every non-identity Pauli label $\alpha \ne 0$, there exists a Pauli label $\delta$ whose
Pauli string anticommutes with $P_\alpha$. -/
theorem exists_not_commute_pauliString {n : ℕ} {α : PauliLabel n} (hα : α ≠ 0) :
    ∃ δ : PauliLabel n, ¬ Commute (pauliString α) (pauliString δ) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, α i ≠ 0 := by by_contra! h; exact hα (funext h)
  exact ⟨Function.update (0 : PauliLabel n) i₀ (anticommFin4 (α i₀)),
    pauliString_update_zero_anticommute α i₀ _ (not_commute_singlePauli_anticommFin4 hi₀)⟩

/-- For any $\alpha, \beta \in \mathrm{PauliLabel}\,n$ with $\beta \ne 0$ and $\alpha \ne \beta$,
there exists $\delta \in \mathrm{PauliLabel}\,n$ such that $P_\delta$ commutes with $P_\alpha$ and
anticommutes with $P_\beta$. -/
theorem exists_commute_and_not_commute_pauliString {n : ℕ} {α β : PauliLabel n}
    (hβ : β ≠ 0) (hne : α ≠ β) :
    ∃ δ : PauliLabel n,
      Commute (pauliString α) (pauliString δ) ∧ ¬ Commute (pauliString β) (pauliString δ) := by
  by_cases hex : ∃ j₀ : Fin n, β j₀ ≠ 0 ∧ α j₀ ≠ β j₀
  · rcases hex with ⟨j₀, hβj, hnej⟩
    let c : Fin 4 := if α j₀ = 0 then anticommFin4 (β j₀) else α j₀
    refine ⟨Function.update (0 : PauliLabel n) j₀ c,
      pauliString_update_zero_commute α j₀ c ?_,
      pauliString_update_zero_anticommute β j₀ c ?_⟩
    · rw [commute_singlePauli_iff]
      by_cases ha0 : α j₀ = 0
      · exact Or.inl ha0
      · exact Or.inr (Or.inr (by simp [c, ha0]))
    · by_cases ha0 : α j₀ = 0
      · simpa [c, ha0] using not_commute_singlePauli_anticommFin4 hβj
      · have hc_eq : c = α j₀ := ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ha0
        rw [hc_eq, commute_singlePauli_iff]
        push Not
        exact ⟨hβj, ha0, Ne.symm hnej⟩
  · push Not at hex
    obtain ⟨j₀, hβj⟩ : ∃ j, β j ≠ 0 := by by_contra! h; exact hβ (funext h)
    have hαj : α j₀ = β j₀ := hex j₀ hβj
    obtain ⟨i₀, hnei⟩ : ∃ i, α i ≠ β i := by by_contra! h; exact hne (funext h)
    have hβi : β i₀ = 0 := by by_contra hβi; exact hnei (hex i₀ hβi)
    have hαi : α i₀ ≠ 0 := fun h0 ↦ hnei (h0.trans hβi.symm)
    let δ₁ : PauliLabel n := Function.update (0 : PauliLabel n) j₀ (anticommFin4 (β j₀))
    let δ₂ : PauliLabel n := Function.update (0 : PauliLabel n) i₀ (anticommFin4 (α i₀))
    have hc₁α : ¬ Commute (pauliString α) (pauliString δ₁) := by
      refine pauliString_update_zero_anticommute α j₀ _ ?_
      rw [hαj]
      exact not_commute_singlePauli_anticommFin4 hβj
    have hc₂α : ¬ Commute (pauliString α) (pauliString δ₂) :=
      pauliString_update_zero_anticommute α i₀ _ (not_commute_singlePauli_anticommFin4 hαi)
    have hc₁β : ¬ Commute (pauliString β) (pauliString δ₁) :=
      pauliString_update_zero_anticommute β j₀ _ (not_commute_singlePauli_anticommFin4 hβj)
    have hc₂β : Commute (pauliString β) (pauliString δ₂) :=
      pauliString_update_zero_commute β i₀ _
        (by rw [hβi, commute_singlePauli_iff]; exact Or.inl rfl)
    refine ⟨pauliMulLabel δ₁ δ₂, ?_, ?_⟩ <;>
      rw [commute_pauliString_pauliMulLabel_iff] <;> simp [hc₁α, hc₂α, hc₁β, hc₂β]

/-- The finite set of $n$-qubit Pauli labels $\beta$ whose Pauli string $P_\beta$ commutes with
$P_\alpha$. -/
@[nolint defsWithUnderscore]
noncomputable def commutingPauliFinset {n : ℕ} (α : PauliLabel n) : Finset (PauliLabel n) := by
  classical
  exact Finset.univ.filter fun β : PauliLabel n ↦ Commute (pauliString α) (pauliString β)

/-- Definitional unfolding of `commutingPauliFinset`. -/
lemma commutingPauliFinset_def {n : ℕ} (α : PauliLabel n) :
    commutingPauliFinset α =
      @Finset.filter (PauliLabel n) (fun β ↦ Commute (pauliString α) (pauliString β))
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  classical
  rfl

/-- Membership characterization for `commutingPauliFinset`. -/
@[simp, grind =]
lemma mem_commutingPauliFinset {n : ℕ} (α β : PauliLabel n) :
    β ∈ commutingPauliFinset α ↔ Commute (pauliString α) (pauliString β) := by
  classical
  simp [commutingPauliFinset]

/-- Every Pauli string commutes with $P_0 = I$. -/
@[simp]
lemma commutingPauliFinset_zero (n : ℕ) :
    commutingPauliFinset (0 : PauliLabel n) = Finset.univ := by
  ext β
  simp [Commute.one_left]

/-- For every non-identity Pauli label $\alpha \ne 0$, exactly $4^n / 2$ Pauli labels commute with
$P_\alpha$. -/
theorem card_commute_pauliString {n : ℕ} {α : PauliLabel n} (hα : α ≠ 0) :
    (commutingPauliFinset α).card = 4 ^ n / 2 := by
  obtain ⟨δ, hδ⟩ := exists_not_commute_pauliString hα
  have hbij : (commutingPauliFinset α).card = (commutingPauliFinset α)ᶜ.card := by
    refine Finset.card_bij (fun β _ ↦ pauliMulLabel δ β) ?_ ?_ ?_
    · intro β hβ
      simp only [Finset.mem_compl, mem_commutingPauliFinset] at hβ ⊢
      rw [commute_pauliString_pauliMulLabel_iff]; simp [hδ, hβ]
    · intro β₁ _ β₂ _ heq
      simpa using congrArg (pauliMulLabel δ) heq
    · intro γ hγ
      simp only [Finset.mem_compl, mem_commutingPauliFinset] at hγ
      refine ⟨pauliMulLabel δ γ, ?_, pauliMulLabel_cancel_left δ γ⟩
      simp only [mem_commutingPauliFinset, commute_pauliString_pauliMulLabel_iff]
      simp [hδ, hγ]
  have hsum : (commutingPauliFinset α).card + (commutingPauliFinset α)ᶜ.card = 4 ^ n := by
    rw [Finset.card_add_card_compl, Fintype.card_pi]
    simp
  omega

/-- For every non-identity Pauli label $\alpha \ne 0$, exactly $4^n / 2$ Pauli labels anticommute
with $P_\alpha$. -/
theorem card_not_commute_pauliString {n : ℕ} {α : PauliLabel n} (hα : α ≠ 0) :
    (commutingPauliFinset α)ᶜ.card = 4 ^ n / 2 := by
  have hsum : (commutingPauliFinset α).card + (commutingPauliFinset α)ᶜ.card = 4 ^ n := by
    rw [Finset.card_add_card_compl, Fintype.card_pi]
    simp
  have hc := card_commute_pauliString hα
  have heven : 2 ∣ 4 ^ n := by
    rcases n with _ | m
    · exact absurd (Subsingleton.elim α 0) hα
    · rw [pow_succ]; exact ⟨2 * 4 ^ m, by ring⟩
  omega

/-- For any two distinct non-identity Pauli labels $\alpha, \beta$, exactly $4^n / 4$ Pauli labels
commute with both $P_\alpha$ and $P_\beta$. -/
theorem card_commute_commute_pauliString {n : ℕ} {α β : PauliLabel n}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hne : α ≠ β) :
    (commutingPauliFinset α ∩ commutingPauliFinset β).card = 4 ^ n / 4 := by
  obtain ⟨δ, hδα, hδβ⟩ := exists_commute_and_not_commute_pauliString hβ hne
  set Spp := commutingPauliFinset α ∩ commutingPauliFinset β
  set Spm := commutingPauliFinset α ∩ (commutingPauliFinset β)ᶜ
  have hbij : Spp.card = Spm.card := by
    refine Finset.card_bij (fun ξ _ ↦ pauliMulLabel δ ξ) ?_ ?_ ?_
    · intro ξ hξ
      simp only [Spp, Spm, Finset.mem_inter, Finset.mem_compl, mem_commutingPauliFinset] at hξ ⊢
      rw [commute_pauliString_pauliMulLabel_iff, commute_pauliString_pauliMulLabel_iff]
      simp [hδα, hδβ, hξ.1, hξ.2]
    · intro ξ₁ _ ξ₂ _ heq
      simpa using congrArg (pauliMulLabel δ) heq
    · intro η hη
      simp only [Spm, Finset.mem_inter, Finset.mem_compl, mem_commutingPauliFinset] at hη
      refine ⟨pauliMulLabel δ η, ?_, pauliMulLabel_cancel_left δ η⟩
      simp only [Spp, Finset.mem_inter, mem_commutingPauliFinset,
        commute_pauliString_pauliMulLabel_iff]
      simp [hδα, hδβ, hη.1, hη.2]
  have hunion : Spp ∪ Spm = commutingPauliFinset α := by
    ext ξ; simp [Spp, Spm]
  have hdisj : Disjoint Spp Spm := by
    rw [Finset.disjoint_left]
    intro ξ h1 h2
    simp only [Spp, Spm, Finset.mem_inter, Finset.mem_compl] at h1 h2
    exact h2.2 h1.2
  have hsum : Spp.card + Spm.card = 4 ^ n / 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_commute_pauliString hα]
  have hdvd : 4 ∣ 4 ^ n := by
    rcases n with _ | m
    · exact absurd (Subsingleton.elim α 0) hα
    · exact dvd_pow_self 4 (Nat.succ_ne_zero m)
  omega

/-- Conjugation of any Pauli string $P_\alpha$ by a Clifford unitary $C \in \mathcal{C}(2^n)$ yields
$s P_\beta$ with a real sign $s \in \{1, -1\}$. -/
theorem cliffordGroup_conj_pauliString_real_sign {n : ℕ}
    {C : Matrix.unitaryGroup (QubitIdx n) ℂ} (hC : C ∈ cliffordGroup n) (α : PauliLabel n) :
    ∃ (s : ℂ) (β : PauliLabel n), (s = 1 ∨ s = -1) ∧
      (C : Matrix (QubitIdx n) (QubitIdx n) ℂ) * pauliString α *
        (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ = s • pauliString β := by
  rcases (hC (pauliString α)).mp (isPauliGroupElem_pauliString α) with ⟨ω, β, hω4, hEq⟩
  have hω0 : ω ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hω4; exact zero_ne_one hω4
  have hHerm : (ω • pauliString β)ᴴ = ω • pauliString β := by
    rw [← hEq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, pauliString_conjTranspose, mul_assoc]
  rw [Matrix.conjTranspose_smul, pauliString_conjTranspose] at hHerm
  have hstar : ω = star ω := (smul_pauliString_inj hω0 hHerm.symm).2
  rcases complex_pow_four_eq_one_iff.mp hω4 with rfl | rfl | rfl | rfl
  · exact ⟨1, β, Or.inl rfl, hEq⟩
  · exact ⟨-1, β, Or.inr rfl, hEq⟩
  · exfalso
    have him := congrArg Complex.im hstar
    norm_num [Complex.star_def] at him
  · exfalso
    have him := congrArg Complex.im hstar
    norm_num [Complex.star_def] at him

private lemma transvection_map_anticommuting {n : ℕ} {α β : PauliLabel n}
    (hnc : ¬ Commute (pauliString α) (pauliString β)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      unitaryConj (cliffordTransvection (pauliMulLabel α β)) (pauliString α) =
        s • pauliString β := by
  set γ := pauliMulLabel α β
  have hγa : ¬ Commute (pauliString γ) (pauliString α) := by
    rw [Commute.symm_iff, commute_pauliString_pauliMulLabel_iff]; simp [hnc]
  rw [unitaryConj_def, cliffordTransvection_conj_of_not_commute hγa]
  rcases pauliString_mul_eq_imag_sign_of_not_commute hγa with ⟨ω, hω, hmul⟩
  rw [hmul, pauliMulLabel_comm γ α, pauliMulLabel_cancel_left, smul_smul]
  rcases hω with rfl | rfl
  · exact ⟨-1, Or.inr rfl, by simp⟩
  · exact ⟨1, Or.inl rfl, by simp⟩

private lemma pauliConj_of_commute {n : ℕ} {δ α : PauliLabel n}
    (hc : Commute (pauliString δ) (pauliString α)) :
    unitaryConj ⟨pauliString δ, pauliString_mem_unitaryGroup δ⟩ (pauliString α) =
      pauliString α := by
  rw [unitaryConj_def]
  dsimp
  rw [pauliString_conjTranspose, hc.eq, mul_assoc, pauliString_mul_self, mul_one]

private lemma pauliConj_of_not_commute {n : ℕ} {δ α : PauliLabel n}
    (hnc : ¬ Commute (pauliString δ) (pauliString α)) :
    unitaryConj ⟨pauliString δ, pauliString_mem_unitaryGroup δ⟩ (pauliString α) =
      -pauliString α := by
  rw [unitaryConj_def]
  dsimp
  rw [pauliString_conjTranspose, (not_commute_pauliString_iff δ α).mp hnc, neg_mul,
    mul_assoc, pauliString_mul_self, mul_one]

/-- Signed transitivity of $\mathcal{C}(2^n)$ on non-identity Pauli strings: for any $\alpha, \beta
\ne 0$ and signs $s_1, s_2 \in \{1, -1\}$, there exists $C \in \mathcal{C}(2^n)$ conjugating
$s_1 P_\alpha$ to $s_2 P_\beta$. -/
theorem cliffordGroup_signed_transitive_nonidentity {n : ℕ} {α β : PauliLabel n}
    (hα : α ≠ 0) (hβ : β ≠ 0) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    ∃ C ∈ cliffordGroup n,
      (C : Matrix (QubitIdx n) (QubitIdx n) ℂ) * (s₁ • pauliString α) *
        (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ = s₂ • pauliString β := by
  have hunsigned : ∃ C₀ ∈ cliffordGroup n, ∃ t : ℂ, (t = 1 ∨ t = -1) ∧
      unitaryConj C₀ (pauliString α) = t • pauliString β := by
    by_cases hcomm : Commute (pauliString α) (pauliString β)
    · by_cases heq : α = β
      · subst heq
        exact ⟨1, (cliffordGroup n).one_mem, 1, Or.inl rfl, by simp [unitaryConj_one]⟩
      · obtain ⟨δ₁, hc₁α, hnc₁β⟩ := exists_commute_and_not_commute_pauliString hβ heq
        obtain ⟨δ₂, hc₂β, hnc₂α⟩ := exists_commute_and_not_commute_pauliString hα (Ne.symm heq)
        let μ := pauliMulLabel δ₁ δ₂
        have hμα : ¬ Commute (pauliString α) (pauliString μ) := by
          rw [commute_pauliString_pauliMulLabel_iff]; simp [hc₁α, hnc₂α]
        have hμβ : ¬ Commute (pauliString μ) (pauliString β) := by
          rw [Commute.symm_iff, commute_pauliString_pauliMulLabel_iff]; simp [hnc₁β, hc₂β]
        rcases transvection_map_anticommuting hμα with ⟨t₁, ht₁, hV₁⟩
        rcases transvection_map_anticommuting hμβ with ⟨t₂, ht₂, hV₂⟩
        refine ⟨cliffordTransvection (pauliMulLabel μ β) *
            cliffordTransvection (pauliMulLabel α μ),
          (cliffordGroup n).mul_mem (cliffordTransvection_mem_cliffordGroup _)
            (cliffordTransvection_mem_cliffordGroup _),
          t₁ * t₂, by rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> simp, ?_⟩
        rw [unitaryConj_mul, hV₁, unitaryConj_smul, hV₂, smul_smul]
    · rcases transvection_map_anticommuting hcomm with ⟨t, ht, hV⟩
      exact ⟨cliffordTransvection (pauliMulLabel α β),
        cliffordTransvection_mem_cliffordGroup _, t, ht, hV⟩
  rcases hunsigned with ⟨C₀, hC₀, t, ht, hEq₀⟩
  by_cases hsign : s₁ * t = s₂
  · refine ⟨C₀, hC₀, ?_⟩
    rw [← unitaryConj_def, unitaryConj_smul, hEq₀, smul_smul, hsign]
  · have hneg : s₁ * t = -s₂ := by
      rcases hs₁ with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        simp_all
    obtain ⟨δ, hδ⟩ := exists_not_commute_pauliString hβ
    let Pδ : Matrix.unitaryGroup (QubitIdx n) ℂ := ⟨pauliString δ, pauliString_mem_unitaryGroup δ⟩
    refine ⟨Pδ * C₀, (cliffordGroup n).mul_mem (pauliString_mem_cliffordGroup δ) hC₀, ?_⟩
    have hδsymm : ¬ Commute (pauliString δ) (pauliString β) := fun h ↦ hδ h.symm
    rw [← unitaryConj_def, unitaryConj_mul, unitaryConj_smul, hEq₀,
      unitaryConj_smul, unitaryConj_smul]
    dsimp only [Pδ]
    rw [pauliConj_of_not_commute hδsymm, smul_neg, smul_neg, smul_smul, hneg, neg_smul, neg_neg]

/-- Transitivity of $\mathcal{C}(2^n)$ on non-identity Pauli strings: for any $\alpha, \beta \ne 0$,
there exists $C \in \mathcal{C}(2^n)$ with $C P_\alpha C^{\dagger} = P_\beta$. -/
theorem cliffordGroup_transitive_nonidentity {n : ℕ} {α β : PauliLabel n}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ C ∈ cliffordGroup n,
      (C : Matrix (QubitIdx n) (QubitIdx n) ℂ) * pauliString α *
        (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ = pauliString β := by
  rcases cliffordGroup_signed_transitive_nonidentity hα hβ (Or.inl rfl) (Or.inl rfl) with
    ⟨C, hC, hEq⟩
  exact ⟨C, hC, by simpa using hEq⟩

private lemma cliffordConj_commute_iff {n : ℕ} {C : Matrix.unitaryGroup (QubitIdx n) ℂ}
    {α β α' β' : PauliLabel n} {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hα : unitaryConj C (pauliString α) = s₁ • pauliString α')
    (hβ : unitaryConj C (pauliString β) = s₂ • pauliString β') :
    Commute (pauliString α) (pauliString β) ↔ Commute (pauliString α') (pauliString β') := by
  have hs0 : s₁ * s₂ ≠ 0 := by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
  constructor
  · intro hc
    have heq : (s₁ • pauliString α') * (s₂ • pauliString β') =
        (s₂ • pauliString β') * (s₁ • pauliString α') := by
      rw [← hα, ← hβ, ← unitaryConj_mul_matrix, ← unitaryConj_mul_matrix, hc.eq]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm s₂ s₁] at heq
    exact smul_right_injective _ hs0 heq
  · intro hc'
    have heq : unitaryConj C (pauliString α * pauliString β) =
        unitaryConj C (pauliString β * pauliString α) := by
      rw [unitaryConj_mul_matrix, unitaryConj_mul_matrix, hα, hβ, smul_mul_smul_comm,
        smul_mul_smul_comm, mul_comm s₂ s₁, hc'.eq]
    calc
      pauliString α * pauliString β
          = unitaryConj C⁻¹ (unitaryConj C (pauliString α * pauliString β)) :=
        (unitaryConj_inv_cancel C _).symm
      _ = pauliString β * pauliString α := by rw [heq, unitaryConj_inv_cancel]

private lemma transvection_pair_step {n : ℕ} {α' β₁ β' : PauliLabel n}
    (hmed : Commute (pauliString β₁) (pauliString β') →
      ∃ μ : PauliLabel n,
        Commute (pauliString α') (pauliString (pauliMulLabel β₁ μ)) ∧
        Commute (pauliString α') (pauliString (pauliMulLabel μ β')) ∧
        ¬ Commute (pauliString β₁) (pauliString μ) ∧
        ¬ Commute (pauliString μ) (pauliString β'))
    (hdirect : ¬ Commute (pauliString β₁) (pauliString β') →
      Commute (pauliString α') (pauliString (pauliMulLabel β₁ β'))) :
    ∃ C₂ ∈ cliffordGroup n, ∃ t : ℂ, (t = 1 ∨ t = -1) ∧
      unitaryConj C₂ (pauliString α') = pauliString α' ∧
      unitaryConj C₂ (pauliString β₁) = t • pauliString β' := by
  by_cases hcβ : Commute (pauliString β₁) (pauliString β')
  · obtain ⟨μ, hc₁, hc₂, hnc₁, hnc₂⟩ := hmed hcβ
    rcases transvection_map_anticommuting hnc₁ with ⟨t₁, ht₁, hV₁⟩
    rcases transvection_map_anticommuting hnc₂ with ⟨t₂, ht₂, hV₂⟩
    refine ⟨cliffordTransvection (pauliMulLabel μ β') *
        cliffordTransvection (pauliMulLabel β₁ μ),
      (cliffordGroup n).mul_mem (cliffordTransvection_mem_cliffordGroup _)
        (cliffordTransvection_mem_cliffordGroup _),
      t₁ * t₂, by rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> simp, ?_, ?_⟩
    · rw [unitaryConj_mul, unitaryConj_def (cliffordTransvection (pauliMulLabel β₁ μ)),
        cliffordTransvection_conj_of_commute hc₁.symm, unitaryConj_def,
        cliffordTransvection_conj_of_commute hc₂.symm]
    · rw [unitaryConj_mul, hV₁, unitaryConj_smul, hV₂, smul_smul]
  · rcases transvection_map_anticommuting hcβ with ⟨t, ht, hV⟩
    exact ⟨cliffordTransvection (pauliMulLabel β₁ β'), cliffordTransvection_mem_cliffordGroup _,
      t, ht, by rw [unitaryConj_def, cliffordTransvection_conj_of_commute (hdirect hcβ).symm], hV⟩

/-- Transitivity of $\mathcal{C}(2^n)$ on anticommuting pairs of Pauli strings. -/
theorem cliffordGroup_transitive_anticommuting {n : ℕ} {α β α' β' : PauliLabel n}
    (h : ¬ Commute (pauliString α) (pauliString β))
    (h' : ¬ Commute (pauliString α') (pauliString β')) :
    ∃ C ∈ cliffordGroup n,
      (C : Matrix (QubitIdx n) (QubitIdx n) ℂ) * pauliString α *
        (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ = pauliString α' ∧
      (C : Matrix (QubitIdx n) (QubitIdx n) ℂ) * pauliString β *
        (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ = pauliString β' := by
  have hα : α ≠ 0 := by intro rfl; exact h (by simp [Commute, SemiconjBy])
  have hα' : α' ≠ 0 := by intro rfl; exact h' (by simp [Commute, SemiconjBy])
  rcases cliffordGroup_transitive_nonidentity hα hα' with ⟨C₁, hC₁, hC₁α⟩
  rcases cliffordGroup_conj_pauliString_real_sign hC₁ β with ⟨s₁, β₁, hs₁, hC₁β⟩
  have hnc₁ : ¬ Commute (pauliString α') (pauliString β₁) := by
    rwa [← cliffordConj_commute_iff (Or.inl rfl) hs₁
      (by simpa [unitaryConj_def] using hC₁α) (by simpa [unitaryConj_def] using hC₁β)]
  rcases transvection_pair_step (α' := α') (β₁ := β₁) (β' := β')
    (fun hcβ ↦ by
      refine ⟨pauliMulLabel α' β₁, ?_, ?_, ?_, ?_⟩
      · rw [pauliMulLabel_comm β₁, pauliMulLabel_assoc, pauliMulLabel_self,
          pauliMulLabel_zero_right]
      · rw [commute_pauliString_pauliMulLabel_iff, commute_pauliString_pauliMulLabel_iff]
        simp [hnc₁, h']
      · rw [commute_pauliString_pauliMulLabel_iff]; simp [Commute.symm_iff.not.mp hnc₁]
      · rw [Commute.symm_iff, commute_pauliString_pauliMulLabel_iff]
        simp [Commute.symm_iff.not.mp h', hcβ.symm])
    (fun _ ↦ by rw [commute_pauliString_pauliMulLabel_iff]; simp [hnc₁, h']) with
    ⟨C₂, hC₂, t, ht, hC₂α, hC₂β⟩
  let C₁₂ := C₂ * C₁
  have hC₁₂ : C₁₂ ∈ cliffordGroup n := (cliffordGroup n).mul_mem hC₂ hC₁
  have h₁₂α : unitaryConj C₁₂ (pauliString α) = pauliString α' := by
    rw [unitaryConj_mul, unitaryConj_def C₁, hC₁α, hC₂α]
  have h₁₂β : unitaryConj C₁₂ (pauliString β) = (s₁ * t) • pauliString β' := by
    rw [unitaryConj_mul, unitaryConj_def C₁, hC₁β, unitaryConj_smul, hC₂β, smul_smul]
  rcases (show s₁ * t = 1 ∨ s₁ * t = -1 by
      rcases hs₁ with rfl | rfl <;> rcases ht with rfl | rfl <;> simp) with h1 | hm1
  · exact ⟨C₁₂, hC₁₂, h₁₂α, by simpa [unitaryConj_def, h1] using h₁₂β⟩
  · let Pα' : Matrix.unitaryGroup (QubitIdx n) ℂ :=
      ⟨pauliString α', pauliString_mem_unitaryGroup α'⟩
    refine ⟨Pα' * C₁₂, (cliffordGroup n).mul_mem (pauliString_mem_cliffordGroup α') hC₁₂, ?_, ?_⟩
    · rw [← unitaryConj_def, unitaryConj_mul, h₁₂α]
      dsimp only [Pα']
      exact pauliConj_of_commute (Commute.refl _)
    · rw [← unitaryConj_def, unitaryConj_mul, h₁₂β, hm1, unitaryConj_smul]
      dsimp only [Pα']
      rw [pauliConj_of_not_commute h', smul_neg, neg_one_smul, neg_neg]

private lemma exists_commute_first_anticommute_both {n : ℕ} {α β₁ β₂ : PauliLabel n}
    (hα : α ≠ 0) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (hαβ₁ : α ≠ β₁) (hαβ₂ : α ≠ β₂) :
    ∃ μ : PauliLabel n,
      Commute (pauliString α) (pauliString μ) ∧
      ¬ Commute (pauliString β₁) (pauliString μ) ∧
      ¬ Commute (pauliString β₂) (pauliString μ) := by
  classical
  obtain ⟨δ₁, hδ₁α, hδ₁β₁⟩ := exists_commute_and_not_commute_pauliString hβ₁ hαβ₁
  by_cases hδ₁β₂ : Commute (pauliString β₂) (pauliString δ₁)
  · obtain ⟨δ₂, hδ₂β₁, hδ₂α⟩ := exists_commute_and_not_commute_pauliString hα (Ne.symm hαβ₁)
    have hex_sub : ∃ δ : PauliLabel n,
        Commute (pauliString α) (pauliString δ) ∧
        Commute (pauliString β₁) (pauliString δ) ∧
        ¬ Commute (pauliString β₂) (pauliString δ) := by
      by_contra! hall
      by_cases hδ₂β₂ : Commute (pauliString β₂) (pauliString δ₂)
      · obtain ⟨ξ, hξ⟩ := exists_not_commute_pauliString hβ₂
        let ξ₁ := if Commute (pauliString β₁) (pauliString ξ) then ξ else pauliMulLabel δ₁ ξ
        have hξ₁β₁ : Commute (pauliString β₁) (pauliString ξ₁) := by
          dsimp [ξ₁]; split_ifs with h; · exact h
          rw [commute_pauliString_pauliMulLabel_iff]; simp [hδ₁β₁, h]
        have hξ₁β₂ : ¬ Commute (pauliString β₂) (pauliString ξ₁) := by
          dsimp [ξ₁]; split_ifs; · exact hξ
          rw [commute_pauliString_pauliMulLabel_iff]; simp [hδ₁β₂, hξ]
        let ξ₂ := if Commute (pauliString α) (pauliString ξ₁) then ξ₁ else pauliMulLabel δ₂ ξ₁
        have hξ₂α : Commute (pauliString α) (pauliString ξ₂) := by
          dsimp [ξ₂]; split_ifs with h; · exact h
          rw [commute_pauliString_pauliMulLabel_iff]; simp [hδ₂α, h]
        have hξ₂β₁ : Commute (pauliString β₁) (pauliString ξ₂) := by
          dsimp [ξ₂]; split_ifs; · exact hξ₁β₁
          rw [commute_pauliString_pauliMulLabel_iff]; simp [hδ₂β₁, hξ₁β₁]
        have hξ₂β₂ : ¬ Commute (pauliString β₂) (pauliString ξ₂) := by
          dsimp [ξ₂]; split_ifs; · exact hξ₁β₂
          rw [commute_pauliString_pauliMulLabel_iff]; simp [hδ₂β₂, hξ₁β₂]
        exact hξ₂β₂ (hall ξ₂ hξ₂α hξ₂β₁)
      · obtain ⟨ξ, hξα, hξβ₂⟩ := exists_commute_and_not_commute_pauliString hβ₂ hαβ₂
        let ξ₁ := if Commute (pauliString β₁) (pauliString ξ) then ξ else pauliMulLabel δ₁ ξ
        have hξ₁α : Commute (pauliString α) (pauliString ξ₁) := by
          dsimp [ξ₁]; split_ifs; · exact hξα
          rw [commute_pauliString_pauliMulLabel_iff]; simp [hδ₁α, hξα]
        have hξ₁β₁ : Commute (pauliString β₁) (pauliString ξ₁) := by
          dsimp [ξ₁]; split_ifs with h; · exact h
          rw [commute_pauliString_pauliMulLabel_iff]; simp [hδ₁β₁, h]
        have hξ₁β₂ : ¬ Commute (pauliString β₂) (pauliString ξ₁) := by
          dsimp [ξ₁]; split_ifs; · exact hξβ₂
          rw [commute_pauliString_pauliMulLabel_iff]; simp [hδ₁β₂, hξβ₂]
        exact hξ₁β₂ (hall ξ₁ hξ₁α hξ₁β₁)
    rcases hex_sub with ⟨δ, hδα, hδβ₁, hδβ₂⟩
    refine ⟨pauliMulLabel δ₁ δ, ?_, ?_, ?_⟩ <;>
      rw [commute_pauliString_pauliMulLabel_iff] <;> simp [hδ₁α, hδα, hδ₁β₁, hδβ₁, hδ₁β₂, hδβ₂]
  · exact ⟨δ₁, hδ₁α, hδ₁β₁, hδ₁β₂⟩

/-- Transitivity of $\mathcal{C}(2^n)$ on distinct non-identity commuting pairs of Pauli strings. -/
theorem cliffordGroup_transitive_commuting {n : ℕ} {α β α' β' : PauliLabel n}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hne : α ≠ β) (hc : Commute (pauliString α) (pauliString β))
    (hα' : α' ≠ 0) (hβ' : β' ≠ 0) (hne' : α' ≠ β')
    (hc' : Commute (pauliString α') (pauliString β')) :
    ∃ C ∈ cliffordGroup n,
      (C : Matrix (QubitIdx n) (QubitIdx n) ℂ) * pauliString α *
        (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ = pauliString α' ∧
      (C : Matrix (QubitIdx n) (QubitIdx n) ℂ) * pauliString β *
        (C : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ = pauliString β' := by
  rcases cliffordGroup_transitive_nonidentity hα hα' with ⟨C₁, hC₁, hC₁α⟩
  rcases cliffordGroup_conj_pauliString_real_sign hC₁ β with ⟨s₁, β₁, hs₁, hC₁β⟩
  have hs0 : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hβ₁ : β₁ ≠ 0 := by
    intro rfl
    have hU1 : C₁.1ᴴ * C₁.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp C₁.2
    have htr := congrArg Matrix.trace hC₁β
    rw [Matrix.trace_mul_cycle, hU1, one_mul, pauliString_trace,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hβ, pauliString_zero, Matrix.trace_smul,
      Matrix.trace_one, card_qubitIdx, smul_eq_mul] at htr
    exact mul_ne_zero hs0 (Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))) htr.symm
  have hα'β₁ : α' ≠ β₁ := by
    intro heq; subst heq
    have heqP : s₁ • pauliString α = (1 : ℂ) • pauliString β := by
      rw [one_smul, ← unitaryConj_inv_cancel C₁ (pauliString β), unitaryConj_def C₁, hC₁β,
        ← hC₁α, ← unitaryConj_def C₁, ← unitaryConj_smul, unitaryConj_inv_cancel]
    exact hne (smul_pauliString_inj hs0 heqP).1
  have hc₁ : Commute (pauliString α') (pauliString β₁) :=
    (cliffordConj_commute_iff (Or.inl rfl) hs₁
      (by simpa [unitaryConj_def] using hC₁α) (by simpa [unitaryConj_def] using hC₁β)).mp hc
  rcases transvection_pair_step (α' := α') (β₁ := β₁) (β' := β')
    (fun _ ↦ by
      obtain ⟨μ, hμα', hμβ₁, hμβ'⟩ :=
        exists_commute_first_anticommute_both hα' hβ₁ hβ' hα'β₁ hne'
      refine ⟨μ, ?_, ?_, hμβ₁, fun h ↦ hμβ' h.symm⟩
      · rw [commute_pauliString_pauliMulLabel_iff]; simp [hc₁, hμα']
      · rw [commute_pauliString_pauliMulLabel_iff]; simp [hμα', hc'])
    (fun _ ↦ by rw [commute_pauliString_pauliMulLabel_iff]; simp [hc₁, hc']) with
    ⟨C₂, hC₂, t, ht, hC₂α, hC₂β⟩
  let C₁₂ := C₂ * C₁
  have hC₁₂ : C₁₂ ∈ cliffordGroup n := (cliffordGroup n).mul_mem hC₂ hC₁
  have h₁₂α : unitaryConj C₁₂ (pauliString α) = pauliString α' := by
    rw [unitaryConj_mul, unitaryConj_def C₁, hC₁α, hC₂α]
  have h₁₂β : unitaryConj C₁₂ (pauliString β) = (s₁ * t) • pauliString β' := by
    rw [unitaryConj_mul, unitaryConj_def C₁, hC₁β, unitaryConj_smul, hC₂β, smul_smul]
  rcases (show s₁ * t = 1 ∨ s₁ * t = -1 by
      rcases hs₁ with rfl | rfl <;> rcases ht with rfl | rfl <;> simp) with h1 | hm1
  · exact ⟨C₁₂, hC₁₂, h₁₂α, by simpa [unitaryConj_def, h1] using h₁₂β⟩
  · obtain ⟨δ, hδα', hδβ'⟩ := exists_commute_and_not_commute_pauliString hβ' hne'
    let Pδ : Matrix.unitaryGroup (QubitIdx n) ℂ :=
      ⟨pauliString δ, pauliString_mem_unitaryGroup δ⟩
    refine ⟨Pδ * C₁₂, (cliffordGroup n).mul_mem (pauliString_mem_cliffordGroup δ) hC₁₂, ?_, ?_⟩
    · rw [← unitaryConj_def, unitaryConj_mul, h₁₂α]
      dsimp only [Pδ]
      exact pauliConj_of_commute hδα'.symm
    · rw [← unitaryConj_def, unitaryConj_mul, h₁₂β, hm1, unitaryConj_smul]
      dsimp only [Pδ]
      have hδβ'symm : ¬ Commute (pauliString δ) (pauliString β') := fun h ↦ hδβ' h.symm
      rw [pauliConj_of_not_commute hδβ'symm, smul_neg, neg_one_smul, neg_neg]

end Papers.arxiv_2501_19261
