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

public import Papers.arxiv_2501_19261.CliffordOrbits
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Instances.Matrix
import Mathlib.Data.Finset.Card
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.RepresentationTheory.Compact.Averaging

/-!
# Stabilizer State Characterization, Full Faithfulness, and Finiteness

This module characterizes $n$-qubit stabilizer states as common eigenstates of $2^n$ mutually
commuting Pauli strings, establishes full faithfulness of stabilizer purity, linear stabilizer
entropy, and 2-stabilizer Rényi entropy ($M_{\mathrm{lin}}(\rho) = 0 \iff M_2(\rho) = 0 \iff
\rho \in \mathrm{STAB}$), and proves finiteness and nonemptiness of $\mathrm{STAB}$.

## Main declarations

- `Papers.arxiv_2501_19261.eq_inv_two_pow_smul_sum_trace_pauliString_mul`,
  `Papers.arxiv_2501_19261.stabilizerStates_iff_exists_stabilizerSubgroup`,
  `Papers.arxiv_2501_19261.stabilizerState_eq_inv_two_pow_smul_sum`,
  `Papers.arxiv_2501_19261.stabilizerStates_iff_exists_commuting_eigenstate`:
  Pauli tomography expansion and common signed Pauli eigenstate characterization of $\mathrm{STAB}$.
- `Papers.arxiv_2501_19261.stabilizerPurity_eq_one_iff`,
  `Papers.arxiv_2501_19261.linearStabilizerEntropy_eq_zero_iff`,
  `Papers.arxiv_2501_19261.stabilizerRenyi2_eq_zero_iff`,
  `Papers.arxiv_2501_19261.unitaryConj_mem_stabilizerStates_iff`,
  `Papers.arxiv_2501_19261.bipartiteTensor_mem_stabilizerStates`:
  full faithfulness, Clifford invariance, and tensor-product closure of stabilizer states.
- `Papers.arxiv_2501_19261.nonempty_stabilizerStates`,
  `Papers.arxiv_2501_19261.finite_stabilizerStates`:
  nonemptiness and finiteness of $\mathrm{STAB}$.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v4`):
  - Section 2.2 (lines 261–285): stabilizer eigenstate characterization, faithfulness, Clifford
    invariance, and tensor-product closure.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped Matrix Kronecker

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Pauli Expansion and Common Pauli Eigenstate Characterization -/

/-- Conjugation by identity unitary. -/
lemma unitaryConj_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    unitaryConj 1 ρ = ρ := by simp [unitaryConj_def]

/-- Multiplicativity of unitary conjugation. -/
lemma unitaryConj_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix.unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    unitaryConj (A * B) ρ = unitaryConj A (unitaryConj B ρ) := by
  simp [unitaryConj_def, Matrix.conjTranspose_mul, mul_assoc]

/-- Scalar homogeneity of unitary conjugation. -/
lemma unitaryConj_smul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    unitaryConj U (c • ρ) = c • unitaryConj U ρ := by simp [unitaryConj_def]

/-- Matrix-product preservation under unitary conjugation. -/
lemma unitaryConj_mul_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (X Y : Matrix ι ι ℂ) :
    unitaryConj U (X * Y) = unitaryConj U X * unitaryConj U Y := by
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  calc U.1 * (X * Y) * U.1ᴴ = U.1 * (X * (U.1ᴴ * U.1) * Y) * U.1ᴴ := by rw [hU, mul_one]
    _ = unitaryConj U X * unitaryConj U Y := by simp only [unitaryConj_def, mul_assoc]

/-- Inverse cancellation under unitary conjugation. -/
lemma unitaryConj_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    unitaryConj U⁻¹ (unitaryConj U ρ) = ρ := by
  rw [← unitaryConj_mul_eq, inv_mul_cancel, unitaryConj_one_eq]

/-- Case split on `Fin 2`. -/
lemma fin2_cases (d : Fin 2) : d = 0 ∨ d = 1 := by fin_cases d <;> decide
/-- Case split on `Fin 4`. -/
lemma fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide

/-- Product of `±1`-valued entries is `±1`. -/
lemma prod_pm_one {ι : Type*} [Fintype ι] {f : ι → ℂ} (hf : ∀ i, f i = 1 ∨ f i = -1) :
    ∏ i : ι, f i = 1 ∨ ∏ i : ι, f i = -1 := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => left; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]; rcases hf a with h | h <;> rcases ih with h' | h' <;> simp [h, h']

/-- Diagonal entries of `I` and `Z` are `±1`. -/
lemma singlePauli_diag_pm_one {a : Fin 4} (ha : a = 0 ∨ a = 3) (b : Fin 2) :
    singlePauli a b b = 1 ∨ singlePauli a b b = -1 := by
  rcases ha with rfl | rfl
  · left; simp
  · rcases fin2_cases b with rfl | rfl <;> simp [singlePauli_diag_eq]

private lemma pauliString_ne_zero_local {n : ℕ} (γ : PauliLabel n) : pauliString γ ≠ 0 := by
  intro h0
  have htr := congrArg Matrix.trace (show (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) = 0 by
    rw [← pauliString_mul_self γ, h0, zero_mul])
  simp only [Matrix.trace_one, card_qubitIdx, Matrix.trace_zero, Nat.cast_pow,
    Nat.cast_ofNat] at htr
  exact pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0) htr

private lemma smul_pauliString_inj_local {n : ℕ} {ω₁ ω₂ : ℂ} {α β : PauliLabel n}
    (hω₁ : ω₁ ≠ 0) (h : ω₁ • pauliString α = ω₂ • pauliString β) : α = β ∧ ω₁ = ω₂ := by
  have hab : α = β := by
    by_contra hne
    have htr := congrArg (fun M ↦ (M * pauliString α).trace) h
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      pauliString_mul_self, pauliString_trace_mul, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne,
      smul_zero, Matrix.trace_one, card_qubitIdx, smul_eq_mul] at htr
    exact mul_ne_zero hω₁ (Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))) htr
  subst hab
  rcases smul_eq_zero.mp (show (ω₁ - ω₂) • pauliString α = 0 by rw [sub_smul, h, sub_self]) with
    h0 | hP
  · exact ⟨rfl, sub_eq_zero.mp h0⟩
  · exact absurd hP (pauliString_ne_zero_local α)

private lemma pauliString_conj_bijective {n : ℕ} (U : Matrix.unitaryGroup (QubitIdx n) ℂ)
    {ω : PauliLabel n → ℂ} {f : PauliLabel n → PauliLabel n}
    (hω : ∀ α, ω α ≠ 0) (hf : ∀ α, unitaryConj U (pauliString α) = ω α • pauliString (f α)) :
    Function.Bijective f := by
  refine Finite.injective_iff_bijective.mp fun α₁ α₂ heq ↦ ?_
  have hEq : unitaryConj U (ω α₂ • pauliString α₁) = unitaryConj U (ω α₁ • pauliString α₂) := by
    rw [unitaryConj_smul_eq, unitaryConj_smul_eq, hf α₁, hf α₂, heq, smul_smul, smul_smul, mul_comm]
  exact (smul_pauliString_inj_local (hω α₂)
    (by rw [← unitaryConj_inv_eq U (ω α₂ • pauliString α₁), hEq, unitaryConj_inv_eq])).1

/-- Clifford membership from Pauli-string conjugation. -/
lemma cliffordGroup_of_conj_pauliString {n : ℕ}
    {U : Matrix.unitaryGroup (QubitIdx n) ℂ}
    (hconj : ∀ α : PauliLabel n, ∃ (ω : ℂ) (β : PauliLabel n),
      ω ^ 4 = 1 ∧ unitaryConj U (pauliString α) = ω • pauliString β) : U ∈ cliffordGroup n := by
  classical
  choose ω f hω hf using hconj
  have hωne (α : PauliLabel n) : ω α ≠ 0 := fun h0 ↦ by
    have := hω α; rw [h0, zero_pow (by norm_num)] at this; exact zero_ne_one this
  have hfsurj := (pauliString_conj_bijective U hωne hf).2
  intro M; constructor
  · rintro ⟨ω₀, α, hω₀, rfl⟩
    change isPauliGroupElem (unitaryConj U (ω₀ • pauliString α))
    rw [unitaryConj_smul_eq, hf α, smul_smul]
    exact ⟨ω₀ * ω α, f α, by rw [mul_pow, hω₀, hω α, one_mul], rfl⟩
  · rintro ⟨ω₀, γ, hω₀, hEq⟩; obtain ⟨α, rfl⟩ := hfsurj γ
    have h1 : unitaryConj U M = unitaryConj U ((ω₀ * (ω α)⁻¹) • pauliString α) := by
      rw [unitaryConj_smul_eq, hf α, smul_smul, mul_assoc, inv_mul_cancel₀ (hωne α), mul_one,
        unitaryConj_def, hEq]
    exact ⟨ω₀ * (ω α)⁻¹, α, by rw [mul_pow, inv_pow, hω₀, hω α, inv_one, mul_one],
      by rw [← unitaryConj_inv_eq U M, h1, unitaryConj_inv_eq]⟩

/-- Pauli tomography reconstruction: any $n$-qubit matrix $M$ equals
$\frac{1}{2^n} \sum_{\alpha} \mathrm{Tr}(P_\alpha M) P_\alpha$. -/
theorem eq_inv_two_pow_smul_sum_trace_pauliString_mul {n : ℕ}
    (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    M = ((2 : ℂ) ^ n)⁻¹ • ∑ α : PauliLabel n, (pauliString α * M).trace • pauliString α := by
  ext x y; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply]
  have hsum : ∑ α : PauliLabel n, (∑ u, ∑ v, pauliString α u v * M v u) * pauliString α x y =
      ∑ u, ∑ v, M v u * ∑ α : PauliLabel n, pauliString α u v * pauliString α x y := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hsum]; simp_rw [sum_pauliString_entry_mul]
  have hinner : ∑ u, ∑ v, M v u * (if u = y ∧ v = x then (2 : ℂ) ^ n else 0) =
      M x y * (2 : ℂ) ^ n := by simp [mul_ite, ite_and]
  rw [hinner, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), mul_one]

private lemma trace_pauliString_mul_injective_of_isHermitian {n : ℕ}
    {ρ₁ ρ₂ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (h₁ : ρ₁.IsHermitian) (h₂ : ρ₂.IsHermitian)
    (heq : ∀ α : PauliLabel n, (pauliString α * ρ₁).trace.re = (pauliString α * ρ₂).trace.re) :
    ρ₁ = ρ₂ := by
  rw [eq_inv_two_pow_smul_sum_trace_pauliString_mul ρ₁,
    eq_inv_two_pow_smul_sum_trace_pauliString_mul ρ₂]
  refine congrArg (((2 : ℂ) ^ n)⁻¹ • ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
  rw [trace_pauliString_mul_eq_re_of_isHermitian h₁ α,
    trace_pauliString_mul_eq_re_of_isHermitian h₂ α, heq α]

private def qubitHeadTailEquiv (m : ℕ) : QubitIdx (m + 1) ≃ Fin 2 × QubitIdx m where
  toFun x := (x 0, Fin.tail x); invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x; right_inv p := Prod.ext rfl (by simp)

private def embedHeadMatrix {m : ℕ} (A₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (QubitIdx m) (QubitIdx m) ℂ) : Matrix (QubitIdx (m + 1)) (QubitIdx (m + 1)) ℂ :=
  Matrix.reindex (qubitHeadTailEquiv m).symm (qubitHeadTailEquiv m).symm (A₀ ⊗ₖ B)

private lemma embedHeadMatrix_apply {m : ℕ} (A₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (QubitIdx m) (QubitIdx m) ℂ) (x y : QubitIdx (m + 1)) :
    embedHeadMatrix A₀ B x y = A₀ (x 0) (y 0) * B (Fin.tail x) (Fin.tail y) := rfl

private lemma embedHeadMatrix_mul {m : ℕ} (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (B₁ B₂ : Matrix (QubitIdx m) (QubitIdx m) ℂ) :
    embedHeadMatrix A₁ B₁ * embedHeadMatrix A₂ B₂ = embedHeadMatrix (A₁ * A₂) (B₁ * B₂) := by
  simp only [embedHeadMatrix, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.submatrix_mul_equiv _ _ _ (qubitHeadTailEquiv m), ← Matrix.mul_kronecker_mul]

private lemma embedHeadMatrix_conjTranspose {m : ℕ} (A₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (QubitIdx m) (QubitIdx m) ℂ) :
    (embedHeadMatrix A₀ B)ᴴ = embedHeadMatrix A₀ᴴ Bᴴ := by
  ext x y; simp [embedHeadMatrix_apply, star_mul']

private lemma embedHeadMatrix_smul_right {m : ℕ} (A₀ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (B : Matrix (QubitIdx m) (QubitIdx m) ℂ) :
    embedHeadMatrix A₀ (c • B) = c • embedHeadMatrix A₀ B := by
  ext x y; simp [embedHeadMatrix_apply]; ring

private lemma embedHeadMatrix_one (m : ℕ) :
    embedHeadMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (1 : Matrix (QubitIdx m) (QubitIdx m) ℂ) = 1 := by
  ext x y; simp only [embedHeadMatrix_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun he ↦ absurd he h]
    by_cases h0 : x 0 = y 0
    · simp [h0, show Fin.tail x ≠ Fin.tail y from fun ht ↦ h (funext (Fin.cases h0 (congrFun ht)))]
    · simp [h0]

private lemma embedHeadMatrix_compBasis {m : ℕ} (x' : QubitIdx m) :
    embedHeadMatrix (compBasisState (0 : Fin 2)) (compBasisState x') =
      compBasisState (Fin.cons 0 x') := by
  ext x y; simp only [embedHeadMatrix_apply, compBasisState_apply]
  by_cases h : Fin.cons 0 x' = x ∧ Fin.cons 0 x' = y
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right_iff.mpr fun he ↦ absurd he h]
    by_cases h0 : 0 = x 0 ∧ 0 = y 0
    · have ht : ¬(x' = Fin.tail x ∧ x' = Fin.tail y) := fun ⟨htx, hty⟩ ↦ h
        ⟨funext (Fin.cases h0.1 (congrFun htx)), funext (Fin.cases h0.2 (congrFun hty))⟩
      simp [h0, ht]
    · simp [h0]

private lemma pauliString_cons {m : ℕ} (a : Fin 4) (β : PauliLabel m) :
    pauliString (Fin.cons a β) = embedHeadMatrix (singlePauli a) (pauliString β) := by
  ext x y; simp only [embedHeadMatrix_apply, pauliString_apply, Fin.prod_univ_succ]; rfl

private def liftHeadUnitary {m : ℕ} (U : Matrix.unitaryGroup (QubitIdx m) ℂ) :
    Matrix.unitaryGroup (QubitIdx (m + 1)) ℂ :=
  ⟨embedHeadMatrix 1 U.1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, embedHeadMatrix_conjTranspose,
      embedHeadMatrix_mul, Matrix.conjTranspose_one, one_mul,
      show U.1 * U.1ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.2, embedHeadMatrix_one]⟩

private lemma liftHeadUnitary_mem_cliffordGroup {m : ℕ}
    {C : Matrix.unitaryGroup (QubitIdx m) ℂ} (hC : C ∈ cliffordGroup m) :
    liftHeadUnitary C ∈ cliffordGroup (m + 1) := by
  refine cliffordGroup_of_conj_pauliString fun γ ↦ ?_
  rcases cliffordGroup_conj_pauliString_real_sign hC (Fin.tail γ) with ⟨t, β', ht, hconj⟩
  refine ⟨t, Fin.cons (γ 0) β', by rcases ht with rfl | rfl <;> norm_num, ?_⟩
  change embedHeadMatrix 1 C.1 * pauliString γ * (embedHeadMatrix 1 C.1)ᴴ =
    t • pauliString (Fin.cons (γ 0) β')
  conv_lhs => rw [← Fin.cons_self_tail γ]
  rw [pauliString_cons, embedHeadMatrix_conjTranspose, embedHeadMatrix_mul, embedHeadMatrix_mul,
    Matrix.conjTranspose_one, one_mul, mul_one, hconj, embedHeadMatrix_smul_right, pauliString_cons]

private lemma pauliString_cons_three_zero_anticommute {m : ℕ} {γ : PauliLabel (m + 1)}
    (hγ0 : γ 0 ≠ 0) (hγ3 : γ 0 ≠ 3) :
    ¬ Commute (pauliString (Fin.cons 3 (0 : PauliLabel m))) (pauliString γ) := by
  rw [not_commute_pauliString_iff]
  let z0 : PauliLabel (m + 1) := Fin.cons (3 : Fin 4) (0 : PauliLabel m)
  change pauliString z0 * pauliString γ = -(pauliString γ * pauliString z0)
  rw [pauliString_def, pauliString_def, qubitTensorProd_mul, qubitTensorProd_mul]
  have hanti0 : singlePauli 3 * singlePauli (γ 0) = -(singlePauli (γ 0) * singlePauli 3) := by
    obtain ⟨_, _, h13, h31, h23, h32⟩ := singlePauli_mul_offDiag
    rcases fin4_cases (γ 0) with h | h | h | h <;> try contradiction
    · rw [h, h31, h13, ← neg_smul, neg_neg]
    · rw [h, h32, h23, ← neg_smul]
  have hfn : (fun i : Fin (m + 1) ↦ singlePauli (z0 i) * singlePauli (γ i)) =
      fun i ↦ (if i = 0 then (-1 : ℂ) else 1) • (singlePauli (γ i) * singlePauli (z0 i)) :=
    funext (Fin.cases (by
      change singlePauli 3 * singlePauli (γ 0) = (-1 : ℂ) • (singlePauli (γ 0) * singlePauli 3)
      rw [hanti0, neg_one_smul]) (fun j ↦ by simp [z0]))
  rw [hfn, qubitTensorProd_smul,
    show (∏ i : Fin (m + 1), if i = 0 then (-1 : ℂ) else 1) = -1 by simp, neg_one_smul]

private lemma stabilizerSubgroup_unitaryConj {n : ℕ}
    {C : Matrix.unitaryGroup (QubitIdx n) ℂ} (hC : C ∈ cliffordGroup n)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} {H : Finset (PauliLabel n)} {s : PauliLabel n → ℂ}
    (hcard : H.card = 2 ^ n) (hs : ∀ α ∈ H, s α = 1 ∨ s α = -1)
    (hcomm : ∀ α ∈ H, ∀ β ∈ H, Commute (pauliString α) (pauliString β) ∧ pauliMulLabel α β ∈ H)
    (heig : ∀ α ∈ H, (s α • pauliString α) * ρ = ρ) :
    ∃ (H' : Finset (PauliLabel n)) (s' : PauliLabel n → ℂ) (f : PauliLabel n ≃ PauliLabel n),
      H' = H.image f ∧ H'.card = 2 ^ n ∧ (∀ γ ∈ H', s' γ = 1 ∨ s' γ = -1) ∧
      (∀ γ₁ ∈ H', ∀ γ₂ ∈ H',
        Commute (pauliString γ₁) (pauliString γ₂) ∧ pauliMulLabel γ₁ γ₂ ∈ H') ∧
      (∀ γ ∈ H', (s' γ • pauliString γ) * unitaryConj C ρ = unitaryConj C ρ) ∧
      (∀ α ∈ H, unitaryConj C (s α • pauliString α) = s' (f α) • pauliString (f α)) := by
  classical
  choose t f₀ ht hf₀ using fun α : PauliLabel n ↦ cliffordGroup_conj_pauliString_real_sign hC α
  have hf (α : PauliLabel n) : unitaryConj C (pauliString α) = t α • pauliString (f₀ α) := hf₀ α
  have htnz (α : PauliLabel n) : t α ≠ 0 := by rcases ht α with h | h <;> simp [h]
  have hfbij := pauliString_conj_bijective C htnz hf
  let e := Equiv.ofBijective f₀ hfbij
  let s' : PauliLabel n → ℂ := fun γ ↦ s (e.symm γ) * t (e.symm γ)
  have hse (α : PauliLabel n) : s' (f₀ α) = s α * t α := by
    change s (e.symm (e α)) * t (e.symm (e α)) = s α * t α; rw [e.symm_apply_apply]
  refine ⟨H.image f₀, s', e, rfl, by rw [Finset.card_image_of_injective H hfbij.1, hcard],
    ?_, ?_, ?_, ?_⟩
  · rintro γ hγ; rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    rw [hse]; rcases hs α hα with h | h <;> rcases ht α with h' | h' <;> simp [h, h']
  · intro γ₁ hγ₁ γ₂ hγ₂; rcases Finset.mem_image.mp hγ₁ with ⟨α₁, hα₁, rfl⟩
    rcases Finset.mem_image.mp hγ₂ with ⟨α₂, hα₂, rfl⟩; obtain ⟨hcb, hmb⟩ := hcomm α₁ hα₁ α₂ hα₂
    have hcomm_f : Commute (pauliString (f₀ α₁)) (pauliString (f₀ α₂)) := by
      have heq : (t α₁ • pauliString (f₀ α₁)) * (t α₂ • pauliString (f₀ α₂)) =
          (t α₂ • pauliString (f₀ α₂)) * (t α₁ • pauliString (f₀ α₁)) := by
        rw [← hf α₁, ← hf α₂, ← unitaryConj_mul_mat, ← unitaryConj_mul_mat, hcb.eq]
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (t α₂) (t α₁)] at heq
      exact smul_right_injective _ (mul_ne_zero (htnz α₁) (htnz α₂)) heq
    refine ⟨hcomm_f, ?_⟩
    rcases pauliString_mul_eq_real_sign_of_commute hcb with ⟨u, hu, hmul_b⟩
    rcases pauliString_mul_eq_real_sign_of_commute hcomm_f with ⟨v, _, hmul_f⟩
    have h1 : (u * t (pauliMulLabel α₁ α₂)) • pauliString (f₀ (pauliMulLabel α₁ α₂)) =
        (t α₁ * t α₂ * v) • pauliString (pauliMulLabel (f₀ α₁) (f₀ α₂)) := by
      rw [← smul_smul, ← hf, ← unitaryConj_smul_eq, ← hmul_b, unitaryConj_mul_mat, hf α₁, hf α₂,
        smul_mul_smul_comm, hmul_f, smul_smul]
    have hu0 : u * t (pauliMulLabel α₁ α₂) ≠ 0 :=
      mul_ne_zero (by rcases hu with rfl | rfl <;> norm_num) (htnz _)
    rw [← (smul_pauliString_inj_local hu0 h1).1]; exact Finset.mem_image_of_mem f₀ hmb
  · rintro γ hγ; rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    rw [hse, show ((s α * t α) • pauliString (f₀ α)) * unitaryConj C ρ =
      unitaryConj C ((s α • pauliString α) * ρ) by
        rw [unitaryConj_mul_mat, unitaryConj_smul_eq, hf α, smul_smul], heig α hα]
  · intro α _; change unitaryConj C (s α • pauliString α) = s' (f₀ α) • pauliString (f₀ α)
    rw [hse, unitaryConj_smul_eq, hf α, smul_smul]

private lemma stabilizerStates_compBasis_subgroup {n : ℕ} (x : QubitIdx n) :
    ∃ (H : Finset (PauliLabel n)) (s : PauliLabel n → ℂ),
      H.card = 2 ^ n ∧ (∀ α ∈ H, s α = 1 ∨ s α = -1) ∧
      (∀ α ∈ H, ∀ β ∈ H, Commute (pauliString α) (pauliString β) ∧ pauliMulLabel α β ∈ H) ∧
      (∀ α ∈ H, (s α • pauliString α) * compBasisState x = compBasisState x) := by
  classical
  let H : Finset (PauliLabel n) := Finset.univ.filter fun α : PauliLabel n ↦ ∀ i, α i = 0 ∨ α i = 3
  let s : PauliLabel n → ℂ := fun α ↦ pauliString α x x
  have hcard : H.card = 2 ^ n := by
    have hbij : H.card = Fintype.card (Fin n → Fin 2) :=
      Finset.card_bij (fun α _ i ↦ if α i = 0 then 0 else 1) (fun _ _ ↦ by simp)
        (fun α₁ h₁ α₂ h₂ heq ↦ funext fun i ↦ by
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          have hi := congrFun heq i; rcases h₁ i with h1 | h1 <;> rcases h₂ i with h2 | h2 <;>
            simp_all)
        (fun b _ ↦ ⟨fun i ↦ if b i = 0 then 0 else 3, by
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i; split_ifs <;> simp,
          funext fun i ↦ by rcases fin2_cases (b i) with h | h <;> simp [h]⟩)
    rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  refine ⟨H, s, hcard, ?_, ?_, ?_⟩
  · intro α hα; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    dsimp only [s]; rw [pauliString_apply]
    exact prod_pm_one fun i ↦ singlePauli_diag_pm_one (hα i) (x i)
  · intro α hα β hβ; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hα hβ
    refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩⟩
    · change pauliString α * pauliString β = pauliString β * pauliString α
      rw [pauliString_def, pauliString_def, qubitTensorProd_mul, qubitTensorProd_mul]; congr 1
      funext i; rcases hα i with ha | ha <;> rcases hβ i with hb | hb <;> rw [ha, hb] <;> simp
    · rcases hα i with ha | ha <;> rcases hβ i with hb | hb <;>
        rw [pauliMulLabel_apply, ha, hb] <;> simp [singlePauliMulIdx_def]
  · intro α hα; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    have hs_sq : s α * s α = 1 := by
      rcases prod_pm_one (fun i ↦ singlePauli_diag_pm_one (hα i) (x i)) with h | h <;>
        simp [s, pauliString_apply, h]
    have hcol (i : QubitIdx n) : pauliString α i x = if i = x then s α else 0 := by
      split_ifs with hix
      · subst hix; rfl
      · obtain ⟨k, hk⟩ : ∃ k, i k ≠ x k := by by_contra! hall; exact hix (funext hall)
        rw [pauliString_apply]; refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rcases hα k with hak | hak <;> rw [hak]
        · simp [hk]
        · rcases fin2_cases (i k) with hi | hi <;> rcases fin2_cases (x k) with hx | hx <;>
            simp_all
    ext i j; rw [Matrix.smul_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, compBasisState_apply]
    by_cases hxj : x = j
    · subst hxj; rw [Finset.sum_eq_single x (fun k _ hkx ↦ by simp [Ne.symm hkx]) (by simp)]
      simp only [↓reduceIte, true_and, hcol i]
      by_cases hix : i = x
      · subst hix; simp only [↓reduceIte, mul_one, and_self]; exact hs_sq
      · simp [hix, Ne.symm hix]
    · simp [hxj]

private lemma stabilizerStates_of_subgroup :
    ∀ (n : ℕ) {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ}, IsPureStateMatrix ρ →
      ∀ (H : Finset (PauliLabel n)) (s : PauliLabel n → ℂ),
        H.card = 2 ^ n → (∀ α ∈ H, s α = 1 ∨ s α = -1) →
        (∀ α ∈ H, ∀ β ∈ H, Commute (pauliString α) (pauliString β) ∧ pauliMulLabel α β ∈ H) →
        (∀ α ∈ H, (s α • pauliString α) * ρ = ρ) → ρ ∈ stabilizerStates n
  | 0, ρ, hρ, _, _, _, _, _, _ => by
    refine ⟨1, (cliffordGroup 0).one_mem, 0, ?_⟩
    rw [← unitaryConj_def, unitaryConj_one_eq]; ext i j
    have htr : ρ.trace = ρ i j := by
      rw [Matrix.trace, Fintype.sum_eq_single i (fun k hk ↦ absurd (Subsingleton.elim k i) hk),
        Matrix.diag_apply, Subsingleton.elim i j]
    rw [← htr, hρ.2.2, compBasisState_apply, ite_eq_left_iff.mpr fun h ↦
      absurd ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩ h]
  | m + 1, ρ, hρ, H, s, hcard, hs, hcomm_mul, heig => by
    classical
    obtain ⟨α₀, hα₀, hα₀_ne⟩ : ∃ α₀ ∈ H, α₀ ≠ 0 := by
      by_contra! hall
      have hle : H.card ≤ 1 := (Finset.card_le_card fun α hα ↦
        Finset.mem_singleton.mpr (hall α hα)).trans (by simp)
      have h2ge : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2; omega
    let z0 : PauliLabel (m + 1) := Fin.cons 3 0
    have hz0_ne : z0 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [z0] at h0
    rcases cliffordGroup_signed_transitive_nonidentity hα₀_ne hz0_ne
      (hs α₀ hα₀) (Or.inl rfl) with ⟨C₁, hC₁, hC₁α₀⟩
    let ρ₁ := unitaryConj C₁ ρ; have hρ₁ : IsPureStateMatrix ρ₁ := hρ.unitaryConj C₁
    obtain ⟨H₁, s₁, f, hH₁_eq, hH₁_card, hs₁, hcomm₁, heig₁, hf_conj⟩ :=
      stabilizerSubgroup_unitaryConj hC₁ hcard hs hcomm_mul heig
    have hfα₀ : f α₀ = z0 ∧ s₁ z0 = 1 := by
      have hRHS : unitaryConj C₁ (s α₀ • pauliString α₀) = (1 : ℂ) • pauliString z0 := by
        simpa [unitaryConj_def] using hC₁α₀
      have hs0 : s₁ (f α₀) ≠ 0 := by
        rcases hs₁ (f α₀) (by rw [hH₁_eq]; exact Finset.mem_image_of_mem f hα₀) with h | h <;>
          simp [h]
      obtain ⟨hf_eq, hs_eq⟩ := smul_pauliString_inj_local hs0 ((hf_conj α₀ hα₀).symm.trans hRHS)
      exact ⟨hf_eq, by rwa [hf_eq] at hs_eq⟩
    have hz0_mem : z0 ∈ H₁ := by rw [hH₁_eq, ← hfα₀.1]; exact Finset.mem_image_of_mem f hα₀
    have hz0_eig : pauliString z0 * ρ₁ = ρ₁ := by
      have h := heig₁ z0 hz0_mem; rwa [hfα₀.2, one_smul] at h
    have hx_zero (x y : QubitIdx (m + 1)) (hx0 : x 0 ≠ 0) : ρ₁ x y = 0 := by
      have hact : (pauliString z0 * ρ₁) x y = (-1 : ℂ) * ρ₁ x y := by
        rw [show z0 = Fin.cons 3 0 from rfl, pauliString_cons, pauliString_zero, Matrix.mul_apply,
          Finset.sum_eq_single x (fun k _ hkx ↦ by
            rw [embedHeadMatrix_apply, Matrix.one_apply]
            by_cases h0 : x 0 = k 0
            · simp [h0, show Fin.tail x ≠ Fin.tail k from
                fun ht ↦ hkx (funext (Fin.cases h0 (congrFun ht))).symm]
            · rcases fin2_cases (x 0) with hx | hx <;> rcases fin2_cases (k 0) with hk | hk <;>
                simp_all) (by simp),
          embedHeadMatrix_apply, Matrix.one_apply_eq, mul_one, singlePauli_diag_eq]
        simp [(fin2_cases (x 0)).resolve_left hx0]
      have h2 : (2 : ℂ) * ρ₁ x y = 0 := by
        have hxy := congrFun (congrFun hz0_eig x) y
        rw [hact, neg_one_mul] at hxy; rw [two_mul]; exact add_eq_zero_iff_neg_eq.mpr hxy
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    let ρ' : Matrix (QubitIdx m) (QubitIdx m) ℂ :=
      Matrix.of fun x' y' ↦ ρ₁ (Fin.cons 0 x') (Fin.cons 0 y')
    have hρ₁_emb : ρ₁ = embedHeadMatrix (compBasisState (0 : Fin 2)) ρ' := by
      ext x y; simp only [embedHeadMatrix_apply, compBasisState_apply]
      by_cases h0 : x 0 = 0 ∧ y 0 = 0
      · have hx : Fin.cons 0 (Fin.tail x) = x := funext (Fin.cases h0.1.symm fun _ ↦ rfl)
        have hy : Fin.cons 0 (Fin.tail y) = y := funext (Fin.cases h0.2.symm fun _ ↦ rfl)
        simp only [h0.1, h0.2, and_self, ↓reduceIte, one_mul, ρ', Matrix.of_apply]; rw [hx, hy]
      · have hnot : ρ₁ x y = 0 := by
          by_cases hx0 : x 0 = 0
          · rw [← hρ₁.1.apply x y, hx_zero y x (fun hy ↦ h0 ⟨hx0, hy⟩), star_zero]
          · exact hx_zero x y hx0
        simp [show ¬(0 = x 0 ∧ 0 = y 0) from fun h ↦ h0 ⟨h.1.symm, h.2.symm⟩, hnot]
    have hsum_tail (g : QubitIdx (m + 1) → ℂ) (hg : ∀ z : QubitIdx (m + 1), z 0 ≠ 0 → g z = 0) :
        ∑ z : QubitIdx (m + 1), g z = ∑ z' : QubitIdx m, g (Fin.cons 0 z') := by
      rw [← (qubitHeadTailEquiv m).symm.sum_comp, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.isValue, qubitHeadTailEquiv, Equiv.coe_fn_symm_mk]
      rw [Finset.sum_eq_zero (fun z' _ ↦ hg (Fin.cons (1 : Fin 2) z') (by simp)), add_zero]
    have hρ' : IsPureStateMatrix ρ' := by
      refine ⟨by ext x' y'; simp [ρ', hρ₁.1.apply], ?_, ?_⟩
      · ext x' y'; have hsq := congrFun (congrFun hρ₁.2.1 (Fin.cons 0 x')) (Fin.cons 0 y')
        rwa [Matrix.mul_apply, hsum_tail _ (fun z hz ↦ by simp [hx_zero z _ hz])] at hsq
      · have htr := hρ₁.2.2; change ∑ i, ρ₁ i i = 1 at htr
        change ∑ x', ρ₁ (Fin.cons 0 x') (Fin.cons 0 x') = 1
        rwa [← hsum_tail _ (fun z hz ↦ hx_zero z z hz)]
    have hγ_diag : ∀ γ ∈ H₁, γ 0 = 0 ∨ γ 0 = 3 := fun γ hγ ↦ by
      by_contra! hne
      exact pauliString_cons_three_zero_anticommute hne.1 hne.2 (hcomm₁ z0 hz0_mem γ hγ).1
    let H₁₀ : Finset (PauliLabel (m + 1)) := H₁.filter (fun γ ↦ γ 0 = 0)
    have hH₁₀_card : H₁₀.card = 2 ^ m := by
      let H₁₃ : Finset (PauliLabel (m + 1)) := H₁.filter (fun γ ↦ γ 0 = 3)
      have hbij : H₁₀.card = H₁₃.card := Finset.card_bij (fun γ _ ↦ pauliMulLabel z0 γ)
        (fun γ hγ ↦ Finset.mem_filter.mpr ⟨(hcomm₁ z0 hz0_mem γ (Finset.mem_filter.mp hγ).1).2,
          by simp [z0, (Finset.mem_filter.mp hγ).2, singlePauliMulIdx_def]⟩)
        (fun _ _ _ _ heq ↦ by simpa using congrArg (pauliMulLabel z0) heq)
        (fun η hη ↦ ⟨pauliMulLabel z0 η, Finset.mem_filter.mpr
          ⟨(hcomm₁ z0 hz0_mem η (Finset.mem_filter.mp hη).1).2,
            by simp [z0, (Finset.mem_filter.mp hη).2, singlePauliMulIdx_def]⟩,
          pauliMulLabel_cancel_left z0 η⟩)
      have hunion : H₁₀ ∪ H₁₃ = H₁ := by
        ext γ; simp only [H₁₀, H₁₃, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun h ↦ (hγ_diag γ h).elim (fun h0 ↦ Or.inl ⟨h, h0⟩) (fun h3 ↦ Or.inr ⟨h, h3⟩)⟩
      have hdisj : Disjoint H₁₀ H₁₃ := Finset.disjoint_left.mpr fun γ h1 h2 ↦ by
        have h0 := (Finset.mem_filter.mp h1).2; have h3 := (Finset.mem_filter.mp h2).2; omega
      have hsum : H₁₀.card + H₁₃.card = 2 ^ (m + 1) := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hH₁_card]
      rw [pow_succ] at hsum; omega
    let H' : Finset (PauliLabel m) := H₁₀.image Fin.tail
    let s' : PauliLabel m → ℂ := fun β ↦ s₁ (Fin.cons 0 β)
    have htail_inj : Set.InjOn Fin.tail (H₁₀ : Set (PauliLabel (m + 1))) := fun γ₁ h₁ γ₂ h₂ heq ↦
      funext (Fin.cases ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        (fun j ↦ congrFun heq j))
    have hcons_mem : ∀ {β : PauliLabel m}, β ∈ H' → Fin.cons 0 β ∈ H₁₀ := fun hβ ↦ by
      rcases Finset.mem_image.mp hβ with ⟨γ, hγ, rfl⟩
      have hcons : Fin.cons 0 (Fin.tail γ) = γ := by
        conv_lhs => rw [← (Finset.mem_filter.mp hγ).2]
        exact Fin.cons_self_tail γ
      rwa [hcons]
    have ih := stabilizerStates_of_subgroup m hρ' H' s'
      (by rw [Finset.card_image_of_injOn htail_inj, hH₁₀_card])
      (fun β hβ ↦ hs₁ (Fin.cons 0 β) (Finset.mem_filter.mp (hcons_mem hβ)).1)
      (fun β₁ hβ₁ β₂ hβ₂ ↦ by
        obtain ⟨hcm, hmm⟩ := hcomm₁ _ (Finset.mem_filter.mp (hcons_mem hβ₁)).1 _
          (Finset.mem_filter.mp (hcons_mem hβ₂)).1
        refine ⟨?_, ?_⟩
        · change pauliString β₁ * pauliString β₂ = pauliString β₂ * pauliString β₁
          have hcm_emb : embedHeadMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)
              (pauliString β₁ * pauliString β₂) =
              embedHeadMatrix 1 (pauliString β₂ * pauliString β₁) := by
            simpa [pauliString_cons, singlePauli_zero, embedHeadMatrix_mul] using hcm.eq
          ext x' y'; have he := congrFun (congrFun hcm_emb (Fin.cons 0 x')) (Fin.cons 0 y')
          rwa [embedHeadMatrix_apply, embedHeadMatrix_apply, Fin.cons_zero, Fin.cons_zero,
            Matrix.one_apply_eq, one_mul, one_mul] at he
        · have hmul_cons : pauliMulLabel (Fin.cons 0 β₁) (Fin.cons 0 β₂) =
              Fin.cons 0 (pauliMulLabel β₁ β₂) :=
            funext (Fin.cases (by simp [singlePauliMulIdx_def]) fun j ↦ by simp)
          rw [hmul_cons] at hmm
          exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hmm, by simp⟩, Fin.tail_cons _ _⟩)
      (fun β hβ ↦ by
        have he := heig₁ (Fin.cons 0 β) (Finset.mem_filter.mp (hcons_mem hβ)).1
        have he_emb : embedHeadMatrix (compBasisState (0 : Fin 2))
            ((s' β • pauliString β) * ρ') = embedHeadMatrix (compBasisState (0 : Fin 2)) ρ' := by
          calc _ = embedHeadMatrix ((1 : Matrix (Fin 2) (Fin 2) ℂ) * compBasisState 0)
                  ((s' β • pauliString β) * ρ') := by rw [one_mul]
            _ = (s' β • pauliString (Fin.cons 0 β)) * ρ₁ := by
                  rw [← embedHeadMatrix_mul, hρ₁_emb, pauliString_cons, singlePauli_zero,
                    embedHeadMatrix_smul_right, Matrix.smul_mul]
            _ = ρ₁ := he
            _ = embedHeadMatrix (compBasisState (0 : Fin 2)) ρ' := hρ₁_emb
        ext x' y'
        simpa [embedHeadMatrix_apply, compBasisState_apply] using
          congrFun (congrFun he_emb (Fin.cons 0 x')) (Fin.cons 0 y'))
    rcases ih with ⟨C', hC', x', hρ'_eq⟩
    refine ⟨C₁⁻¹ * liftHeadUnitary C',
      (cliffordGroup (m + 1)).mul_mem ((cliffordGroup (m + 1)).inv_mem hC₁)
        (liftHeadUnitary_mem_cliffordGroup hC'), Fin.cons 0 x', ?_⟩
    have hρ₁_eq : ρ₁ = unitaryConj (liftHeadUnitary C') (compBasisState (Fin.cons 0 x')) := by
      change _ = embedHeadMatrix 1 C'.1 * compBasisState (Fin.cons 0 x') *
        (embedHeadMatrix 1 C'.1)ᴴ
      rw [← embedHeadMatrix_compBasis, embedHeadMatrix_conjTranspose, embedHeadMatrix_mul,
        embedHeadMatrix_mul, Matrix.conjTranspose_one, one_mul, mul_one, ← hρ'_eq, ← hρ₁_emb]
    rw [← unitaryConj_def, unitaryConj_mul_eq, ← hρ₁_eq, unitaryConj_inv_eq]

/-- **Common Pauli eigenstate characterization of stabilizer states** (Section 2.2, line 265):
a pure state $\rho$ belongs to $\mathrm{STAB}$ if and only if there exist a commuting Pauli subgroup
$H$ of cardinality $2^n$ and signs $s : H \to \{\pm 1\}$ such that $(s(\alpha) P_\alpha)\rho = \rho$
for all $\alpha \in H$. -/
theorem stabilizerStates_iff_exists_stabilizerSubgroup {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    ρ ∈ stabilizerStates n ↔
      ∃ (H : Finset (PauliLabel n)) (s : PauliLabel n → ℂ),
        H.card = 2 ^ n ∧ (∀ α ∈ H, s α = 1 ∨ s α = -1) ∧
        (∀ α ∈ H, ∀ β ∈ H, Commute (pauliString α) (pauliString β) ∧ pauliMulLabel α β ∈ H) ∧
        (∀ α ∈ H, (s α • pauliString α) * ρ = ρ) := by
  constructor
  · rintro ⟨C, hC, x, rfl⟩
    obtain ⟨H₀, s₀, hcard, hs₀, hcomm₀, heig₀⟩ := stabilizerStates_compBasis_subgroup x
    obtain ⟨H', s', _, _, hcard', hs', hcomm', heig', _⟩ :=
      stabilizerSubgroup_unitaryConj hC hcard hs₀ hcomm₀ heig₀
    exact ⟨H', s', hcard', hs', hcomm', heig'⟩
  · rintro ⟨H, s, hcard, hs, hcomm_mul, heig⟩
    exact stabilizerStates_of_subgroup n hρ H s hcard hs hcomm_mul heig

/-- Density-matrix projector formula for any stabilizer state given its stabilizer subgroup $H$ and
sign character $s$: $\rho = \frac{1}{2^n} \sum_{\alpha \in H} s(\alpha) P_\alpha$. -/
theorem stabilizerState_eq_inv_two_pow_smul_sum {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ)
    {H : Finset (PauliLabel n)} {s : PauliLabel n → ℂ} (hcard : H.card = 2 ^ n)
    (hs : ∀ α ∈ H, s α = 1 ∨ s α = -1) (heig : ∀ α ∈ H, (s α • pauliString α) * ρ = ρ) :
    ρ = ((2 : ℂ) ^ n)⁻¹ • ∑ α ∈ H, s α • pauliString α := by
  classical
  have htr_mem (α : PauliLabel n) (hα : α ∈ H) : (pauliString α * ρ).trace = s α := by
    have hs2 : s α * s α = 1 := by rcases hs α hα with h | h <;> simp [h]
    have h1 := congrArg (fun M ↦ s α * M.trace) (heig α hα)
    rwa [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, hs2, one_mul, hρ.2.2,
      mul_one] at h1
  have hsum_H : ∑ α ∈ H, pauliTomography ρ α = 1 := by
    have htom (α : PauliLabel n) (hα : α ∈ H) : pauliTomography ρ α = ((2 : ℝ) ^ n)⁻¹ := by
      have hre : (pauliString α * ρ).trace.re = 1 ∨ (pauliString α * ρ).trace.re = -1 := by
        rw [htr_mem α hα]; rcases hs α hα with h | h <;> simp [h]
      have hsq : ((pauliString α * ρ).trace.re) ^ 2 = 1 := by rcases hre with h | h <;> simp [h]
      rw [pauliTomography_def, hsq, one_div]
    rw [Finset.sum_congr rfl htom, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_inv_cancel₀ (pow_ne_zero n (by norm_num))]
  have hsum_compl : ∑ α ∈ Hᶜ, pauliTomography ρ α = 0 := by
    have htot := hρ.sum_pauliTomography_eq_one
    rw [← Finset.sum_add_sum_compl H (pauliTomography ρ), hsum_H] at htot; linarith
  have htr_not_mem (α : PauliLabel n) (hα : α ∉ H) : (pauliString α * ρ).trace = 0 := by
    have htom0 : pauliTomography ρ α = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦ pauliTomography_nonneg ρ β).mp hsum_compl α
        (Finset.mem_compl.mpr hα)
    rw [pauliTomography_def, div_eq_zero_iff] at htom0
    have hre0 : (pauliString α * ρ).trace.re = 0 :=
      htom0.elim sq_eq_zero_iff.mp fun h ↦ absurd h (pow_ne_zero n (by norm_num))
    rw [trace_pauliString_mul_eq_re_of_isHermitian hρ.1 α, hre0, Complex.ofReal_zero]
  conv_lhs => rw [eq_inv_two_pow_smul_sum_trace_pauliString_mul ρ]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H)
    (fun α ↦ (pauliString α * ρ).trace • pauliString α)]
  have hF1 : Finset.univ.filter (· ∈ H) = H := by ext α; simp
  have hF2 : ∑ α ∈ Finset.univ.filter (· ∉ H), (pauliString α * ρ).trace • pauliString α = 0 :=
    Finset.sum_eq_zero fun α hα ↦ by rw [htr_not_mem α (Finset.mem_filter.mp hα).2, zero_smul]
  rw [hF1, hF2, add_zero]; exact Finset.sum_congr rfl fun α hα ↦ by rw [htr_mem α hα]

/-- **Vector eigenstate characterization of stabilizer states** (Section 2.2, line 265):
a normalized pure state vector $|\psi\rangle$ gives a stabilizer state $|\psi\rangle\langle\psi|
\in \mathrm{STAB}$ if and only if it is a common eigenstate of $2^n$ mutually commuting signed
Pauli strings $s(\alpha) P_\alpha |\psi\rangle = |\psi\rangle$. -/
theorem stabilizerStates_iff_exists_commuting_eigenstate {n : ℕ}
    {ψ : EuclideanSpace ℂ (QubitIdx n)} (hψ : ‖ψ‖ = 1) :
    Matrix.pureStateDensity ψ ∈ stabilizerStates n ↔
      ∃ (H : Finset (PauliLabel n)) (s : PauliLabel n → ℂ),
        H.card = 2 ^ n ∧ (∀ α ∈ H, s α = 1 ∨ s α = -1) ∧
        (∀ α ∈ H, ∀ β ∈ H, Commute (pauliString α) (pauliString β) ∧ pauliMulLabel α β ∈ H) ∧
        (∀ α ∈ H, (pauliString α) *ᵥ ψ.ofLp = s α • ψ.ofLp) := by
  rw [stabilizerStates_iff_exists_stabilizerSubgroup (isPureStateMatrix_pureStateDensity hψ)]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : QubitIdx n, star (ψ.ofLp j₀) ≠ 0 := by
    by_contra! hall; have h0 : ψ = 0 := PiLp.ext fun j ↦ star_eq_zero.mp (hall j)
    rw [h0, norm_zero] at hψ; norm_num at hψ
  have heig_iff (α : PauliLabel n) {c : ℂ} (hc : c = 1 ∨ c = -1) :
      (c • pauliString α) * Matrix.pureStateDensity ψ = Matrix.pureStateDensity ψ ↔
        (pauliString α) *ᵥ ψ.ofLp = c • ψ.ofLp := by
    have hhc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
    have hentry (i j : QubitIdx n) :
        ((c • pauliString α) * Matrix.pureStateDensity ψ) i j =
          c * (pauliString α *ᵥ ψ.ofLp) i * star (ψ.ofLp j) := by
      rw [Matrix.smul_mul]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.pureStateDensity_apply,
        Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    constructor
    · intro hmat; ext i; have hi := congrFun (congrFun hmat i) j₀
      rw [hentry, Matrix.pureStateDensity_apply] at hi
      simpa [← mul_assoc, hhc] using congrArg (c * ·) (mul_right_cancel₀ hj₀ hi)
    · intro hvec; ext i j
      rw [hentry, hvec, Matrix.pureStateDensity_apply]; simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_assoc c, ← mul_assoc c c, hhc, one_mul]
  constructor <;> rintro ⟨H, s, hcard, hs, hcomm, heig⟩ <;>
    exact ⟨H, s, hcard, hs, hcomm, fun α hα ↦
      by first | exact (heig_iff α (hs α hα)).mp (heig α hα) |
        exact (heig_iff α (hs α hα)).mpr (heig α hα)⟩

/-! ### Part 2: Full Faithfulness and Resource-Theory Properties -/

private lemma eig_of_trace_pauliString_sq_eq_one {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ)
    {α : PauliLabel n} (hsq : ((pauliString α * ρ).trace.re) ^ 2 = 1) :
    (((pauliString α * ρ).trace.re : ℂ) • pauliString α) * ρ = ρ := by
  let s : ℂ := ((pauliString α * ρ).trace.re : ℂ)
  have hs : s = 1 ∨ s = -1 := by
    rcases sq_eq_one_iff.mp hsq with h | h <;> [left; right] <;> simp [s, h]
  have hs2 : s * s = 1 := by rcases hs with h | h <;> simp [h]
  have htr : (pauliString α * ρ).trace = s := trace_pauliString_mul_eq_re_of_isHermitian hρ.1 α
  let X := (1 - s • pauliString α) * ρ
  have hXH : Xᴴ = ρ * (1 - s • pauliString α) := by
    have hstar : star s = s := by rcases hs with h | h <;> simp [h]
    rw [Matrix.conjTranspose_mul, hρ.1.eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, pauliString_conjTranspose, hstar]
  have hsq_op : (1 - s • pauliString α) * (1 - s • pauliString α) =
      (2 : ℂ) • (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) - (2 * s) • pauliString α := by
    calc _ = 1 - s • pauliString α - s • pauliString α +
              (s * s) • (pauliString α * pauliString α) := by
            simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul]; abel
      _ = _ := by
            rw [hs2, pauliString_mul_self, one_smul, two_smul ℂ (1 : Matrix _ _ ℂ),
              show (2 * s) • pauliString α = s • pauliString α + s • pauliString α by
                rw [two_mul, add_smul]]
            abel
  have hcyc : (ρ * pauliString α * ρ).trace = s := by
    rw [Matrix.trace_mul_cycle, hρ.2.1, Matrix.trace_mul_comm, htr]
  have hXtr : (Xᴴ * X).trace = 0 := by
    calc (Xᴴ * X).trace
        = (ρ * ((1 - s • pauliString α) * (1 - s • pauliString α)) * ρ).trace := by
            rw [hXH]; simp only [X, mul_assoc]
      _ = ((2 : ℂ) • (ρ * ρ) - (2 * s) • (ρ * pauliString α * ρ)).trace := by
            rw [hsq_op]; simp [mul_sub, sub_mul]
      _ = 0 := by
            rw [hρ.2.1, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
              smul_eq_mul, hρ.2.2, hcyc, mul_one, mul_assoc, hs2, mul_one, sub_self]
  have hX0 := eq_zero_of_trace_conjTranspose_mul_self_re_eq_zero (by rw [hXtr]; rfl)
  dsimp only [X] at hX0; rw [sub_mul, one_mul, Matrix.smul_mul] at hX0
  simpa [s, Matrix.smul_mul] using (sub_eq_zero.mp hX0).symm

/-- **Full faithfulness of stabilizer purity** (Section 2.2, line 284): for any pure state
$\rho$, $\mathrm{SP}(\rho) = 1 \iff \rho \in \mathrm{STAB}$. -/
theorem stabilizerPurity_eq_one_iff {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    stabilizerPurity ρ = 1 ↔ ρ ∈ stabilizerStates n := by
  classical
  refine ⟨fun hsp ↦ ?_, stabilizerPurity_eq_one_of_mem_stabilizerStates⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  let term (α : PauliLabel n) : ℝ := pauliTomography ρ α * (1 - (2 : ℝ) ^ n * pauliTomography ρ α)
  have hnonneg (α : PauliLabel n) : 0 ≤ term α := by
    have h1 : (2 : ℝ) ^ n * pauliTomography ρ α ≤ 1 := by
      rw [pauliTomography_def, mul_div_cancel₀ _ h2pos.ne']
      have habs := abs_le.mp (hρ.abs_trace_pauliString_mul_re_le_one α); nlinarith
    exact mul_nonneg (pauliTomography_nonneg ρ α) (sub_nonneg.mpr h1)
  have hsum0 : ∑ α : PauliLabel n, term α = 0 := by
    have hexp : ∑ α : PauliLabel n, term α = ∑ α : PauliLabel n, pauliTomography ρ α -
        (2 : ℝ) ^ n * ∑ α : PauliLabel n, pauliTomography ρ α ^ 2 := by
      simp_rw [term, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hexp, hρ.sum_pauliTomography_eq_one,
      ← stabilizerPurity_eq_sum_pauliTomography_sq_of_isHermitian hρ.1, hsp, sub_self]
  have hterm0 (α : PauliLabel n) : term α = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦ hnonneg β).mp hsum0 α (Finset.mem_univ α)
  let H : Finset (PauliLabel n) :=
    Finset.univ.filter fun α : PauliLabel n ↦ ((pauliString α * ρ).trace.re) ^ 2 = 1
  let s : PauliLabel n → ℂ := fun α ↦ ((pauliString α * ρ).trace.re : ℂ)
  have hmem_sq (α : PauliLabel n) :
      ((pauliString α * ρ).trace.re) ^ 2 = 1 ∨ pauliTomography ρ α = 0 :=
    (mul_eq_zero.mp (hterm0 α)).elim Or.inr fun h1 ↦
      Or.inl (by rw [pauliTomography_def, mul_div_cancel₀ _ h2pos.ne'] at h1; linarith)
  have hcard : H.card = 2 ^ n := by
    have htot := hρ.sum_pauliTomography_eq_one
    rw [← Finset.sum_add_sum_compl H (pauliTomography ρ),
      Finset.sum_congr rfl (fun α hα ↦ by
        rw [pauliTomography_def, (Finset.mem_filter.mp hα).2, one_div]),
      Finset.sum_congr rfl (fun α hα ↦ (hmem_sq α).resolve_left fun hsq ↦
        Finset.mem_compl.mp hα (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hsq⟩)),
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at htot
    exact Nat.cast_injective (R := ℝ) <| by
      calc ((H.card : ℕ) : ℝ) = ((H.card : ℝ) * ((2 : ℝ) ^ n)⁻¹) * (2 : ℝ) ^ n := by
            rw [mul_assoc, inv_mul_cancel₀ h2pos.ne', mul_one]
        _ = ((2 ^ n : ℕ) : ℝ) := by rw [htot, one_mul]; push_cast; rfl
  have hs_pm (α : PauliLabel n) (hα : α ∈ H) : s α = 1 ∨ s α = -1 := by
    rcases sq_eq_one_iff.mp (Finset.mem_filter.mp hα).2 with h | h <;> [left; right] <;> simp [s, h]
  have heig (α : PauliLabel n) (hα : α ∈ H) : (s α • pauliString α) * ρ = ρ :=
    eig_of_trace_pauliString_sq_eq_one hρ (Finset.mem_filter.mp hα).2
  have hcomm_mul (α : PauliLabel n) (hα : α ∈ H) (β : PauliLabel n) (hβ : β ∈ H) :
      Commute (pauliString α) (pauliString β) ∧ pauliMulLabel α β ∈ H := by
    have hmul_act {u v : PauliLabel n} (hu : u ∈ H) (hv : v ∈ H) :
        (pauliString u * pauliString v) * ρ = (s u * s v) • ρ := by
      have hsu : s u * s u = 1 := by rcases hs_pm u hu with h | h <;> simp [h]
      have hsv : s v * s v = 1 := by rcases hs_pm v hv with h | h <;> simp [h]
      have h1 : ((s u * s v) • (pauliString u * pauliString v)) * ρ = ρ := by
        calc _ = (s u • pauliString u) * ((s v • pauliString v) * ρ) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc, mul_comm (s u)]
          _ = ρ := by rw [heig v hv, heig u hu]
      simpa [Matrix.smul_mul, smul_smul, mul_mul_mul_comm, hsu, hsv] using
        congrArg ((s u * s v) • ·) h1
    have heq_ab := hmul_act hα hβ
    have heq_ba : (pauliString β * pauliString α) * ρ = (s α * s β) • ρ := by
      rw [hmul_act hβ hα, mul_comm]
    have hcomm : Commute (pauliString α) (pauliString β) := by
      by_contra hnc
      have h20 : (2 : ℂ) • ((s α * s β) • ρ) = 0 := by
        rw [two_smul, add_eq_zero_iff_eq_neg]
        calc (s α * s β) • ρ = (pauliString α * pauliString β) * ρ := heq_ab.symm
          _ = -((pauliString β * pauliString α) * ρ) := by
                rw [(not_commute_pauliString_iff α β).mp hnc, neg_mul]
          _ = -((s α * s β) • ρ) := by rw [heq_ba]
      have hs0 : s α * s β ≠ 0 :=
        mul_ne_zero (by rcases hs_pm α hα with h | h <;> simp [h])
          (by rcases hs_pm β hβ with h | h <;> simp [h])
      have htr := congrArg Matrix.trace h20
      rw [Matrix.trace_smul, Matrix.trace_smul, hρ.2.2, Matrix.trace_zero] at htr
      exact absurd htr (mul_ne_zero (by norm_num) (mul_ne_zero hs0 one_ne_zero))
    refine ⟨hcomm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases pauliString_mul_eq_real_sign_of_commute hcomm with ⟨u, hu, hmul⟩
    have hu2 : u * u = 1 := by rcases hu with rfl | rfl <;> norm_num
    have h1 := congrArg (fun M ↦ u * (M * ρ).trace) hmul
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, hu2, one_mul, heq_ab,
      Matrix.trace_smul, hρ.2.2, smul_eq_mul, mul_one, mul_comm u] at h1
    rw [← h1]
    rcases hs_pm α hα with h1' | h1' <;> rcases hs_pm β hβ with h2' | h2' <;>
      rcases hu with h3' | h3' <;> simp [h1', h2', h3']
  exact (stabilizerStates_iff_exists_stabilizerSubgroup hρ).mpr
    ⟨H, s, hcard, hs_pm, hcomm_mul, heig⟩

/-- **Full faithfulness of linear stabilizer entropy** (Section 2.2, line 284): for any pure
state $\rho$, $M_{\mathrm{lin}}(\rho) = 0 \iff \rho \in \mathrm{STAB}$. -/
theorem linearStabilizerEntropy_eq_zero_iff {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    linearStabilizerEntropy ρ = 0 ↔ ρ ∈ stabilizerStates n := by
  rw [linearStabilizerEntropy_def, sub_eq_zero, eq_comm, stabilizerPurity_eq_one_iff hρ]

/-- **Full faithfulness of 2-stabilizer Rényi entropy** (Section 2.2, line 284): for any pure
state $\rho$, $M_2(\rho) = 0 \iff \rho \in \mathrm{STAB}$. -/
theorem stabilizerRenyi2_eq_zero_iff {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    stabilizerRenyi2 ρ = 0 ↔ ρ ∈ stabilizerStates n := by
  rw [stabilizerRenyi2_def, neg_eq_zero, Real.log_eq_zero]
  have hpos := hρ.stabilizerPurity_pos
  simp [hpos.ne', (by linarith : stabilizerPurity ρ ≠ -1), stabilizerPurity_eq_one_iff hρ]

/-- Clifford invariance of stabilizer state membership:
$C \rho C^{\dagger} \in \mathrm{STAB} \iff \rho \in \mathrm{STAB}$ for all
$C \in \mathcal{C}(2^n)$. -/
theorem unitaryConj_mem_stabilizerStates_iff {n : ℕ}
    {C : Matrix.unitaryGroup (QubitIdx n) ℂ} (hC : C ∈ cliffordGroup n)
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    unitaryConj C ρ ∈ stabilizerStates n ↔ ρ ∈ stabilizerStates n := by
  constructor
  · rintro ⟨D, hD, x, hEq⟩
    refine ⟨C⁻¹ * D, (cliffordGroup n).mul_mem ((cliffordGroup n).inv_mem hC) hD, x, ?_⟩
    rw [← unitaryConj_def, unitaryConj_mul_eq, unitaryConj_def D, ← hEq, unitaryConj_inv_eq]
  · rintro ⟨D, hD, x, rfl⟩
    refine ⟨C * D, (cliffordGroup n).mul_mem hC hD, x, ?_⟩
    rw [← unitaryConj_def, ← unitaryConj_mul_eq, unitaryConj_def]

private lemma isPureStateMatrix_bipartiteTensor {nA nB : ℕ}
    {ρA : Matrix (QubitIdx nA) (QubitIdx nA) ℂ} {ρB : Matrix (QubitIdx nB) (QubitIdx nB) ℂ}
    (hA : IsPureStateMatrix ρA) (hB : IsPureStateMatrix ρB) :
    IsPureStateMatrix (bipartiteTensor ρA ρB) := by
  refine ⟨by ext x y; simp [bipartiteTensor_apply, star_mul', hA.1.apply, hB.1.apply], ?_, ?_⟩
  · simp only [bipartiteTensor_def, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_mul_equiv _ _ _ (qubitSplitEquiv nA nB), ← Matrix.mul_kronecker_mul,
      hA.2.1, hB.2.1]
  · simp only [Matrix.trace, Matrix.diag_apply, bipartiteTensor_apply]
    rw [(qubitSplitEquiv nA nB).sum_comp fun p ↦ ρA p.1 p.1 * ρB p.2 p.2, Fintype.sum_prod_type]
    dsimp only; rw [← Finset.sum_mul_sum]
    change ρA.trace * ρB.trace = 1; rw [hA.2.2, hB.2.2, mul_one]

/-- Closure of stabilizer states under bipartite tensor product:
$\rho_A \in \mathrm{STAB}_{n_A}, \rho_B \in \mathrm{STAB}_{n_B} \implies
\rho_A \otimes \rho_B \in \mathrm{STAB}_{n_A + n_B}$. -/
theorem bipartiteTensor_mem_stabilizerStates {nA nB : ℕ}
    {ρA : Matrix (QubitIdx nA) (QubitIdx nA) ℂ} {ρB : Matrix (QubitIdx nB) (QubitIdx nB) ℂ}
    (hA : ρA ∈ stabilizerStates nA) (hB : ρB ∈ stabilizerStates nB) :
    bipartiteTensor ρA ρB ∈ stabilizerStates (nA + nB) := by
  have hpA : IsPureStateMatrix ρA := by
    rcases hA with ⟨C, _, x, rfl⟩; exact (isPureStateMatrix_compBasisState x).unitaryConj C
  have hpB : IsPureStateMatrix ρB := by
    rcases hB with ⟨C, _, x, rfl⟩; exact (isPureStateMatrix_compBasisState x).unitaryConj C
  have hpAB := isPureStateMatrix_bipartiteTensor hpA hpB
  rw [← stabilizerPurity_eq_one_iff hpAB, stabilizerPurity_bipartiteTensor hpA.1 hpB.1,
    stabilizerPurity_eq_one_of_mem_stabilizerStates hA,
    stabilizerPurity_eq_one_of_mem_stabilizerStates hB, mul_one]

/-! ### Part 3: Finiteness of $\mathrm{STAB}$ -/

/-- Real part of `star z * z` equals `Complex.normSq z`. -/
lemma re_star_mul_self_local (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Phase-closedness of Pauli group elements. -/
lemma isPauliGroupElem_smul_local {n : ℕ} {ω : ℂ} (hω : ω ^ 4 = 1)
    {U : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hU : isPauliGroupElem U) :
    isPauliGroupElem (ω • U) := by
  rcases hU with ⟨ω', α, hω', rfl⟩
  exact ⟨ω * ω', α, by rw [mul_pow, hω, hω', one_mul], smul_smul ω ω' _⟩

/-- Every stabilizer state is a pure density matrix. -/
lemma isPureStateMatrix_of_mem_stabilizerStates {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : ρ ∈ stabilizerStates n) :
    IsPureStateMatrix ρ := by
  rcases hρ with ⟨C, _, x, rfl⟩; exact (isPureStateMatrix_compBasisState x).unitaryConj C

private lemma prod_pm_one_or_zero {ι : Type*} [Fintype ι] {f : ι → ℂ}
    (hf : ∀ i, f i = 1 ∨ f i = -1 ∨ f i = 0) :
    ∏ i : ι, f i = 1 ∨ ∏ i : ι, f i = -1 ∨ ∏ i : ι, f i = 0 := by
  classical
  by_cases hz : ∃ i, f i = 0
  · exact Or.inr (Or.inr (Finset.prod_eq_zero (Finset.mem_univ hz.choose) hz.choose_spec))
  · push Not at hz
    rcases prod_pm_one fun i ↦ (hf i).elim Or.inl fun h' ↦ Or.inr (h'.resolve_right (hz i)) with
      h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- Off-diagonal entries of diagonal Pauli strings vanish. -/
lemma pauliString_offDiag_zero {n : ℕ} {α : PauliLabel n}
    (hα : ∀ i, α i = 0 ∨ α i = 3) {a b : QubitIdx n} (hab : a ≠ b) :
    pauliString α a b = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by by_contra! hall; exact hab (funext hall)
  rw [pauliString_apply]; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases hα i with ha | ha <;> rw [ha]
  · simp [hi]
  · rcases fin2_cases (a i) with ha' | ha' <;> rcases fin2_cases (b i) with hb' | hb' <;>
      simp_all

/-- Diagonal support of a stabilizer state on its Z-subgroup. -/
lemma stabilizerState_diag_subgroup {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : ρ ∈ stabilizerStates n) :
    ∃ (H₀ : Finset (PauliLabel n)) (s : PauliLabel n → ℂ),
      (∀ α ∈ H₀, (∀ i, α i = 0 ∨ α i = 3) ∧ (s α = 1 ∨ s α = -1)) ∧
      (0 : PauliLabel n) ∈ H₀ ∧ s 0 = 1 ∧
      (∀ y : QubitIdx n, ρ y y =
        if (∀ α ∈ H₀, s α * pauliString α y y = 1) then
          ((2 : ℂ) ^ n)⁻¹ * (H₀.card : ℂ) else 0) := by
  classical
  have hp := isPureStateMatrix_of_mem_stabilizerStates hρ
  obtain ⟨H, s, hcard, hs, hcomm, heig⟩ := (stabilizerStates_iff_exists_stabilizerSubgroup hp).mp hρ
  have h0H : (0 : PauliLabel n) ∈ H := by
    rcases Finset.card_pos.mp (by rw [hcard]; positivity) with ⟨α₀, hα₀⟩
    simpa using (hcomm α₀ hα₀ α₀ hα₀).2
  have hs0 : s 0 = 1 := by
    simpa [Matrix.smul_mul, Matrix.trace_smul, hp.2.2] using congrArg Matrix.trace (heig 0 h0H)
  let H₀ : Finset (PauliLabel n) := H.filter fun α ↦ ∀ i, α i = 0 ∨ α i = 3
  refine ⟨H₀, s, fun α hα ↦ ⟨(Finset.mem_filter.mp hα).2, hs α (Finset.mem_filter.mp hα).1⟩,
    Finset.mem_filter.mpr ⟨h0H, fun _ ↦ Or.inl rfl⟩, hs0, fun y ↦ ?_⟩
  by_cases hall : ∀ α ∈ H₀, s α * pauliString α y y = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    conv_lhs => rw [stabilizerState_eq_inv_two_pow_smul_sum hp hcard hs heig]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hzero : ∑ α ∈ H.filter (· ∉ H₀), s α * pauliString α y y = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by
        obtain ⟨hαH, hαn⟩ := Finset.mem_filter.mp hα
        obtain ⟨i, hi0, hi3⟩ : ∃ i, α i ≠ 0 ∧ α i ≠ 3 := by
          by_contra! hall'
          exact hαn (Finset.mem_filter.mpr ⟨hαH, fun i ↦ or_iff_not_imp_left.mpr (hall' i)⟩)
        rw [pauliString_apply, Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [singlePauli_diag_eq]; simp [hi0, hi3]), mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not H (· ∈ H₀) (fun α ↦ s α * pauliString α y y),
      show H.filter (· ∈ H₀) = H₀ from by ext α; simp [H₀], hzero, add_zero,
      Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
    push Not at hall; rcases hall with ⟨α₀, hα₀, _⟩
    obtain ⟨hα₀H, hα₀d⟩ := Finset.mem_filter.mp hα₀
    have hneg1 : s α₀ * pauliString α₀ y y = -1 := by
      have hpd := prod_pm_one fun i ↦ singlePauli_diag_pm_one (hα₀d i) (y i)
      rcases hs α₀ hα₀H with h1 | h1 <;> rcases hpd with h2 | h2 <;> simp_all
    have hmul_yy : ((s α₀ • pauliString α₀) * ρ) y y = -ρ y y := by
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Finset.sum_eq_single y (fun k _ hky ↦ by
          rw [pauliString_offDiag_zero hα₀d hky.symm, zero_mul]) (by simp),
        ← mul_assoc, hneg1, neg_one_mul]
    have h2ρ : (2 : ℂ) * ρ y y = 0 := by
      have he := congrFun (congrFun (heig α₀ hα₀H) y) y
      rw [hmul_yy] at he; rw [two_mul]; exact add_eq_zero_iff_neg_eq.mpr he
    exact (mul_eq_zero.mp h2ρ).resolve_left (by norm_num)

/-- The set of $n$-qubit pure stabilizer states $\mathrm{STAB}$ is nonempty. -/
theorem nonempty_stabilizerStates (n : ℕ) : (stabilizerStates n).Nonempty :=
  ⟨compBasisState 0, compBasisState_mem_stabilizerStates 0⟩

/-- The set of $n$-qubit pure stabilizer states $\mathrm{STAB}$ is finite. -/
theorem finite_stabilizerStates (n : ℕ) : (stabilizerStates n).Finite := by
  let S₃ : Finset ℝ := {-1, 0, 1}
  have hmem (ρ : stabilizerStates n) (α : PauliLabel n) : (pauliString α * ρ.1).trace.re ∈ S₃ := by
    rcases ρ.2 with ⟨C, hC, x, hEq⟩
    obtain ⟨s, β, hs, hconj⟩ :=
      cliffordGroup_conj_pauliString_real_sign ((cliffordGroup n).inv_mem hC) α
    have htr : (pauliString α * ρ.1).trace = s * pauliString β x x := by
      calc (pauliString α * ρ.1).trace
          = (C.1ᴴ * pauliString α * C.1 * compBasisState x).trace := by
              rw [hEq, ← mul_assoc (pauliString α), Matrix.trace_mul_cycle]; simp [mul_assoc]
        _ = ((s • pauliString β) * compBasisState x).trace := by
              simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using
                congrArg (fun M ↦ (M * compBasisState x).trace) hconj
        _ = s * pauliString β x x := by
              rw [Matrix.smul_mul, Matrix.trace_smul, trace_mul_compBasisState, smul_eq_mul]
    have hP : pauliString β x x = 1 ∨ pauliString β x x = -1 ∨ pauliString β x x = 0 := by
      rw [pauliString_apply]; refine prod_pm_one_or_zero fun i ↦ ?_; rw [singlePauli_diag_eq]
      by_cases h0 : β i = 0
      · simp [h0]
      · by_cases h3 : β i = 3
        · rcases fin2_cases (x i) with hx | hx <;> simp [h3, hx]
        · simp [h0, h3]
    rw [htr]; simp only [S₃, Finset.mem_insert, Finset.mem_singleton]
    rcases hs with h1 | h1 <;> rcases hP with h2 | h2 | h2 <;> rw [h1, h2] <;> norm_num
  let f : stabilizerStates n → PauliLabel n → S₃ :=
    fun ρ α ↦ ⟨(pauliString α * ρ.1).trace.re, hmem ρ α⟩
  have hinj : Function.Injective f := fun ρ₁ ρ₂ heq ↦ Subtype.ext <|
    trace_pauliString_mul_injective_of_isHermitian
      (isPureStateMatrix_of_mem_stabilizerStates ρ₁.2).1
      (isPureStateMatrix_of_mem_stabilizerStates ρ₂.2).1
      (fun α ↦ congrArg Subtype.val (congrFun heq α))
  have : Finite (stabilizerStates n) := Finite.of_injective f hinj
  exact Set.toFinite _

end Papers.arxiv_2501_19261
