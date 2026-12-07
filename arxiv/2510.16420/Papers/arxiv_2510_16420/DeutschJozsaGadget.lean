module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Husted Kjelstrøm, Andreas
   Pavlogiannis, Jaco van de Pol, "Exact Quantum Circuit Optimization is co-NQP-hard",
   arXiv:2510.16420v1, https://arxiv.org/abs/2510.16420. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import Papers.arxiv_2510_16420.QuantumResources
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Deutsch–Jozsa Gadget and Semantic Reduction Circuit

This module formalizes Section 3 (`sections_lower_bounds.tex:3-58`) and the semantic correctness
of the reduction circuit $C$ in Section 4 (`sections_lower_bounds.tex:60-97`,
`figures_G_gadget.tex`):

* `IsBalancedPred`: a Boolean predicate `φ : (Fin n → Bool) → Bool` is balanced iff exactly half
  of the `2^n` inputs satisfy `φ`.
* `djAmp`: the Deutsch–Jozsa transition amplitude
  `S(x, y) = 2^{-n} ∑_w (-1)^{φ(w)} (-1)^{x · w + w · y}`.
* `djBeta`: `β = S(1^n, 1^n) = 2^{-n} ∑_y (-1)^{φ(y)}`, with `djBeta φ = 0 ↔ IsBalancedPred φ`.
* `djGate`: the unitary operator `DJ_φ = H^{⊗ n} U^±_φ H^{⊗ n}` (`figures_DeutschJosza.tex`).
* `djGadgetGate`: the gadget `Q(G, φ) = (DJ_φ ⊗ I) · Λ^n G · (DJ_φ ⊗ I)`
  (`figures_DJ_gadget.tex`).
* **Lemma 1** (`lemma_DJ_gadget_eval` and `lemma_DJ_gadget_balanced`): the exact action of
  `Q(G, φ)` on `|1^n⟩|x⟩` as `|ψ⟩|x⟩ + β |ψ'⟩(G|x⟩)`, and `Q(G, φ) = I` whenever `φ` is balanced.
* `semanticReductionCircuit`: the `(2n + 5)`-qubit circuit `C` of `figures_G_gadget.tex`,
  proving `IsBalancedPred φ → IsIdentityCircuit (semanticReductionCircuit φ)` and
  `¬ IsBalancedPred φ → CircuitGeneratesSuperposition ∧ CircuitGeneratesNonAffineCorrelation`.
-/

public section

namespace Papers.arxiv_2510_16420

open Cslib.Quantum Cslib.BitString Finset Matrix
open scoped BigOperators

variable {n m : ℕ}

/-! ### Balanced Boolean predicates and Deutsch–Jozsa amplitudes -/

/-- A Boolean predicate `φ : (Fin n → Bool) → Bool` is **balanced** if it takes the value `true`
on exactly half of its `2^n` inputs (`sections_definitions.tex:81`). -/
@[expose] def IsBalancedPred (φ : (Fin n → Bool) → Bool) : Prop :=
  2 * (Finset.univ.filter fun x : Fin n → Bool => φ x = true).card = 2 ^ n

theorem isBalancedPred_iff (φ : (Fin n → Bool) → Bool) :
    IsBalancedPred φ ↔
      2 * (Finset.univ.filter fun x : Fin n → Bool => φ x = true).card = 2 ^ n :=
  Iff.rfl

theorem isBalancedPred_iff_counts {φ : (Fin n → Bool) → Bool} (hn : 0 < n) :
    IsBalancedPred φ ↔
      (Finset.univ.filter fun x : Fin n → Bool => φ x = true).card = 2 ^ (n - 1) ∧
      (Finset.univ.filter fun x : Fin n → Bool => φ x = false).card = 2 ^ (n - 1) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool))) (fun x => φ x = true)
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  have hfilt : (Finset.univ.filter fun x : Fin n → Bool => ¬ φ x = true) =
      (Finset.univ.filter fun x : Fin n → Bool => φ x = false) := by
    ext x; simp
  rw [hfilt, hcard] at hsplit
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  rw [IsBalancedPred, hpow]
  omega

/-- The Deutsch–Jozsa transition amplitude
`S(x, y) = 2^{-n} ∑_w (-1)^{φ(w)} (-1)^{x·w + w·y}` (`sections_lower_bounds.tex:15`). -/
@[expose] noncomputable def djAmp (φ : (Fin n → Bool) → Bool) (x y : Fin n → Bool) : ℂ :=
  ((2 ^ n : ℂ)⁻¹) * ∑ w : Fin n → Bool,
    ((signVal (φ w) : ℝ) : ℂ) * ((signVal (x ⬝ᵥ w) : ℝ) : ℂ) * ((signVal (w ⬝ᵥ y) : ℝ) : ℂ)

/-- The all-ones bit string `1^n`. -/
@[expose] def allOnes (n : ℕ) : Fin n → Bool := Function.const (Fin n) true

/-- `β := S(1^n, 1^n)` (`sections_lower_bounds.tex:36`). -/
@[expose] noncomputable def djBeta (φ : (Fin n → Bool) → Bool) : ℂ :=
  djAmp φ (allOnes n) (allOnes n)

theorem dotProduct_comm_bool (x y : Fin n → Bool) : x ⬝ᵥ y = y ⬝ᵥ x := by
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> rfl

theorem djBeta_eq_sum (φ : (Fin n → Bool) → Bool) :
    djBeta φ = ((2 ^ n : ℂ)⁻¹) * ∑ y : Fin n → Bool, ((signVal (φ y) : ℝ) : ℂ) := by
  rw [djBeta, djAmp]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [dotProduct_comm_bool (allOnes n) w, mul_assoc, ← Complex.ofReal_mul, signVal_mul_self,
    Complex.ofReal_one, mul_one]

theorem djBeta_eq_zero_iff (φ : (Fin n → Bool) → Bool) :
    djBeta φ = 0 ↔ IsBalancedPred φ := by
  rw [djBeta_eq_sum, mul_eq_zero]
  have h2 : ((2 ^ n : ℂ)⁻¹) ≠ 0 := inv_ne_zero (pow_ne_zero n two_ne_zero)
  rw [or_iff_right h2]
  have hsum : (∑ y : Fin n → Bool, ((signVal (φ y) : ℝ) : ℂ)) =
      (((Finset.univ.filter fun y => φ y = false).card : ℤ) -
        ((Finset.univ.filter fun y => φ y = true).card : ℤ) : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin n → Bool => φ y = true)]
    have hT : (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => φ y = true),
        ((signVal (φ y) : ℝ) : ℂ)) =
        -((Finset.univ.filter fun y : Fin n → Bool => φ y = true).card : ℂ) := by
      calc _ = ∑ _y ∈ Finset.univ.filter (fun y : Fin n → Bool => φ y = true), (-1 : ℂ) :=
            Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_filter.mp hy).2]
        _ = _ := by simp
    have hF : (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => ¬ φ y = true),
        ((signVal (φ y) : ℝ) : ℂ)) =
        ((Finset.univ.filter fun y : Fin n → Bool => φ y = false).card : ℂ) := by
      have hfilt : (Finset.univ.filter fun y : Fin n → Bool => ¬ φ y = true) =
          Finset.univ.filter fun y : Fin n → Bool => φ y = false := by
        ext y; simp
      rw [hfilt]
      calc _ = ∑ _y ∈ Finset.univ.filter (fun y : Fin n → Bool => φ y = false), (1 : ℂ) :=
            Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_filter.mp hy).2]
        _ = _ := by simp
    rw [hT, hF]
    push_cast
    ring
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool))) (fun y => φ y = true)
  have hfilt : (Finset.univ.filter fun y : Fin n → Bool => ¬ φ y = true) =
      Finset.univ.filter fun y : Fin n → Bool => φ y = false := by
    ext y; simp
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  rw [hfilt, hcard] at hsplit
  rw [hsum, sub_eq_zero]
  norm_cast
  rw [IsBalancedPred]
  omega

/-! ### The `n`-qubit Hadamard, phase oracle `U^±_φ`, and Deutsch–Jozsa unitary `DJ_φ` -/

/-- The `n`-qubit Hadamard gate `H^{⊗ n}` as a unitary matrix. -/
noncomputable def hadamardNGate (n : ℕ) : Gate n :=
  ⟨Matrix.of fun y x =>
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ((signVal (y ⬝ᵥ x) : ℝ) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) × Unit := (Equiv.prodPUnit _).symm
    have hiso := (hadamardTransform e).toLinearMap
    -- Prove orthogonality directly via `hadamardTransform`!
    have hentry (y x : Fin n → Bool) :
        (hadamardTransform e (ket x)).ofLp y =
          (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ((signVal (y ⬝ᵥ x) : ℝ) : ℂ) := by
      rw [hadamardTransform_ket]
      simp [e, dotProduct_comm_bool]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hinner := (hadamardTransform e).inner_map_map (ket x) (ket y)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [dotProduct, Pi.star_apply, hentry, ket_apply] at hinner
    have hket_inner : (∑ z : Fin n → Bool,
        (if z = y then (1 : ℂ) else 0) * star (if z = x then (1 : ℂ) else 0)) =
        if y = x then 1 else 0 := by
      rw [Finset.sum_eq_single y (fun z _ hz => by simp [hz]) (by simp)]
      by_cases h : y = x <;> simp [h]
    rw [hket_inner] at hinner
    rw [← hinner]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hzy : y ⬝ᵥ z = ∑ i, z i * y i := by rw [dotProduct_comm_bool]; rfl
    have hzx : x ⬝ᵥ z = ∑ i, z i * x i := by rw [dotProduct_comm_bool]; rfl
    rw [hzy, hzx]⟩

@[simp] theorem hadamardNGate_apply (n : ℕ) (y x : Fin n → Bool) :
    (hadamardNGate n : Matrix _ _ ℂ) y x =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ((signVal (y ⬝ᵥ x) : ℝ) : ℂ) := by
  simp [hadamardNGate]

theorem hadamardNGate_mul_self (n : ℕ) : hadamardNGate n * hadamardNGate n = 1 := by
  have hstar : star (hadamardNGate n).1 = (hadamardNGate n).1 := by
    ext y x
    simp [Matrix.star_apply, dotProduct_comm_bool]
  apply Subtype.ext
  have h := Matrix.mem_unitaryGroup_iff.mp (hadamardNGate n).2
  simpa [hstar] using h

/-- The phase oracle `U^±_φ : |x⟩ ↦ (-1)^{φ(x)} |x⟩` (`sections_lower_bounds.tex:12`). -/
noncomputable def phaseOracleGate (φ : (Fin n → Bool) → Bool) : Gate n :=
  ⟨Matrix.diagonal fun x => ((signVal (φ x) : ℝ) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
    by_cases h : y = x
    · subst h; simp [← Complex.ofReal_mul, signVal_mul_self]
    · simp [h, Ne.symm h]⟩

@[simp] theorem phaseOracleGate_apply (φ : (Fin n → Bool) → Bool) (y x : Fin n → Bool) :
    (phaseOracleGate φ : Matrix _ _ ℂ) y x =
      if y = x then ((signVal (φ x) : ℝ) : ℂ) else 0 := by
  by_cases h : y = x <;> simp [phaseOracleGate, h]

theorem phaseOracleGate_mul_self (φ : (Fin n → Bool) → Bool) :
    phaseOracleGate φ * phaseOracleGate φ = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, phaseOracleGate_apply, OneMemClass.coe_one,
    Matrix.one_apply]
  rw [Finset.sum_eq_single y (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  by_cases h : y = x
  · subst h; simp [← Complex.ofReal_mul, signVal_mul_self]
  · simp [h]

/-- The Deutsch–Jozsa unitary `DJ_φ = H^{⊗ n} · U^±_φ · H^{⊗ n}`
(`figures_DeutschJosza.tex`). -/
noncomputable def djGate (φ : (Fin n → Bool) → Bool) : Gate n :=
  hadamardNGate n * phaseOracleGate φ * hadamardNGate n

/-- Explicit matrix entries of `DJ_φ`: `⟨z | DJ_φ | x⟩ = S(x, z)`
(`sections_lower_bounds.tex:19-25`). -/
theorem djGate_apply (φ : (Fin n → Bool) → Bool) (z x : Fin n → Bool) :
    (djGate φ : Matrix _ _ ℂ) z x = djAmp φ x z := by
  simp only [djGate, Submonoid.coe_mul, Matrix.mul_apply, hadamardNGate_apply,
    phaseOracleGate_apply]
  have hsq : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      ((2 ^ n : ℂ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  rw [djAmp, ← hsq, Finset.mul_sum]
  calc ∑ w : Fin n → Bool,
        (∑ y : Fin n → Bool,
          (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ((signVal (z ⬝ᵥ y) : ℝ) : ℂ) *
            (if y = w then ((signVal (φ w) : ℝ) : ℂ) else 0)) *
        ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ((signVal (w ⬝ᵥ x) : ℝ) : ℂ))
      = ∑ w : Fin n → Bool,
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ((signVal (z ⬝ᵥ w) : ℝ) : ℂ) *
            ((signVal (φ w) : ℝ) : ℂ)) *
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ((signVal (w ⬝ᵥ x) : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_eq_single w (fun y _ hy => by simp [hy]) (by simp)]
        simp
    _ = ∑ w : Fin n → Bool,
          (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
            (((signVal (φ w) : ℝ) : ℂ) * ((signVal (x ⬝ᵥ w) : ℝ) : ℂ) *
              ((signVal (w ⬝ᵥ z) : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [dotProduct_comm_bool z w, dotProduct_comm_bool w x]
        ring

/-- `DJ_φ` is an involution: `DJ_φ · DJ_φ = I`. -/
theorem djGate_mul_self (φ : (Fin n → Bool) → Bool) : djGate φ * djGate φ = 1 := by
  calc djGate φ * djGate φ
      = hadamardNGate n * phaseOracleGate φ * (hadamardNGate n * hadamardNGate n) *
          phaseOracleGate φ * hadamardNGate n := by simp [djGate, mul_assoc]
    _ = hadamardNGate n * (phaseOracleGate φ * phaseOracleGate φ) * hadamardNGate n := by
        rw [hadamardNGate_mul_self, mul_one]; simp [mul_assoc]
    _ = hadamardNGate n * hadamardNGate n := by rw [phaseOracleGate_mul_self, mul_one]
    _ = 1 := hadamardNGate_mul_self n

/-! ### The Deutsch–Jozsa gadget `Q(G, φ)` and Lemma 1 -/

/-- Embedding of the `n` ancilla qubits into `Fin (n + m)`. -/
@[expose] def leftEmb (n m : ℕ) : Fin n ↪ Fin (n + m) :=
  ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩

theorem leftEmb_apply (n m : ℕ) (i : Fin n) : leftEmb n m i = Fin.castAdd m i := rfl

/-- The gadget `Q(G, φ) = (DJ_φ ⊗ I) · Λ^n G · (DJ_φ ⊗ I)` (`figures_DJ_gadget.tex`). -/
noncomputable def djGadgetGate (φ : (Fin n → Bool) → Bool) (G : Gate m) : Gate (n + m) :=
  place (leftEmb n m) (djGate φ) * multiControlled n G * place (leftEmb n m) (djGate φ)

/-- The vector `|ψ'⟩ := DJ_φ |1^n⟩ = ∑_w S(1^n, w) |w⟩` (`sections_lower_bounds.tex:48`). -/
noncomputable def djPsiPrime (φ : (Fin n → Bool) → Bool) : Qubits n :=
  unitaryEquiv (djGate φ) (ket (allOnes n))

/-- The vector `|ψ⟩ := ∑_{z ≠ 1^n} S(1^n, z) DJ_φ |z⟩` (`sections_lower_bounds.tex:48`). -/
noncomputable def djPsi (φ : (Fin n → Bool) → Bool) : Qubits n :=
  ket (allOnes n) - djBeta φ • djPsiPrime φ

theorem djPsiPrime_apply (φ : (Fin n → Bool) → Bool) (w : Fin n → Bool) :
    (djPsiPrime φ).ofLp w = djAmp φ (allOnes n) w := by
  simp [djPsiPrime, unitaryEquiv_apply, mulVec, dotProduct, djGate_apply]

theorem djPsiPrime_allOnes (φ : (Fin n → Bool) → Bool) :
    (djPsiPrime φ).ofLp (allOnes n) = djBeta φ :=
  djPsiPrime_apply φ (allOnes n)

theorem norm_djPsiPrime (φ : (Fin n → Bool) → Bool) : ‖djPsiPrime φ‖ = 1 := by
  simp [djPsiPrime]

theorem djPsi_add_beta_djPsiPrime (φ : (Fin n → Bool) → Bool) :
    djPsi φ + djBeta φ • djPsiPrime φ = ket (allOnes n) := by
  simp [djPsi]

/-- Action of `place (leftEmb n m) U` on a basis state `Fin.append a x`. -/
private theorem place_leftEmb_apply (U : Gate n) (y x : Fin (n + m) → Bool) :
    (place (leftEmb n m) U : Matrix _ _ ℂ) y x =
      if (fun j : Fin m => y (Fin.natAdd n j)) = (fun j : Fin m => x (Fin.natAdd n j)) then
        (U : Matrix _ _ ℂ) (fun i => y (Fin.castAdd m i)) (fun i => x (Fin.castAdd m i))
      else 0 := by
  rw [place_apply]
  have hiff : (∀ j : Fin (n + m), (¬∃ i : Fin n, leftEmb n m i = j) → y j = x j) ↔
      (fun j : Fin m => y (Fin.natAdd n j)) = (fun j : Fin m => x (Fin.natAdd n j)) := by
    constructor
    · intro h
      funext j
      exact h (Fin.natAdd n j) fun ⟨i, hi⟩ => by
        have := congrArg Fin.val hi
        simp [leftEmb] at this
        omega
    · intro h j hj
      revert hj
      refine Fin.addCases (fun a hj => absurd ⟨a, rfl⟩ hj) (fun b _ => congrFun h b) j
  exact if_congr hiff rfl rfl

/-- Explicit matrix entries of `Q(G, φ)` on arbitrary inputs `|a⟩|x⟩`:
`⟨w, y | Q(G, φ) | a, x⟩ = [w = a ∧ y = x] + S(a, 1^n) S(1^n, w) (⟨y | G | x⟩ - [y = x])`. -/
theorem djGadgetGate_apply (φ : (Fin n → Bool) → Bool) (G : Gate m)
    (w a : Fin n → Bool) (y x : Fin m → Bool) :
    (djGadgetGate φ G : Matrix _ _ ℂ) (Fin.append w y) (Fin.append a x) =
      (if w = a ∧ y = x then 1 else 0) +
        djAmp φ a (allOnes n) * djAmp φ (allOnes n) w *
          ((G : Matrix _ _ ℂ) y x - if y = x then 1 else 0) := by
  simp only [djGadgetGate, Submonoid.coe_mul, Matrix.mul_apply]
  let e := ctrlSplitEquiv n m
  have hre (u : Fin (n + m) → Bool) :
      Fin.append (fun i => u (Fin.castAdd m i)) (fun j => u (Fin.natAdd n j)) = u :=
    funext fun i => Fin.addCases (fun _ => by simp) (fun _ => by simp) i
  -- Reindex both sums over `(Fin n → Bool) × (Fin m → Bool)`.
  have hinner (z : Fin (n + m) → Bool) :
      (∑ u : Fin (n + m) → Bool,
          (place (leftEmb n m) (djGate φ) : Matrix _ _ ℂ) (Fin.append w y) u *
            (multiControlled n G : Matrix _ _ ℂ) u z) =
        if (fun i : Fin n => z (Fin.castAdd m i)) = allOnes n then
          djAmp φ (allOnes n) w * (G : Matrix _ _ ℂ) y (fun j => z (Fin.natAdd n j))
        else
          if y = (fun j => z (Fin.natAdd n j)) then
            djAmp φ (fun i => z (Fin.castAdd m i)) w
          else 0 := by
    rw [Fintype.sum_equiv e _
      (fun p => (place (leftEmb n m) (djGate φ) : Matrix _ _ ℂ) (Fin.append w y)
          (Fin.append p.1 p.2) *
        (multiControlled n G : Matrix _ _ ℂ) (Fin.append p.1 p.2) z)
      (fun u => by simp only [e, ctrlSplitEquiv_apply, hre])]
    rw [Fintype.sum_prod_type]
    have hmc (c : Fin n → Bool) (t : Fin m → Bool) :
        (multiControlled n G : Matrix _ _ ℂ) (Fin.append c t) z =
          if c = (fun i : Fin n => z (Fin.castAdd m i)) then
            if (fun i : Fin n => z (Fin.castAdd m i)) = allOnes n then
              (G : Matrix _ _ ℂ) t (fun j => z (Fin.natAdd n j))
            else if t = (fun j => z (Fin.natAdd n j)) then 1 else 0
          else 0 := by
      simp only [multiControlled_apply, Fin.append_left, Fin.append_right]
      have hall : (∀ i : Fin n, z (Fin.castAdd m i) = true) ↔
          (fun i : Fin n => z (Fin.castAdd m i)) = allOnes n :=
        ⟨fun h => funext h, fun h i => congrFun h i⟩
      simp only [hall]
    have hpl (c : Fin n → Bool) (t : Fin m → Bool) :
        (place (leftEmb n m) (djGate φ) : Matrix _ _ ℂ) (Fin.append w y) (Fin.append c t) =
          if y = t then djAmp φ c w else 0 := by
      simp [place_leftEmb_apply, djGate_apply]
    simp_rw [hmc, hpl]
    rw [Finset.sum_eq_single (fun i : Fin n => z (Fin.castAdd m i))
      (fun c _ hc => Finset.sum_eq_zero fun t _ => by simp [hc]) (by simp)]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single y (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp only [↓reduceIte]
    by_cases h1 : (fun i : Fin n => z (Fin.castAdd m i)) = allOnes n
    · rw [h1]; simp
    · by_cases h2 : y = (fun j => z (Fin.natAdd n j)) <;> simp [h1, h2]
  simp_rw [hinner]
  rw [Fintype.sum_equiv e _
    (fun p =>
      (if p.1 = allOnes n then
        djAmp φ (allOnes n) w * (G : Matrix _ _ ℂ) y p.2
      else if y = p.2 then djAmp φ p.1 w else 0) *
      (place (leftEmb n m) (djGate φ) : Matrix _ _ ℂ) (Fin.append p.1 p.2) (Fin.append a x))
    (fun z => by simp only [e, ctrlSplitEquiv_apply, hre]; rfl)]
  rw [Fintype.sum_prod_type]
  have hpl2 (c : Fin n → Bool) (t : Fin m → Bool) :
      (place (leftEmb n m) (djGate φ) : Matrix _ _ ℂ) (Fin.append c t) (Fin.append a x) =
        if t = x then djAmp φ a c else 0 := by
    simp [place_leftEmb_apply, djGate_apply]
  simp_rw [hpl2]
  have hsum_t (c : Fin n → Bool) :
      (∑ t : Fin m → Bool,
        (if c = allOnes n then djAmp φ (allOnes n) w * (G : Matrix _ _ ℂ) y t
         else if y = t then djAmp φ c w else 0) * (if t = x then djAmp φ a c else 0)) =
      (if c = allOnes n then djAmp φ (allOnes n) w * (G : Matrix _ _ ℂ) y x
       else if y = x then djAmp φ c w else 0) * djAmp φ a c := by
    rw [Finset.sum_eq_single x (fun t _ ht => by simp [ht]) (by simp)]
    simp
  simp_rw [hsum_t]
  -- Split off the `c = allOnes n` term from the `DJ_φ * DJ_φ = 1` sum!
  have hdjsq : (∑ c : Fin n → Bool, djAmp φ c w * djAmp φ a c) = if w = a then 1 else 0 := by
    have h := congrFun (congrFun (congrArg Subtype.val (djGate_mul_self φ)) w) a
    simpa [Matrix.mul_apply, Matrix.one_apply, djGate_apply] using h
  have hrewrite (c : Fin n → Bool) :
      (if c = allOnes n then djAmp φ (allOnes n) w * (G : Matrix _ _ ℂ) y x
       else if y = x then djAmp φ c w else 0) * djAmp φ a c =
      (if y = x then djAmp φ c w * djAmp φ a c else 0) +
        if c = allOnes n then
          djAmp φ a (allOnes n) * djAmp φ (allOnes n) w *
            ((G : Matrix _ _ ℂ) y x - if y = x then 1 else 0)
        else 0 := by
    by_cases hc : c = allOnes n
    · subst hc; by_cases hyx : y = x <;> simp [hyx] <;> ring
    · by_cases hyx : y = x <;> simp [hc, hyx]
  simp only [hrewrite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  by_cases hyx : y = x
  · simp [hyx, hdjsq]
  · simp [hyx]

/-- **Lemma 1 (Part 1)** (`lemma:DJ_gadget`, `sections_lower_bounds.tex:52-56`):
`Q(G, φ) |1^n⟩|x⟩ = |ψ⟩|x⟩ + β |ψ'⟩(G|x⟩)`. -/
theorem lemma_DJ_gadget_eval (φ : (Fin n → Bool) → Bool) (G : Gate m)
    (x : Fin m → Bool) (w : Fin n → Bool) (y : Fin m → Bool) :
    (unitaryEquiv (djGadgetGate φ G) (ket (Fin.append (allOnes n) x))).ofLp (Fin.append w y) =
      (djPsi φ).ofLp w * (ket x).ofLp y +
        djBeta φ * ((djPsiPrime φ).ofLp w * (unitaryEquiv G (ket x)).ofLp y) := by
  have hlhs : (unitaryEquiv (djGadgetGate φ G) (ket (Fin.append (allOnes n) x))).ofLp
      (Fin.append w y) = (djGadgetGate φ G : Matrix _ _ ℂ) (Fin.append w y)
        (Fin.append (allOnes n) x) := by
    simp [unitaryEquiv_apply, mulVec, dotProduct]
  rw [hlhs, djGadgetGate_apply]
  have hGx : (unitaryEquiv G (ket x)).ofLp y = (G : Matrix _ _ ℂ) y x := by
    simp [unitaryEquiv_apply, mulVec, dotProduct]
  rw [hGx]
  simp only [djPsi, djPsiPrime_apply, djBeta, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hw : w = allOnes n <;> by_cases hyx : y = x <;> simp [hw, hyx] <;> ring

/-- **Lemma 1 (Part 2, restricted to the `|1^n⟩` ancilla state)** (`lemma:DJ_gadget`,
`sections_lower_bounds.tex:57`): when `φ` is balanced, `Q(G, φ)` fixes every input state of the
form `|1^n⟩|x⟩`. -/
theorem lemma_DJ_gadget_balanced_on_allOnes (φ : (Fin n → Bool) → Bool) (G : Gate m)
    (hbal : IsBalancedPred φ) (x : Fin m → Bool) :
    unitaryEquiv (djGadgetGate φ G) (ket (Fin.append (allOnes n) x)) =
      ket (Fin.append (allOnes n) x) := by
  have hβ : djBeta φ = 0 := (djBeta_eq_zero_iff φ).mpr hbal
  ext z
  let w : Fin n → Bool := fun i => z (Fin.castAdd m i)
  let y : Fin m → Bool := fun j => z (Fin.natAdd n j)
  have hz : z = Fin.append w y := by
    funext i
    exact Fin.addCases (fun a => by simp [w]) (fun b => by simp [y]) i
  rw [hz, lemma_DJ_gadget_eval, hβ, zero_mul, add_zero]
  simp only [djPsi, hβ, zero_smul, sub_zero, ket_apply]
  have hiff : Fin.append w y = Fin.append (allOnes n) x ↔ w = allOnes n ∧ y = x := by
    rw [← (ctrlSplitEquiv n m).injective.eq_iff, Prod.ext_iff]
    simp [ctrlSplitEquiv_apply]
  rw [if_congr hiff rfl rfl]
  by_cases hw : w = allOnes n <;> by_cases hy : y = x <;> simp [hw, hy]

/-- **Counterexample to Lemma 1's literal all-inputs claim** (`lemma:DJ_gadget`,
`sections_lower_bounds.tex:57` vs `sections_definitions.tex:29`): because
`Q(G, φ) = (DJ_φ ⊗ I) · Λ^n G · (DJ_φ ⊗ I)` is unitarily conjugate to `Λ^n G`, whenever `n ≥ 1`
and `G ≠ 1`, `Q(G, φ)` is *never* equivalent to the identity up to global phase on all inputs,
even when `φ` is balanced. -/
theorem djGadgetGate_not_isIdentityGate (hn : 0 < n) (φ : (Fin n → Bool) → Bool)
    {G : Gate m} (hG : G ≠ 1) : ¬ IsIdentityGate (djGadgetGate φ G) := by
  rintro ⟨θ, hθ⟩
  have hU_sq : place (leftEmb n m) (djGate φ) * place (leftEmb n m) (djGate φ) = 1 := by
    rw [← map_mul, djGate_mul_self, map_one]
  have hmc_eq : (multiControlled n G).1 =
      Complex.exp (Complex.I * θ) • (1 : Matrix _ _ ℂ) := by
    have hconj : multiControlled n G =
        place (leftEmb n m) (djGate φ) * djGadgetGate φ G * place (leftEmb n m) (djGate φ) := by
      rw [djGadgetGate, ← mul_assoc, ← mul_assoc, hU_sq, one_mul, mul_assoc, hU_sq, mul_one]
    have hmat := congrArg Subtype.val hconj
    simp only [Submonoid.coe_mul, hθ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hmat
    rw [← Submonoid.coe_mul, hU_sq, OneMemClass.coe_one] at hmat
    exact hmat
  -- Evaluating on `|0^n⟩|0^m⟩` forces `e^{i θ} = 1`.
  let z0 : Fin (n + m) → Bool := Fin.append (fun _ => false) (fun _ => false)
  have h00 := congrFun (congrFun hmc_eq z0) z0
  have hnotall : ¬ ∀ i : Fin n, (fun _ : Fin n => false) i = true :=
    fun h => Bool.false_ne_true (h ⟨0, hn⟩)
  simp only [z0, multiControlled_apply, Fin.append_left, Fin.append_right, hnotall, ↓reduceIte,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  rw [← h00, one_smul] at hmc_eq
  -- Evaluating on `|1^n⟩|y⟩, |1^n⟩|x⟩` forces `G = 1`, contradicting `hG`.
  apply hG
  apply Subtype.ext
  ext y x
  have h1 := congrFun (congrFun hmc_eq (Fin.append (allOnes n) y)) (Fin.append (allOnes n) x)
  have hiff : Fin.append (allOnes n) y = Fin.append (allOnes n) x ↔ y = x := by
    rw [← (ctrlSplitEquiv n m).injective.eq_iff, Prod.ext_iff]
    simp [ctrlSplitEquiv_apply]
  simp only [Matrix.one_apply, hiff] at h1
  simpa [multiControlled_apply, allOnes, Matrix.one_apply] using h1

/-- Concrete compiling witness refuting the literal all-inputs reading of Lemma 1: for `n = 1`,
`φ(x) = x 0` is balanced, yet `Q(CX, φ)` is not equivalent to the identity up to global phase. -/
theorem lemma_DJ_gadget_balanced_counterexample :
    IsBalancedPred (fun x : Fin 1 → Bool => x 0) ∧
      ¬ IsIdentityGate (djGadgetGate (fun x : Fin 1 → Bool => x 0) Gate.cnot) := by
  refine ⟨?_, djGadgetGate_not_isIdentityGate (by omega) _ ?_⟩
  · rw [IsBalancedPred, show (Finset.univ.filter fun x : Fin 1 → Bool => x 0 = true) = {![true]} by
      ext x; simp [funext_iff, Fin.forall_fin_one]]
    norm_num
  · intro h1
    have h := congrFun (congrFun (congrArg Subtype.val h1) ![true, true]) ![true, false]
    simp only [Gate.cnot, Gate.ofInvolutive, Gate.ofPerm_apply, OneMemClass.coe_one,
      Matrix.one_apply] at h
    have hEq : (![true, true] : Fin 2 → Bool) =
        (Function.Involutive.toPerm (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0))
          (fun z => by funext i; fin_cases i <;> simp)) ![true, false] := by
      funext i; fin_cases i <;> rfl
    have hNe : (![true, true] : Fin 2 → Bool) ≠ ![true, false] := fun h0 =>
      Bool.false_ne_true (congrFun h0 1).symm
    simp only [hEq] at h
    exact hNe (hEq.trans (by simpa using h))

/-! ### Repaired Commutator Gadget `R(G, K, φ) = Q(G, φ) · Λ^n K · Q(G, φ) · Λ^n K` -/

/-- The **commutator gadget** `R(G, K, φ) = Q(G, φ) · Λ^n K · Q(G, φ) · Λ^n K`.
For involutions `G² = I`, `K² = I`, this equals the exact identity `1` on ALL `2^{n+m}` basis
states whenever `φ` is balanced, while producing nontrivial interference when `φ` is unbalanced. -/
noncomputable def commutatorGadgetGate (φ : (Fin n → Bool) → Bool) (G K : Gate m) :
    Gate (n + m) :=
  djGadgetGate φ G * multiControlled n K * djGadgetGate φ G * multiControlled n K

theorem multiControlled_mul_self (k : ℕ) {G : Gate m} (hG : G * G = 1) :
    multiControlled k G * multiControlled k G = 1 := by
  apply Subtype.ext
  ext y x
  let e := ctrlSplitEquiv k m
  simp only [Submonoid.coe_mul, Matrix.mul_apply, OneMemClass.coe_one, Matrix.one_apply]
  have hyx : (y = x) ↔ (e y).1 = (e x).1 ∧ (e y).2 = (e x).2 := by
    rw [← e.injective.eq_iff, Prod.ext_iff]
  rw [if_congr hyx rfl rfl]
  rw [Fintype.sum_equiv e _
    (fun p => (multiControlled k G : Matrix _ _ ℂ) y (Fin.append p.1 p.2) *
      (multiControlled k G : Matrix _ _ ℂ) (Fin.append p.1 p.2) x)
    (fun z => by
      simp only [e, ctrlSplitEquiv_apply]
      have hre : Fin.append (fun i => z (Fin.castAdd m i)) (fun j => z (Fin.natAdd k j)) = z := by
        funext i; exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i
      rw [hre]),
    Fintype.sum_prod_type]
  have hmc1 (c : Fin k → Bool) (t : Fin m → Bool) :
      (multiControlled k G : Matrix _ _ ℂ) y (Fin.append c t) =
        if (e y).1 = c then
          if ∀ i, c i = true then (G : Matrix _ _ ℂ) (e y).2 t
          else if (e y).2 = t then 1 else 0
        else 0 := by
    simp [e, ctrlSplitEquiv_apply, multiControlled_apply]; rfl
  have hmc2 (c : Fin k → Bool) (t : Fin m → Bool) :
      (multiControlled k G : Matrix _ _ ℂ) (Fin.append c t) x =
        if c = (e x).1 then
          if ∀ i, (e x).1 i = true then (G : Matrix _ _ ℂ) t (e x).2
          else if t = (e x).2 then 1 else 0
        else 0 := by
    simp [e, ctrlSplitEquiv_apply, multiControlled_apply]; rfl
  simp_rw [hmc1, hmc2]
  rw [Finset.sum_eq_single (e y).1
    (fun c _ hc => Finset.sum_eq_zero fun t _ => by simp [Ne.symm hc]) (by simp)]
  simp only [↓reduceIte]
  by_cases hcx : (e y).1 = (e x).1
  · simp only [hcx, ↓reduceIte, true_and]
    by_cases hall : ∀ i, (e x).1 i = true
    · simp only [hall]
      have h := congrFun (congrFun (congrArg Subtype.val hG) (e y).2) (e x).2
      simpa [Submonoid.coe_mul, Matrix.mul_apply, Matrix.one_apply] using h
    · simp only [hall, ↓reduceIte]
      rw [Finset.sum_eq_single (e y).2 (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
      by_cases htx : (e y).2 = (e x).2 <;> simp [htx]
  · simp [hcx]

theorem djGadgetGate_mul_self (φ : (Fin n → Bool) → Bool) {G : Gate m} (hG : G * G = 1) :
    djGadgetGate φ G * djGadgetGate φ G = 1 := by
  have hU : place (leftEmb n m) (djGate φ) * place (leftEmb n m) (djGate φ) = 1 := by
    rw [← map_mul, djGate_mul_self, map_one]
  calc djGadgetGate φ G * djGadgetGate φ G
      = place (leftEmb n m) (djGate φ) * multiControlled n G *
          (place (leftEmb n m) (djGate φ) * place (leftEmb n m) (djGate φ)) *
          multiControlled n G * place (leftEmb n m) (djGate φ) := by simp [djGadgetGate, mul_assoc]
    _ = place (leftEmb n m) (djGate φ) * (multiControlled n G * multiControlled n G) *
          place (leftEmb n m) (djGate φ) := by rw [hU, mul_one]; simp [mul_assoc]
    _ = 1 := by rw [multiControlled_mul_self n hG, mul_one, hU]

/-- **Repaired Lemma 1 (exact all-inputs identity when balanced)**:
if `G² = 1`, `K² = 1`, and `φ` is balanced, then `R(G, K, φ) = 1` on ALL `2^{n+m}` basis states. -/
theorem commutatorGadgetGate_eq_one_of_balanced (φ : (Fin n → Bool) → Bool) {G K : Gate m}
    (hG : G * G = 1) (hK : K * K = 1) (hbal : IsBalancedPred φ) :
    commutatorGadgetGate φ G K = 1 := by
  have hβ : djAmp φ (allOnes n) (allOnes n) = 0 := (djBeta_eq_zero_iff φ).mpr hbal
  have hQ1sq : djGadgetGate φ G * djGadgetGate φ G = 1 := djGadgetGate_mul_self φ hG
  have hQ2sq : multiControlled n K * multiControlled n K = 1 := multiControlled_mul_self n hK
  -- It suffices to show `Q₁ * Q₂ = Q₂ * Q₁`!
  have hcomm : djGadgetGate φ G * multiControlled n K = multiControlled n K * djGadgetGate φ G := by
    apply Subtype.ext
    ext y x
    let w : Fin n → Bool := fun i => y (Fin.castAdd m i)
    let yt : Fin m → Bool := fun j => y (Fin.natAdd n j)
    let a : Fin n → Bool := fun i => x (Fin.castAdd m i)
    let xt : Fin m → Bool := fun j => x (Fin.natAdd n j)
    have hy : y = Fin.append w yt :=
      funext fun i => Fin.addCases (fun _ => by simp [w]) (fun _ => by simp [yt]) i
    have hx : x = Fin.append a xt :=
      funext fun i => Fin.addCases (fun _ => by simp [a]) (fun _ => by simp [xt]) i
    rw [hy, hx]
    let e := ctrlSplitEquiv n m
    have hre (z : Fin (n + m) → Bool) :
        Fin.append (fun i => z (Fin.castAdd m i)) (fun j => z (Fin.natAdd n j)) = z :=
      funext fun i => Fin.addCases (fun _ => by simp) (fun _ => by simp) i
    simp only [Submonoid.coe_mul, Matrix.mul_apply]
    rw [Fintype.sum_equiv e _
      (fun p => (djGadgetGate φ G : Matrix _ _ ℂ) (Fin.append w yt) (Fin.append p.1 p.2) *
        (multiControlled n K : Matrix _ _ ℂ) (Fin.append p.1 p.2) (Fin.append a xt))
      (fun z => by simp [e, ctrlSplitEquiv_apply, hre]), Fintype.sum_prod_type]
    rw [Fintype.sum_equiv e _
      (fun p => (multiControlled n K : Matrix _ _ ℂ) (Fin.append w yt) (Fin.append p.1 p.2) *
        (djGadgetGate φ G : Matrix _ _ ℂ) (Fin.append p.1 p.2) (Fin.append a xt))
      (fun z => by simp [e, ctrlSplitEquiv_apply, hre]), Fintype.sum_prod_type]
    have hmc (c d : Fin n → Bool) (u v : Fin m → Bool) :
        (multiControlled n K : Matrix _ _ ℂ) (Fin.append c u) (Fin.append d v) =
          if c = d then
            if d = allOnes n then (K : Matrix _ _ ℂ) u v else if u = v then 1 else 0
          else 0 := by
      simp only [multiControlled_apply, Fin.append_left, Fin.append_right]
      have hall : (∀ i : Fin n, d i = true) ↔ d = allOnes n :=
        ⟨fun h => funext h, fun h i => congrFun h i⟩
      simp only [hall]
    simp_rw [hmc, djGadgetGate_apply]
    -- Collapse the `p.1` sums cleanly on both sides!
    rw [Finset.sum_eq_single a (fun c _ hc => Finset.sum_eq_zero fun t _ => by simp [hc]) (by simp)]
    rw [Finset.sum_eq_single w (fun c _ hc => Finset.sum_eq_zero fun t _ => by simp [Ne.symm hc])
      (by simp)]
    simp only [↓reduceIte]
    by_cases ha : a = allOnes n <;> by_cases hw : w = allOnes n
    · rw [ha, hw]; simp [hβ]
    · rw [ha]; simp [hw, hβ]
    · rw [hw]; simp [ha, Ne.symm ha, hβ]
    · simp only [ha, hw, ↓reduceIte]
      rw [Finset.sum_eq_single xt (fun t _ ht => by simp [ht]) (by simp)]
      rw [Finset.sum_eq_single yt (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
      simp
  calc commutatorGadgetGate φ G K
      = (djGadgetGate φ G * multiControlled n K) * djGadgetGate φ G * multiControlled n K := rfl
    _ = (multiControlled n K * djGadgetGate φ G) * djGadgetGate φ G * multiControlled n K := by
        rw [hcomm]
    _ = multiControlled n K * (djGadgetGate φ G * djGadgetGate φ G) * multiControlled n K := by
        simp [mul_assoc]
    _ = 1 := by rw [hQ1sq, mul_one, hQ2sq]

/-- Helper: applying `Q₁ = djGadgetGate φ G` to `|1^n⟩ ⊗ v` gives at the `|1^n⟩` slice
`v + β² (G - I) v`. -/
private theorem djGadgetGate_eval_allOnes_slice (φ : (Fin n → Bool) → Bool) (G : Gate m)
    (v : Qubits m) (y : Fin m → Bool) :
    (unitaryEquiv (djGadgetGate φ G)
        (WithLp.toLp 2 fun z : Fin (n + m) → Bool =>
          if (fun i => z (Fin.castAdd m i)) = allOnes n then v.ofLp (fun j => z (Fin.natAdd n j))
          else 0)).ofLp (Fin.append (allOnes n) y) =
      v.ofLp y + djBeta φ ^ 2 * ((unitaryEquiv G v).ofLp y - v.ofLp y) := by
  let e := ctrlSplitEquiv n m
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  rw [Fintype.sum_equiv e _
    (fun p => (djGadgetGate φ G : Matrix _ _ ℂ) (Fin.append (allOnes n) y) (Fin.append p.1 p.2) *
      (if p.1 = allOnes n then v.ofLp p.2 else 0))
    (fun z => by
      simp only [e, ctrlSplitEquiv_apply]
      have hre : Fin.append (fun i => z (Fin.castAdd m i)) (fun j => z (Fin.natAdd n j)) = z :=
        funext fun i => Fin.addCases (fun _ => by simp) (fun _ => by simp) i
      rw [hre]; rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (allOnes n)
    (fun c _ hc => Finset.sum_eq_zero fun t _ => by simp [hc]) (by simp)]
  simp only [↓reduceIte, djGadgetGate_apply, true_and]
  have hGv : (unitaryEquiv G v).ofLp y = ∑ t : Fin m → Bool, (G : Matrix _ _ ℂ) y t * v.ofLp t := by
    simp [unitaryEquiv_apply, mulVec, dotProduct]
  rw [hGv]
  have hexpand : ∀ t : Fin m → Bool,
      ((if y = t then (1 : ℂ) else 0) +
          djAmp φ (allOnes n) (allOnes n) * djAmp φ (allOnes n) (allOnes n) *
            ((G : Matrix _ _ ℂ) y t - if y = t then 1 else 0)) * v.ofLp t =
        (if y = t then v.ofLp t else 0) +
          djBeta φ ^ 2 * ((G : Matrix _ _ ℂ) y t * v.ofLp t - if y = t then v.ofLp t else 0) := by
    intro t
    simp only [djBeta, sq]
    by_cases h : y = t <;> simp [h] <;> ring
  simp only [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Master closed-form formula for the commutator gadget**:
when `G² = 1` and `K` fixes `|x⟩`,
`⟨1^n, y | R(G, K, φ) | 1^n, x⟩ = [y = x] + β² ⟨y | (K - I)(G - I) | x⟩ +`
`β⁴ ⟨y | (G - I)(K - I)(G - I) | x⟩`. -/
theorem commutatorGadgetGate_allOnes_apply (φ : (Fin n → Bool) → Bool) {G K : Gate m}
    (hG : G * G = 1) {x : Fin m → Bool} (hKx : unitaryEquiv K (ket x) = ket x)
    (y : Fin m → Bool) :
    (unitaryEquiv (commutatorGadgetGate φ G K) (ket (Fin.append (allOnes n) x))).ofLp
        (Fin.append (allOnes n) y) =
      (ket x).ofLp y +
        djBeta φ ^ 2 *
          (unitaryEquiv K (unitaryEquiv G (ket x) - ket x) -
            (unitaryEquiv G (ket x) - ket x)).ofLp y +
        djBeta φ ^ 4 *
          (unitaryEquiv G
              (unitaryEquiv K (unitaryEquiv G (ket x) - ket x) -
                (unitaryEquiv G (ket x) - ket x)) -
            (unitaryEquiv K (unitaryEquiv G (ket x) - ket x) -
              (unitaryEquiv G (ket x) - ket x))).ofLp y := by
  let Q₁ := djGadgetGate φ G
  let Q₂ := multiControlled n K
  have hQ₁sq : Q₁ * Q₁ = 1 := djGadgetGate_mul_self φ hG
  -- Step 1: `Q₂ |1^n, x⟩ = |1^n, x⟩`.
  have hstep1 : unitaryEquiv Q₂ (ket (Fin.append (allOnes n) x)) =
      ket (Fin.append (allOnes n) x) := by
    ext z
    let w : Fin n → Bool := fun i => z (Fin.castAdd m i)
    let t : Fin m → Bool := fun j => z (Fin.natAdd n j)
    have hz : z = Fin.append w t :=
      funext fun i => Fin.addCases (fun _ => by simp [w]) (fun _ => by simp [t]) i
    rw [hz, unitaryEquiv_apply, mulVec, dotProduct]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Q₂, multiControlled_apply, Fin.append_left, Fin.append_right]
    have hall : ∀ i : Fin n, allOnes n i = true := fun _ => rfl
    have hiff : Fin.append w t = Fin.append (allOnes n) x ↔ w = allOnes n ∧ t = x := by
      rw [← (ctrlSplitEquiv n m).injective.eq_iff, Prod.ext_iff]; simp [ctrlSplitEquiv_apply]
    simp only [hall]
    rw [if_congr hiff rfl rfl]
    have hKxt : (K : Matrix _ _ ℂ) t x = if t = x then 1 else 0 := by
      have := congrArg (fun v : Qubits m => v.ofLp t) hKx
      simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using this
    have heta : (fun i => w i) = (fun _ => true) ↔ w = allOnes n :=
      ⟨fun h => funext fun i => congrFun h i, fun h => funext fun i => congrFun h i⟩
    simp only [heta]
    by_cases hw : w = allOnes n <;> simp [hw, hKxt]
  -- Define `v := (K - I)(G - I) |x⟩` and the embedded vector `emb v := |1^n⟩ ⊗ v`.
  let dG : Qubits m := unitaryEquiv G (ket x) - ket x
  let v : Qubits m := unitaryEquiv K dG - dG
  let embV : Qubits (n + m) := WithLp.toLp 2 fun z =>
    if (fun i => z (Fin.castAdd m i)) = allOnes n then v.ofLp (fun j => z (Fin.natAdd n j)) else 0
  -- Step 2: `Q₂ (Q₁ |1^n, x⟩) = Q₁ |1^n, x⟩ + β² • embV`.
  have hstep2 : unitaryEquiv Q₂ (unitaryEquiv Q₁ (ket (Fin.append (allOnes n) x))) =
      unitaryEquiv Q₁ (ket (Fin.append (allOnes n) x)) + djBeta φ ^ 2 • embV := by
    let ψ₁ := unitaryEquiv Q₁ (ket (Fin.append (allOnes n) x))
    have hslice (t : Fin m → Bool) :
        ψ₁.ofLp (Fin.append (allOnes n) t) = (ket x).ofLp t + djBeta φ ^ 2 * dG.ofLp t := by
      have h := djGadgetGate_eval_allOnes_slice φ G (ket x) t
      have hemb : (WithLp.toLp 2 fun z : Fin (n + m) → Bool =>
          if (fun i => z (Fin.castAdd m i)) = allOnes n then
            (ket x).ofLp (fun j => z (Fin.natAdd n j))
          else 0) = ket (Fin.append (allOnes n) x) := by
        ext z
        let w : Fin n → Bool := fun i => z (Fin.castAdd m i)
        let u : Fin m → Bool := fun j => z (Fin.natAdd n j)
        have hz : z = Fin.append w u :=
          funext fun i => Fin.addCases (fun _ => by simp [w]) (fun _ => by simp [u]) i
        rw [hz]
        have hiff : Fin.append w u = Fin.append (allOnes n) x ↔ w = allOnes n ∧ u = x := by
          rw [← (ctrlSplitEquiv n m).injective.eq_iff, Prod.ext_iff]; simp [ctrlSplitEquiv_apply]
        simp only [Fin.append_left, Fin.append_right, ket_apply, hiff]
        by_cases hw : w = allOnes n <;> simp [hw]
      rw [hemb] at h
      simpa [ψ₁, Q₁, dG] using h
    ext z
    let w : Fin n → Bool := fun i => z (Fin.castAdd m i)
    let t : Fin m → Bool := fun j => z (Fin.natAdd n j)
    have hz : z = Fin.append w t :=
      funext fun i => Fin.addCases (fun _ => by simp [w]) (fun _ => by simp [t]) i
    rw [hz]
    let e := ctrlSplitEquiv n m
    rw [unitaryEquiv_apply, mulVec, dotProduct]
    rw [Fintype.sum_equiv e _
      (fun p => (Q₂ : Matrix _ _ ℂ) (Fin.append w t) (Fin.append p.1 p.2) *
        ψ₁.ofLp (Fin.append p.1 p.2))
      (fun u => by
        simp only [e, ctrlSplitEquiv_apply]
        have hre : Fin.append (fun i => u (Fin.castAdd m i)) (fun j => u (Fin.natAdd n j)) = u :=
          funext fun i => Fin.addCases (fun _ => by simp) (fun _ => by simp) i
        rw [hre]), Fintype.sum_prod_type]
    have hmc (c : Fin n → Bool) (u : Fin m → Bool) :
        (Q₂ : Matrix _ _ ℂ) (Fin.append w t) (Fin.append c u) =
          if w = c then
            if c = allOnes n then (K : Matrix _ _ ℂ) t u else if t = u then 1 else 0
          else 0 := by
      simp only [Q₂, multiControlled_apply, Fin.append_left, Fin.append_right]
      have hall : (∀ i : Fin n, c i = true) ↔ c = allOnes n :=
        ⟨fun h => funext h, fun h i => congrFun h i⟩
      simp only [hall]
    simp_rw [hmc]
    rw [Finset.sum_eq_single w (fun c _ hc => Finset.sum_eq_zero fun u _ => by simp [Ne.symm hc])
      (by simp)]
    simp only [↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, embV, Fin.append_left, Fin.append_right]
    by_cases hw : w = allOnes n
    · rw [hw]
      simp only [↓reduceIte, hslice]
      have hKsum : (∑ u : Fin m → Bool, (K : Matrix _ _ ℂ) t u * ((ket x).ofLp u +
            djBeta φ ^ 2 * dG.ofLp u)) =
          (unitaryEquiv K (ket x)).ofLp t + djBeta φ ^ 2 * (unitaryEquiv K dG).ofLp t := by
        simp only [mul_add, Finset.sum_add_distrib, unitaryEquiv_apply, mulVec, dotProduct]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      rw [hKsum, hKx]
      have hpsi : (unitaryEquiv Q₁ (ket (Fin.append (allOnes n) x))).ofLp
          (Fin.append (allOnes n) t) = (ket x).ofLp t + djBeta φ ^ 2 * dG.ofLp t := hslice t
      rw [hpsi]
      simp only [v, WithLp.ofLp_sub, Pi.sub_apply]
      have ht_eta : (fun j => t j) = t := rfl
      rw [ht_eta]; ring
    · simp only [hw, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        mul_zero, add_zero]
      rfl
  -- Step 3: apply `Q₁` to `hstep2` using `Q₁² = 1`, then evaluate at `(allOnes n, y)`!
  have hstep3 : unitaryEquiv (commutatorGadgetGate φ G K) (ket (Fin.append (allOnes n) x)) =
      ket (Fin.append (allOnes n) x) + djBeta φ ^ 2 • unitaryEquiv Q₁ embV := by
    calc unitaryEquiv (commutatorGadgetGate φ G K) (ket (Fin.append (allOnes n) x))
        = unitaryEquiv Q₁ (unitaryEquiv Q₂ (unitaryEquiv Q₁
            (unitaryEquiv Q₂ (ket (Fin.append (allOnes n) x))))) := by
          simp [commutatorGadgetGate, Q₁, Q₂, unitaryEquiv_mul]
      _ = unitaryEquiv Q₁ (unitaryEquiv Q₁ (ket (Fin.append (allOnes n) x)) +
            djBeta φ ^ 2 • embV) := by rw [hstep1, hstep2]
      _ = unitaryEquiv (Q₁ * Q₁) (ket (Fin.append (allOnes n) x)) +
            djBeta φ ^ 2 • unitaryEquiv Q₁ embV := by
          rw [map_add, map_smul, unitaryEquiv_mul]
      _ = ket (Fin.append (allOnes n) x) + djBeta φ ^ 2 • unitaryEquiv Q₁ embV := by
          rw [hQ₁sq, unitaryEquiv_one]
  rw [hstep3]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hket : (ket (Fin.append (allOnes n) x)).ofLp (Fin.append (allOnes n) y) =
      (ket x).ofLp y := by
    have hiff : Fin.append (allOnes n) y = Fin.append (allOnes n) x ↔ y = x := by
      rw [← (ctrlSplitEquiv n m).injective.eq_iff, Prod.ext_iff]; simp [ctrlSplitEquiv_apply]
    simp [ket_apply, hiff]
  rw [hket, djGadgetGate_eval_allOnes_slice φ G v y]
  simp only [v, dG, WithLp.ofLp_sub, Pi.sub_apply]
  ring

/-! ### Superposition and non-affine commutator blocks -/

/-- `G_sup = (H₀ · CX_{0→1} · H₀) ⊗ I` on `3` qubits. -/
noncomputable def supGateG : Gate 3 :=
  let h0 : Gate 3 := place ⟨![0], fun a b _ => Subsingleton.elim a b⟩ Gate.hadamard
  let cx01 : Gate 3 := place ⟨![0, 1], fun a b h => by fin_cases a <;> fin_cases b <;> simp_all⟩
    Gate.cnot
  h0 * cx01 * h0

/-- `K_sup = I ⊗ CX_{1→2}` on `3` qubits. -/
noncomputable def supGateK : Gate 3 :=
  place ⟨![1, 2], fun a b h => by fin_cases a <;> fin_cases b <;> simp_all⟩ Gate.cnot

/-- `G_na = TOF(0, 1; 2) ⊗ I` on `4` qubits. -/
noncomputable def naGateG : Gate 4 :=
  place ⟨![0, 1, 2], fun a b h => by fin_cases a <;> fin_cases b <;> simp_all⟩ Gate.toffoli

/-- `K_na = I ⊗ I ⊗ CX_{2→3}` on `4` qubits. -/
noncomputable def naGateK : Gate 4 :=
  place ⟨![2, 3], fun a b h => by fin_cases a <;> fin_cases b <;> simp_all⟩ Gate.cnot

private theorem ofInvolutive_mul_self {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) : Gate.ofInvolutive f hf * Gate.ofInvolutive f hf = 1 := by
  apply Subtype.ext; ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, OneMemClass.coe_one, Matrix.one_apply,
    Gate.ofInvolutive, Gate.ofPerm_apply]
  have h1 (z : Fin k → Bool) : (y = hf.toPerm f z) ↔ z = f y :=
    ⟨fun h => by change y = f z at h; rw [h, hf z], fun h => by change y = f z; rw [h, hf y]⟩
  have h2 : (f y = hf.toPerm f x) ↔ y = x :=
    ⟨fun h => by change f y = f x at h; rw [← hf y, h, hf x],
     fun h => by change f y = f x; rw [h]⟩
  simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h2]

theorem cnot_mul_self : Gate.cnot * Gate.cnot = 1 := ofInvolutive_mul_self _ _
theorem toffoli_mul_self : Gate.toffoli * Gate.toffoli = 1 := ofInvolutive_mul_self _ _

theorem supGateG_mul_self : supGateG * supGateG = 1 := by
  let h0 : Gate 3 := place (⟨![0], fun a b _ => Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 3)
    Gate.hadamard
  let cx : Gate 3 := place (⟨![0, 1], fun a b h => by fin_cases a <;> fin_cases b <;> simp_all⟩ :
    Fin 2 ↪ Fin 3) Gate.cnot
  have hh : h0 * h0 = 1 := by rw [← map_mul, Gate.hadamard_mul_self, map_one]
  have hc : cx * cx = 1 := by rw [← map_mul, cnot_mul_self, map_one]
  change (h0 * cx * h0) * (h0 * cx * h0) = 1
  calc (h0 * cx * h0) * (h0 * cx * h0)
      = h0 * cx * (h0 * h0) * cx * h0 := by simp [mul_assoc]
    _ = h0 * (cx * cx) * h0 := by rw [hh, mul_one]; simp [mul_assoc]
    _ = 1 := by rw [hc, mul_one, hh]

theorem supGateK_mul_self : supGateK * supGateK = 1 := by
  rw [supGateK, ← map_mul, cnot_mul_self, map_one]

theorem naGateG_mul_self : naGateG * naGateG = 1 := by
  rw [naGateG, ← map_mul, toffoli_mul_self, map_one]

theorem naGateK_mul_self : naGateK * naGateK = 1 := by
  rw [naGateK, ← map_mul, cnot_mul_self, map_one]

private theorem fin3_eq_iff (z : Fin 3 → Bool) (a b c : Bool) :
    z = ![a, b, c] ↔ z 0 = a ∧ z 1 = b ∧ z 2 = c :=
  ⟨fun h => by subst h; simp, fun ⟨h0, h1, h2⟩ => funext fun i => by fin_cases i <;> assumption⟩

private theorem fin4_eq_iff (z : Fin 4 → Bool) (a b c d : Bool) :
    z = ![a, b, c, d] ↔ z 0 = a ∧ z 1 = b ∧ z 2 = c ∧ z 3 = d :=
  ⟨fun h => by subst h; simp,
   fun ⟨h0, h1, h2, h3⟩ => funext fun i => by fin_cases i <;> assumption⟩

/-- Helper: evaluating `supGateG` on any computational basis state `|x⟩`. -/
private theorem supGateG_eval_ket (x y : Fin 3 → Bool) :
    (unitaryEquiv supGateG (ket x)).ofLp y =
      if y 2 = x 2 then
        if y 1 = x 1 then
          if y 0 = x 0 then (1 / 2 : ℂ) else (1 / 2 : ℂ)
        else
          (if x 0 then -1 else 1) * (if y 0 then -1 else 1) * (1 / 2 : ℂ)
      else 0 := by
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hcx (a b c : Bool) :
      unitaryEquiv (place (⟨![0, 1], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩ :
          Fin 2 ↪ Fin 3) Gate.cnot) (ket ![a, b, c]) = ket ![a, b ^^ a, c] := by
    let w : Fin 2 ↪ Fin 3 := ⟨![0, 1], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩
    have h := PlacedGate.eval_ofPerm_ket_of_update (m := 3)
      (Function.Involutive.toPerm (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0))
        (fun z => by funext i; fin_cases i <;> simp))
      w 1 (fun z => z 1 ^^ z 0) (fun _ => rfl) ![a, b, c]
    change (PlacedGate.mk 2 Gate.cnot w).eval (ket ![a, b, c]) = _
    exact h.trans (by congr 1; funext i; fin_cases i <;> rfl)
  have hh (a b c : Bool) :
      unitaryEquiv (place (⟨![0], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 3)
          Gate.hadamard) (ket ![a, b, c]) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket ![false, b, c] +
          ((if a then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • ket ![true, b, c] := by
    let w0 : Fin 1 ↪ Fin 3 := ⟨![0], fun i j _ => Subsingleton.elim i j⟩
    change unitaryEquiv (place w0 Gate.hadamard) (ket ![a, b, c]) = _
    ext z
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, place_apply, Gate.hadamard_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.exists_fin_one]
    have hw0 : w0 0 = 0 := rfl
    have hagree : (∀ j : Fin 3, ¬ (0 : Fin 3) = j → z j = ![a, b, c] j) ↔ z 1 = b ∧ z 2 = c := by
      constructor
      · intro h; exact ⟨h 1 (by decide), h 2 (by decide)⟩
      · rintro ⟨h1, h2⟩ j hj; fin_cases j
        · exact absurd rfl hj
        · exact h1
        · exact h2
    simp only [hw0, hagree, fin3_eq_iff, Function.comp_apply, Matrix.cons_val_zero]
    cases hz0 : z 0 <;> by_cases h12 : z 1 = b ∧ z 2 = c <;> cases a <;> simp [h12]
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  have hy : y = ![y 0, y 1, y 2] := by funext i; fin_cases i <;> rfl
  rw [hx, hy]
  simp only [supGateG, unitaryEquiv_mul, hh, map_add, map_smul, hcx, Bool.xor_false, Bool.xor_true,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply,
    fin3_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> cases x 0 <;> cases x 1 <;> cases x 2 <;>
    simp [hsq]

private theorem supGateK_eval_ket (x : Fin 3 → Bool) :
    unitaryEquiv supGateK (ket x) = ket ![x 0, x 1, x 2 ^^ x 1] := by
  let w : Fin 2 ↪ Fin 3 := ⟨![1, 2], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩
  have h := PlacedGate.eval_ofPerm_ket_of_update (m := 3)
    (Function.Involutive.toPerm (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0))
      (fun z => by funext i; fin_cases i <;> simp))
    w 1 (fun z => z 1 ^^ z 0) (fun _ => rfl) x
  change (PlacedGate.mk 2 Gate.cnot w).eval (ket x) = _
  exact h.trans (by congr 1; funext i; fin_cases i <;> rfl)

private theorem naGateG_eval_ket (x : Fin 4 → Bool) :
    unitaryEquiv naGateG (ket x) = ket ![x 0, x 1, x 2 ^^ (x 0 && x 1), x 3] := by
  let w : Fin 3 ↪ Fin 4 := ⟨![0, 1, 2], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩
  have h := PlacedGate.eval_ofPerm_ket_of_update (m := 4)
    (Function.Involutive.toPerm (fun z : Fin 3 → Bool => Function.update z 2 (z 2 ^^ (z 0 && z 1)))
      (fun z => by funext i; fin_cases i <;> simp))
    w 2 (fun z => z 2 ^^ (z 0 && z 1)) (fun _ => rfl) x
  change (PlacedGate.mk 3 Gate.toffoli w).eval (ket x) = _
  exact h.trans (by congr 1; funext i; fin_cases i <;> rfl)

private theorem naGateK_eval_ket (x : Fin 4 → Bool) :
    unitaryEquiv naGateK (ket x) = ket ![x 0, x 1, x 2, x 3 ^^ x 2] := by
  let w : Fin 2 ↪ Fin 4 := ⟨![2, 3], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩
  have h := PlacedGate.eval_ofPerm_ket_of_update (m := 4)
    (Function.Involutive.toPerm (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0))
      (fun z => by funext i; fin_cases i <;> simp))
    w 1 (fun z => z 1 ^^ z 0) (fun _ => rfl) x
  change (PlacedGate.mk 2 Gate.cnot w).eval (ket x) = _
  exact h.trans (by congr 1; funext i; fin_cases i <;> rfl)

/-- Exact amplitudes of the superposition commutator block on `|1^n, 0, 0, 0⟩` at `(1^n, 0, 0, 1)`
and `(1^n, 1, 0, 0)` (both equal to `½ β⁴`), and `(1^n, 1, 0, 1)` (equal to `-½ β⁴`). -/
theorem supCommutator_amplitudes (φ : (Fin n → Bool) → Bool) :
    let R := commutatorGadgetGate φ supGateG supGateK
    (unitaryEquiv R (ket (Fin.append (allOnes n) ![false, false, false]))).ofLp
        (Fin.append (allOnes n) ![false, false, true]) = (1 / 2 : ℂ) * djBeta φ ^ 4 ∧
    (unitaryEquiv R (ket (Fin.append (allOnes n) ![false, false, false]))).ofLp
        (Fin.append (allOnes n) ![true, false, false]) = (1 / 2 : ℂ) * djBeta φ ^ 4 ∧
    (unitaryEquiv R (ket (Fin.append (allOnes n) ![false, false, false]))).ofLp
        (Fin.append (allOnes n) ![true, false, true]) = -(1 / 2 : ℂ) * djBeta φ ^ 4 := by
  dsimp only
  have hK0 : unitaryEquiv supGateK (ket ![false, false, false]) = ket ![false, false, false] := by
    rw [supGateK_eval_ket]; congr 1
  have hG0 : unitaryEquiv supGateG (ket ![false, false, false]) - ket ![false, false, false] =
      (-(1 / 2 : ℂ)) • ket ![false, false, false] + (1 / 2 : ℂ) • ket ![true, false, false] +
        (1 / 2 : ℂ) • ket ![false, true, false] + (-(1 / 2 : ℂ)) • ket ![true, true, false] := by
    ext z
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, supGateG_eval_ket, ket_apply, fin3_eq_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    cases z 0 <;> cases z 1 <;> cases z 2 <;> norm_num
  have hKG0 : unitaryEquiv supGateK
        (unitaryEquiv supGateG (ket ![false, false, false]) - ket ![false, false, false]) -
        (unitaryEquiv supGateG (ket ![false, false, false]) - ket ![false, false, false]) =
      (1 / 2 : ℂ) • ket ![false, true, true] - (1 / 2 : ℂ) • ket ![false, true, false] -
        (1 / 2 : ℂ) • ket ![true, true, true] + (1 / 2 : ℂ) • ket ![true, true, false] := by
    rw [hG0, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      supGateK_eval_ket, supGateK_eval_ket, supGateK_eval_ket, supGateK_eval_ket]
    ext z
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, ket_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Bool.xor_false, Bool.xor_true, fin3_eq_iff]
    cases z 0 <;> cases z 1 <;> cases z 2 <;> norm_num
  set v : Qubits 3 :=
    (1 / 2 : ℂ) • ket ![false, true, true] - (1 / 2 : ℂ) • ket ![false, true, false] -
      (1 / 2 : ℂ) • ket ![true, true, true] + (1 / 2 : ℂ) • ket ![true, true, false]
  have heval (y : Fin 3 → Bool) :
      (unitaryEquiv (commutatorGadgetGate φ supGateG supGateK)
          (ket (Fin.append (allOnes n) ![false, false, false]))).ofLp (Fin.append (allOnes n) y) =
        (ket ![false, false, false]).ofLp y +
          djBeta φ ^ 2 * v.ofLp y +
          djBeta φ ^ 4 * (unitaryEquiv supGateG v - v).ofLp y := by
    rw [commutatorGadgetGate_allOnes_apply φ supGateG_mul_self hK0 y, hKG0]
  have hcheck (y : Fin 3 → Bool) :
      (unitaryEquiv supGateG v).ofLp y =
        (1 / 2 : ℂ) * (unitaryEquiv supGateG (ket ![false, true, true])).ofLp y -
        (1 / 2 : ℂ) * (unitaryEquiv supGateG (ket ![false, true, false])).ofLp y -
        (1 / 2 : ℂ) * (unitaryEquiv supGateG (ket ![true, true, true])).ofLp y +
        (1 / 2 : ℂ) * (unitaryEquiv supGateG (ket ![true, true, false])).ofLp y := by
    simp [v, map_add, map_sub, map_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [heval, WithLp.ofLp_sub, Pi.sub_apply, hcheck]
    simp [v, supGateG_eval_ket, ket_apply]; ring
  · rw [heval, WithLp.ofLp_sub, Pi.sub_apply, hcheck]
    simp [v, supGateG_eval_ket, ket_apply]; ring
  · rw [heval, WithLp.ofLp_sub, Pi.sub_apply, hcheck]
    simp [v, supGateG_eval_ket, ket_apply]; ring

/-- Exact action of the non-affine commutator block on `|1^n, a, b, 0, 0⟩`:
when `a ∧ b = false`, it fixes `|1^n, a, b, 0, 0⟩`; when `(a, b) = (true, true)`, its amplitude
at `(1^n, 1, 1, 0, 1)` is `β⁴`, and `a, b` are always preserved. -/
theorem naCommutator_action (φ : (Fin n → Bool) → Bool) :
    let R := commutatorGadgetGate φ naGateG naGateK
    (∀ a b : Bool, (a && b) = false →
      unitaryEquiv R (ket (Fin.append (allOnes n) ![a, b, false, false])) =
        ket (Fin.append (allOnes n) ![a, b, false, false])) ∧
    (unitaryEquiv R (ket (Fin.append (allOnes n) ![true, true, false, false]))).ofLp
        (Fin.append (allOnes n) ![true, true, false, true]) = djBeta φ ^ 4 ∧
    (∀ a b : Bool, ∀ z : Fin (n + 4) → Bool,
      (unitaryEquiv R (ket (Fin.append (allOnes n) ![a, b, false, false]))).ofLp z ≠ 0 →
        z (Fin.natAdd n 0) = a ∧ z (Fin.natAdd n 1) = b) := by
  dsimp only
  have hK0 (a b : Bool) : unitaryEquiv naGateK (ket ![a, b, false, false]) =
      ket ![a, b, false, false] := by
    rw [naGateK_eval_ket]; congr 1
  -- Both `Q₁` and `Q₂` preserve the `(a, b)` bits (qubits `n` and `n + 1`).
  have hQ1_ab (x y : Fin (n + 4) → Bool) (h : (djGadgetGate φ naGateG : Matrix _ _ ℂ) y x ≠ 0) :
      y (Fin.natAdd n 0) = x (Fin.natAdd n 0) ∧ y (Fin.natAdd n 1) = x (Fin.natAdd n 1) := by
    let w : Fin n → Bool := fun i => y (Fin.castAdd 4 i)
    let yt : Fin 4 → Bool := fun j => y (Fin.natAdd n j)
    let a : Fin n → Bool := fun i => x (Fin.castAdd 4 i)
    let xt : Fin 4 → Bool := fun j => x (Fin.natAdd n j)
    have hy : y = Fin.append w yt := by
      funext i; exact Fin.addCases (fun _ => by simp [w]) (fun _ => by simp [yt]) i
    have hx : x = Fin.append a xt := by
      funext i; exact Fin.addCases (fun _ => by simp [a]) (fun _ => by simp [xt]) i
    rw [hy, hx, djGadgetGate_apply] at h
    have hna : (naGateG : Matrix _ _ ℂ) yt xt =
        if yt = ![xt 0, xt 1, xt 2 ^^ (xt 0 && xt 1), xt 3] then 1 else 0 := by
      have h1 := congrArg (fun v : Qubits 4 => v.ofLp yt) (naGateG_eval_ket xt)
      simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using h1
    rw [hna] at h
    by_contra hne
    have hneq1 : yt ≠ xt := fun heq => hne ⟨congrFun heq 0, congrFun heq 1⟩
    have hneq2 : yt ≠ ![xt 0, xt 1, xt 2 ^^ (xt 0 && xt 1), xt 3] := fun heq =>
      hne ⟨by simpa using congrFun heq 0, by simpa using congrFun heq 1⟩
    simp [hneq1, hneq2] at h
  have hQ2_ab (x y : Fin (n + 4) → Bool) (h : (multiControlled n naGateK : Matrix _ _ ℂ) y x ≠ 0) :
      y (Fin.natAdd n 0) = x (Fin.natAdd n 0) ∧ y (Fin.natAdd n 1) = x (Fin.natAdd n 1) := by
    rw [multiControlled_apply] at h
    split_ifs at h with hc hall ht
    · have hna : (naGateK : Matrix _ _ ℂ) (fun j => y (Fin.natAdd n j))
          (fun j => x (Fin.natAdd n j)) =
          if (fun j => y (Fin.natAdd n j)) =
            ![x (Fin.natAdd n 0), x (Fin.natAdd n 1), x (Fin.natAdd n 2),
              x (Fin.natAdd n 3) ^^ x (Fin.natAdd n 2)] then 1 else 0 := by
        have h1 := congrArg (fun v : Qubits 4 => v.ofLp (fun j => y (Fin.natAdd n j)))
          (naGateK_eval_ket (fun j => x (Fin.natAdd n j)))
        simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using h1
      rw [hna] at h
      by_contra hne
      have hneq : (fun j => y (Fin.natAdd n j)) ≠
          ![x (Fin.natAdd n 0), x (Fin.natAdd n 1), x (Fin.natAdd n 2),
            x (Fin.natAdd n 3) ^^ x (Fin.natAdd n 2)] := fun heq =>
        hne ⟨by simpa using congrFun heq 0, by simpa using congrFun heq 1⟩
      simp [hneq] at h
    · exact ⟨congrFun ht 0, congrFun ht 1⟩
    · exact absurd rfl h
    · exact absurd rfl h
  have hmul_ab {A B : Matrix (Fin (n + 4) → Bool) (Fin (n + 4) → Bool) ℂ}
      (hA : ∀ x y, A y x ≠ 0 → y (Fin.natAdd n 0) = x (Fin.natAdd n 0) ∧
        y (Fin.natAdd n 1) = x (Fin.natAdd n 1))
      (hB : ∀ x y, B y x ≠ 0 → y (Fin.natAdd n 0) = x (Fin.natAdd n 0) ∧
        y (Fin.natAdd n 1) = x (Fin.natAdd n 1))
      (x y : Fin (n + 4) → Bool) (h : (A * B) y x ≠ 0) :
      y (Fin.natAdd n 0) = x (Fin.natAdd n 0) ∧ y (Fin.natAdd n 1) = x (Fin.natAdd n 1) := by
    rw [Matrix.mul_apply] at h
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hz1 := hA z y (left_ne_zero_of_mul hz)
    have hz2 := hB x z (right_ne_zero_of_mul hz)
    exact ⟨hz1.1.trans hz2.1, hz1.2.trans hz2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: when `a && b = false`, both `Q₁` and `Q₂` fix `|1^n, a, b, 0, 0⟩`.
    intro a b hab
    have hGfix : unitaryEquiv naGateG (ket ![a, b, false, false]) = ket ![a, b, false, false] := by
      rw [naGateG_eval_ket]; congr 1; funext i; fin_cases i <;> simp [hab]
    have hQ1fix : unitaryEquiv (djGadgetGate φ naGateG)
        (ket (Fin.append (allOnes n) ![a, b, false, false])) =
        ket (Fin.append (allOnes n) ![a, b, false, false]) := by
      ext z
      let w : Fin n → Bool := fun i => z (Fin.castAdd 4 i)
      let t : Fin 4 → Bool := fun j => z (Fin.natAdd n j)
      have hz : z = Fin.append w t := by
        funext i; exact Fin.addCases (fun _ => by simp [w]) (fun _ => by simp [t]) i
      rw [hz, lemma_DJ_gadget_eval, hGfix]
      have hsum : (djPsi φ).ofLp w * (ket ![a, b, false, false]).ofLp t +
          djBeta φ * ((djPsiPrime φ).ofLp w * (ket ![a, b, false, false]).ofLp t) =
          (djPsi φ + djBeta φ • djPsiPrime φ).ofLp w * (ket ![a, b, false, false]).ofLp t := by
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsum, djPsi_add_beta_djPsiPrime]
      have hiff : Fin.append w t = Fin.append (allOnes n) ![a, b, false, false] ↔
          w = allOnes n ∧ t = ![a, b, false, false] := by
        rw [← (ctrlSplitEquiv n 4).injective.eq_iff, Prod.ext_iff]; simp [ctrlSplitEquiv_apply]
      simp only [ket_apply, hiff]
      by_cases hw : w = allOnes n <;> by_cases ht : t = ![a, b, false, false] <;> simp [hw, ht]
    have hQ2fix : unitaryEquiv (multiControlled n naGateK)
        (ket (Fin.append (allOnes n) ![a, b, false, false])) =
        ket (Fin.append (allOnes n) ![a, b, false, false]) := by
      ext z
      let w : Fin n → Bool := fun i => z (Fin.castAdd 4 i)
      let t : Fin 4 → Bool := fun j => z (Fin.natAdd n j)
      have hz : z = Fin.append w t := by
        funext i; exact Fin.addCases (fun _ => by simp [w]) (fun _ => by simp [t]) i
      rw [hz, unitaryEquiv_apply, mulVec, dotProduct]
      simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, multiControlled_apply, Fin.append_left, Fin.append_right]
      have hall : ∀ i : Fin n, allOnes n i = true := fun _ => rfl
      have hiff : Fin.append w t = Fin.append (allOnes n) ![a, b, false, false] ↔
          w = allOnes n ∧ t = ![a, b, false, false] := by
        rw [← (ctrlSplitEquiv n 4).injective.eq_iff, Prod.ext_iff]; simp [ctrlSplitEquiv_apply]
      simp only [hall]
      rw [if_congr hiff rfl rfl]
      have hKt : (naGateK : Matrix _ _ ℂ) t ![a, b, false, false] =
          if t = ![a, b, false, false] then 1 else 0 := by
        have := congrArg (fun v : Qubits 4 => v.ofLp t) (hK0 a b)
        simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using this
      have heta : (fun i => w i) = (fun _ => true) ↔ w = allOnes n :=
        ⟨fun h => funext fun i => congrFun h i, fun h => funext fun i => congrFun h i⟩
      simp only [heta]
      by_cases hw : w = allOnes n <;> simp [hw, hKt]
    simp [commutatorGadgetGate, unitaryEquiv_mul, hQ1fix, hQ2fix]
  · -- Part 2: at `(1^n, 1, 1, 0, 1)`, amplitude is `β⁴`.
    rw [commutatorGadgetGate_allOnes_apply φ naGateG_mul_self (hK0 true true)]
    have hG1 : unitaryEquiv naGateG (ket ![true, true, false, false]) =
        ket ![true, true, true, false] := by rw [naGateG_eval_ket]; congr 1
    have hK1 : unitaryEquiv naGateK (ket ![true, true, true, false]) =
        ket ![true, true, true, true] := by rw [naGateK_eval_ket]; congr 1
    have hG2 : unitaryEquiv naGateG (ket ![true, true, true, true]) =
        ket ![true, true, false, true] := by rw [naGateG_eval_ket]; congr 1
    have hG3 : unitaryEquiv naGateG (ket ![true, true, true, false]) =
        ket ![true, true, false, false] := by rw [naGateG_eval_ket]; congr 1
    rw [hG1, map_sub, hK1, hK0 true true]
    have hsimpl : (ket ![true, true, true, true] - ket ![true, true, false, false]) -
        (ket ![true, true, true, false] - ket ![true, true, false, false]) =
        ket ![true, true, true, true] - ket ![true, true, true, false] := by abel
    rw [hsimpl, map_sub, hG2, hG3]
    simp [ket_apply]
  · -- Part 3: `(a, b)` bits are preserved.
    intro a b z hz
    have hR : ((commutatorGadgetGate φ naGateG naGateK : Matrix _ _ ℂ)) z
        (Fin.append (allOnes n) ![a, b, false, false]) ≠ 0 := by
      simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hz
    have hpres := hmul_ab (hmul_ab (hmul_ab hQ1_ab hQ2_ab) hQ1_ab) hQ2_ab
      (Fin.append (allOnes n) ![a, b, false, false]) z (by simpa [commutatorGadgetGate] using hR)
    simpa using hpres

/-! ### Full `(2n + 7)`-qubit repaired semantic circuit -/

/-- Upper block embedding `Fin (n + 3) ↪ Fin ((n + 3) + (n + 4))`. -/
@[expose] def upperEmb (n : ℕ) : Fin (n + 3) ↪ Fin ((n + 3) + (n + 4)) :=
  ⟨Fin.castAdd (n + 4), Fin.castAdd_injective _ _⟩
theorem upperEmb_apply (n : ℕ) (i : Fin (n + 3)) : upperEmb n i = Fin.castAdd (n + 4) i := rfl

/-- Lower block embedding `Fin (n + 4) ↪ Fin ((n + 3) + (n + 4))`. -/
@[expose] def lowerEmb (n : ℕ) : Fin (n + 4) ↪ Fin ((n + 3) + (n + 4)) :=
  ⟨Fin.natAdd (n + 3), Fin.natAdd_injective _ _⟩
theorem lowerEmb_apply (n : ℕ) (i : Fin (n + 4)) : lowerEmb n i = Fin.natAdd (n + 3) i := rfl

/-- The **repaired reduction circuit** on `(n + 3) + (n + 4)` qubits, placing `R(G_sup, K_sup, φ)`
on the upper block and `R(G_na, K_na, φ)` on the lower block. -/
noncomputable def repairedSemanticCircuit (φ : (Fin n → Bool) → Bool) :
    Circuit ((n + 3) + (n + 4)) :=
  [PlacedGate.mk (n + 3) (commutatorGadgetGate φ supGateG supGateK) (upperEmb n),
   PlacedGate.mk (n + 4) (commutatorGadgetGate φ naGateG naGateK) (lowerEmb n)]

theorem repairedSemanticCircuit_matrix_eq_one_of_balanced {φ : (Fin n → Bool) → Bool}
    (hbal : IsBalancedPred φ) : (repairedSemanticCircuit φ).matrix = 1 := by
  simp only [repairedSemanticCircuit, Circuit.matrix_cons, Circuit.matrix_nil,
    PlacedGate.matrix, commutatorGadgetGate_eq_one_of_balanced φ supGateG_mul_self supGateK_mul_self
      hbal,
    commutatorGadgetGate_eq_one_of_balanced φ naGateG_mul_self naGateK_mul_self hbal, map_one,
    mul_one]

/-- When `φ` is balanced, the repaired reduction circuit is equivalent to the identity on ALL
inputs. -/
theorem repairedSemanticCircuit_isIdentity_of_balanced {φ : (Fin n → Bool) → Bool}
    (hbal : IsBalancedPred φ) : IsIdentityCircuit (repairedSemanticCircuit φ) :=
  CircuitEquiv.of_matrix_eq (repairedSemanticCircuit_matrix_eq_one_of_balanced hbal)

/-- Matrix entries of two disjoint placed gates factor as the product of the two block entries. -/
theorem matrix_two_blocks {A : Gate (n + 3)} {B : Gate (n + 4)}
    (u₁ u₂ : Fin (n + 3) → Bool) (v₁ v₂ : Fin (n + 4) → Bool) :
    ((Circuit.matrix [PlacedGate.mk (n + 3) A (upperEmb n),
        PlacedGate.mk (n + 4) B (lowerEmb n)] : Matrix _ _ ℂ))
        (Fin.append u₂ v₂) (Fin.append u₁ v₁) =
      (A : Matrix _ _ ℂ) u₂ u₁ * (B : Matrix _ _ ℂ) v₂ v₁ := by
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix,
    Submonoid.coe_mul, Matrix.mul_apply]
  let e := ctrlSplitEquiv (n + 3) (n + 4)
  rw [Fintype.sum_equiv e _
    (fun p => (place (lowerEmb n) B : Matrix _ _ ℂ) (Fin.append u₂ v₂) (Fin.append p.1 p.2) *
      (place (upperEmb n) A : Matrix _ _ ℂ) (Fin.append p.1 p.2) (Fin.append u₁ v₁))
    (fun z => by
      simp only [e, ctrlSplitEquiv_apply]
      have hre : Fin.append (fun i => z (Fin.castAdd (n + 4) i))
          (fun j => z (Fin.natAdd (n + 3) j)) = z := by
        funext i; exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i
      rw [hre]), Fintype.sum_prod_type]
  have hup (c : Fin (n + 3) → Bool) (d : Fin (n + 4) → Bool) :
      (place (upperEmb n) A : Matrix _ _ ℂ) (Fin.append c d) (Fin.append u₁ v₁) =
        if d = v₁ then (A : Matrix _ _ ℂ) c u₁ else 0 := by
    simpa [upperEmb, leftEmb] using place_leftEmb_apply A (Fin.append c d) (Fin.append u₁ v₁)
  have hlo (c : Fin (n + 3) → Bool) (d : Fin (n + 4) → Bool) :
      (place (lowerEmb n) B : Matrix _ _ ℂ) (Fin.append u₂ v₂) (Fin.append c d) =
        if c = u₂ then (B : Matrix _ _ ℂ) v₂ d else 0 := by
    rw [place_apply]
    have hiff : (∀ j : Fin ((n + 3) + (n + 4)), (¬∃ i : Fin (n + 4), lowerEmb n i = j) →
        Fin.append u₂ v₂ j = Fin.append c d j) ↔ c = u₂ := ⟨fun h => funext fun i => by
        simpa using (h (Fin.castAdd (n + 4) i) fun ⟨k, hk⟩ => by
          have := congrArg Fin.val hk; simp [lowerEmb] at this; omega).symm,
      fun h j hj => Fin.addCases (fun a _ => by simp [h]) (fun b hj => absurd ⟨b, rfl⟩ hj) j hj⟩
    rw [if_congr hiff rfl rfl]
    have hcomp (u : Fin (n + 3) → Bool) (v : Fin (n + 4) → Bool) :
        Fin.append u v ∘ lowerEmb n = v := funext fun j => Fin.append_right u v j
    rw [hcomp, hcomp]
  simp_rw [hup, hlo]
  rw [Finset.sum_eq_single u₂ (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [hc]) (by simp)]
  rw [Finset.sum_eq_single v₁ (fun d _ hd => by simp [hd]) (by simp)]; simp [mul_comm]

/-- When `φ` is NOT balanced, the repaired reduction circuit generates **both** superposition
and non-affine measurement correlation (`sections_lower_bounds.tex:77-96`). -/
theorem repairedSemanticCircuit_promise_no_of_not_balanced {φ : (Fin n → Bool) → Bool}
    (hunbal : ¬ IsBalancedPred φ) :
    CircuitGeneratesSuperposition (repairedSemanticCircuit φ) ∧
      CircuitGeneratesNonAffineCorrelation (repairedSemanticCircuit φ) := by
  have hβ4 : djBeta φ ^ 4 ≠ 0 := pow_ne_zero 4 (mt (djBeta_eq_zero_iff φ).mp hunbal)
  have hsup := supCommutator_amplitudes φ; have hna := naCommutator_action φ
  constructor
  · let x_in : Fin ((n + 3) + (n + 4)) → Bool := Fin.append (Fin.append (allOnes n)
        ![false, false, false]) (Fin.append (allOnes n) ![false, false, false, false])
    let y₁ : Fin ((n + 3) + (n + 4)) → Bool := Fin.append (Fin.append (allOnes n)
        ![false, false, true]) (Fin.append (allOnes n) ![false, false, false, false])
    let y₂ : Fin ((n + 3) + (n + 4)) → Bool := Fin.append (Fin.append (allOnes n)
        ![true, false, false]) (Fin.append (allOnes n) ![false, false, false, false])
    refine ⟨x_in, ?_⟩
    have hna00 : (commutatorGadgetGate φ naGateG naGateK : Matrix _ _ ℂ)
        (Fin.append (allOnes n) ![false, false, false, false])
        (Fin.append (allOnes n) ![false, false, false, false]) = 1 := by
      simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using congrArg
        (fun v : Qubits (n + 4) => v.ofLp (Fin.append (allOnes n) ![false, false, false, false]))
        (hna.1 false false rfl)
    have hy1 : ((repairedSemanticCircuit φ).run x_in).ofLp y₁ ≠ 0 := by
      rw [Circuit.run, Circuit.eval_ket_apply, repairedSemanticCircuit, matrix_two_blocks, hna00,
        mul_one, show (commutatorGadgetGate φ supGateG supGateK : Matrix _ _ ℂ)
          (Fin.append (allOnes n) ![false, false, true])
          (Fin.append (allOnes n) ![false, false, false]) = (1 / 2 : ℂ) * djBeta φ ^ 4 by
            simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hsup.1]
      exact mul_ne_zero (by norm_num) hβ4
    have hy2 : ((repairedSemanticCircuit φ).run x_in).ofLp y₂ ≠ 0 := by
      rw [Circuit.run, Circuit.eval_ket_apply, repairedSemanticCircuit, matrix_two_blocks, hna00,
        mul_one, show (commutatorGadgetGate φ supGateG supGateK : Matrix _ _ ℂ)
          (Fin.append (allOnes n) ![true, false, false])
          (Fin.append (allOnes n) ![false, false, false]) = (1 / 2 : ℂ) * djBeta φ ^ 4 by
            simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hsup.2.1]
      exact mul_ne_zero (by norm_num) hβ4
    have hne : y₁ ≠ y₂ := fun h => by
      have := congrFun h (Fin.castAdd (n + 4) (Fin.natAdd n 0)); simp [y₁, y₂] at this
    have hsub : ({y₁, y₂} : Finset (Fin ((n + 3) + (n + 4)) → Bool)) ⊆
        Finset.univ.filter fun y => ((repairedSemanticCircuit φ).run x_in).ofLp y ≠ 0 :=
      fun y hy => by simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                     rcases hy with rfl | rfl <;> simp [hy1, hy2]
    rw [isSuperpositionState_iff, ← Finset.card_pair hne]; exact Finset.card_le_card hsub
  · -- (Non-affine correlation): run on `|1^n, 0, 0, 0, 1^n, +, +, 0, 0⟩`.
    let s : Fin ((n + 3) + (n + 4)) → Fin 3 :=
      Fin.append (Fin.append (fun _ : Fin n => (1 : Fin 3)) ![0, 0, 0])
        (Fin.append (fun _ : Fin n => (1 : Fin 3)) ![2, 2, 0, 0])
    refine ⟨s, fun haff => ?_⟩
    -- Compute the amplitude of `C.eval (cliffordProductVec s)` at any `(u, v)`.
    have hvec : cliffordProductVec s =
        ∑ a : Bool, ∑ b : Bool, (1 / 2 : ℂ) •
          ket (Fin.append (Fin.append (allOnes n) ![false, false, false])
            (Fin.append (allOnes n) ![a, b, false, false])) := by
      have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      ext z
      simp only [cliffordProductVec_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ket_apply]
      let u1 : Fin n → Bool := fun i => z (Fin.castAdd (n + 4) (Fin.castAdd 3 i))
      let u2 : Fin 3 → Bool := fun j => z (Fin.castAdd (n + 4) (Fin.natAdd n j))
      let v1 : Fin n → Bool := fun i => z (Fin.natAdd (n + 3) (Fin.castAdd 4 i))
      let v2 : Fin 4 → Bool := fun j => z (Fin.natAdd (n + 3) (Fin.natAdd n j))
      have hz : z = Fin.append (Fin.append u1 u2) (Fin.append v1 v2) := funext fun i =>
        Fin.addCases (fun i1 => Fin.addCases (fun _ => by simp [u1]) (fun _ => by simp [u2]) i1)
          (fun i2 => Fin.addCases (fun _ => by simp [v1]) (fun _ => by simp [v2]) i2) i
      rw [hz, Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_add]
      simp only [s, Fin.append_left, Fin.append_right, Fin.prod_univ_three, Fin.prod_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      have heq_ab (a b : Bool) :
          (Fin.append (Fin.append u1 u2) (Fin.append v1 v2) =
            Fin.append (Fin.append (allOnes n) ![false, false, false])
              (Fin.append (allOnes n) ![a, b, false, false])) ↔
          u1 = allOnes n ∧ u2 = ![false, false, false] ∧ v1 = allOnes n ∧
            v2 0 = a ∧ v2 1 = b ∧ v2 2 = false ∧ v2 3 = false := by
        rw [← (ctrlSplitEquiv (n + 3) (n + 4)).injective.eq_iff, Prod.ext_iff]
        simp only [ctrlSplitEquiv_apply, Fin.append_left, Fin.append_right]
        rw [← (ctrlSplitEquiv n 3).injective.eq_iff, Prod.ext_iff,
          ← (ctrlSplitEquiv n 4).injective.eq_iff, Prod.ext_iff]
        simp only [ctrlSplitEquiv_apply, Fin.append_left, Fin.append_right, fin4_eq_iff]
        tauto
      simp only [Fintype.sum_bool, heq_ab]
      have hprod_ones (w : Fin n → Bool) :
          (∏ i : Fin n, if w i = true then (1 : ℂ) else 0) = if w = allOnes n then 1 else 0 := by
        by_cases hw : w = allOnes n
        · subst hw; simp [allOnes]
        · simp only [hw, ↓reduceIte]
          obtain ⟨i, hi⟩ : ∃ i, w i ≠ true := by
            by_contra hall; push Not at hall; exact hw (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hprod_ones u1, hprod_ones v1]; simp only [fin3_eq_iff]
      by_cases hu1 : u1 = allOnes n <;> by_cases hv1 : v1 = allOnes n <;>
        cases u2 0 <;> cases u2 1 <;> cases u2 2 <;>
        cases v2 0 <;> cases v2 1 <;> cases v2 2 <;> cases v2 3 <;> simp [hu1, hv1, hsq]
    let u₀ : Fin (n + 3) → Bool := Fin.append (allOnes n) ![false, false, true]
    have hamp (v : Fin (n + 4) → Bool) :
        ((repairedSemanticCircuit φ).eval (cliffordProductVec s)).ofLp (Fin.append u₀ v) =
          (1 / 4 : ℂ) * djBeta φ ^ 4 * ∑ a : Bool, ∑ b : Bool,
            (commutatorGadgetGate φ naGateG naGateK).1 v
              (Fin.append (allOnes n) ![a, b, false, false]) := by
      rw [hvec, map_sum]
      simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Circuit.eval_ket_apply, repairedSemanticCircuit,
        matrix_two_blocks]
      have h1 : (commutatorGadgetGate φ supGateG supGateK).1 u₀
          (Fin.append (allOnes n) ![false, false, false]) = (1 / 2 : ℂ) * djBeta φ ^ 4 := by
        simpa [u₀, unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hsup.1
      simp_rw [h1]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    let y₁ := Fin.append u₀ (Fin.append (allOnes n) ![true, true, false, true])
    let y₂ := Fin.append u₀ (Fin.append (allOnes n) ![true, false, false, false])
    let y₃ := Fin.append u₀ (Fin.append (allOnes n) ![false, true, false, false])
    let y₀ := Fin.append u₀ (Fin.append (allOnes n) ![false, false, false, true])
    have hxor : (fun i => y₁ i ^^ y₂ i ^^ y₃ i) = y₀ := funext fun i =>
      Fin.addCases (fun _ => by simp [y₁, y₂, y₃, y₀])
        (fun b => Fin.addCases (fun _ => by simp [y₁, y₂, y₃, y₀])
          (fun d => by fin_cases d <;> simp [y₁, y₂, y₃, y₀]) b) i
    have hzero_ab (a b a' b' c' d' : Bool) (hne : a ≠ a' ∨ b ≠ b') :
        (commutatorGadgetGate φ naGateG naGateK).1
          (Fin.append (allOnes n) ![a', b', c', d'])
          (Fin.append (allOnes n) ![a, b, false, false]) = 0 := by
      by_contra hnz
      have hpres := hna.2.2 a b (Fin.append (allOnes n) ![a', b', c', d'])
        (by simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hnz)
      simp only [Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one] at hpres
      rcases hne with h | h
      · exact h hpres.1.symm
      · exact h hpres.2.symm
    have hy₁_mem : ((repairedSemanticCircuit φ).eval (cliffordProductVec s)).ofLp y₁ ≠ 0 := by
      rw [hamp]; simp only [Fintype.sum_bool,
        hzero_ab false false true true false true (Or.inl Bool.false_ne_true),
        hzero_ab false true true true false true (Or.inl Bool.false_ne_true),
        hzero_ab true false true true false true (Or.inr Bool.false_ne_true), add_zero]
      rw [show (commutatorGadgetGate φ naGateG naGateK).1
          (Fin.append (allOnes n) ![true, true, false, true])
          (Fin.append (allOnes n) ![true, true, false, false]) = djBeta φ ^ 4 by
        simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hna.2.1]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hβ4) hβ4
    have hy₂_mem : ((repairedSemanticCircuit φ).eval (cliffordProductVec s)).ofLp y₂ ≠ 0 := by
      rw [hamp]; simp only [Fintype.sum_bool,
        hzero_ab false false true false false false (Or.inl Bool.false_ne_true),
        hzero_ab false true true false false false (Or.inl Bool.false_ne_true),
        hzero_ab true true true false false false (Or.inr Bool.false_ne_true.symm),
        add_zero, zero_add]
      rw [show (commutatorGadgetGate φ naGateG naGateK).1
          (Fin.append (allOnes n) ![true, false, false, false])
          (Fin.append (allOnes n) ![true, false, false, false]) = 1 by
        simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using
          congrArg (fun v : Qubits (n + 4) =>
            v.ofLp (Fin.append (allOnes n) ![true, false, false, false])) (hna.1 true false rfl),
        mul_one]
      exact mul_ne_zero (by norm_num) hβ4
    have hy₃_mem : ((repairedSemanticCircuit φ).eval (cliffordProductVec s)).ofLp y₃ ≠ 0 := by
      rw [hamp]; simp only [Fintype.sum_bool,
        hzero_ab false false false true false false (Or.inr Bool.false_ne_true),
        hzero_ab true false false true false false (Or.inl Bool.false_ne_true.symm),
        hzero_ab true true false true false false (Or.inl Bool.false_ne_true.symm),
        add_zero, zero_add]
      rw [show (commutatorGadgetGate φ naGateG naGateK).1
          (Fin.append (allOnes n) ![false, true, false, false])
          (Fin.append (allOnes n) ![false, true, false, false]) = 1 by
        simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using
          congrArg (fun v : Qubits (n + 4) =>
            v.ofLp (Fin.append (allOnes n) ![false, true, false, false])) (hna.1 false true rfl),
        mul_one]
      exact mul_ne_zero (by norm_num) hβ4
    have hy₀_zero : ((repairedSemanticCircuit φ).eval (cliffordProductVec s)).ofLp y₀ = 0 := by
      rw [hamp]; simp only [Fintype.sum_bool,
        hzero_ab false true false false false true (Or.inr Bool.false_ne_true.symm),
        hzero_ab true false false false false true (Or.inl Bool.false_ne_true.symm),
        hzero_ab true true false false false true (Or.inl Bool.false_ne_true.symm),
        add_zero, zero_add]
      have hne : Fin.append (allOnes n) ![false, false, false, true] ≠
          Fin.append (allOnes n) ![false, false, false, false] := fun heq => by
        have := congrFun heq (Fin.natAdd n 3); simp at this
      rw [show (commutatorGadgetGate φ naGateG naGateK).1
          (Fin.append (allOnes n) ![false, false, false, true])
          (Fin.append (allOnes n) ![false, false, false, false]) = 0 by
        simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, hne] using
          congrArg (fun v : Qubits (n + 4) =>
            v.ofLp (Fin.append (allOnes n) ![false, false, false, true])) (hna.1 false false rfl),
        mul_zero]
    have hy₀_mem := haff.2 y₁ hy₁_mem y₂ hy₂_mem y₃ hy₃_mem
    rw [hxor] at hy₀_mem; exact hy₀_mem hy₀_zero
theorem djGate_eq (φ : (Fin n → Bool) → Bool) :
    djGate φ = hadamardNGate n * phaseOracleGate φ * hadamardNGate n := by unfold djGate; rfl
theorem djGadgetGate_eq (φ : (Fin n → Bool) → Bool) (G : Gate m) :
    djGadgetGate φ G = place (leftEmb n m) (djGate φ) * multiControlled n G *
      place (leftEmb n m) (djGate φ) := by unfold djGadgetGate; rfl
theorem commutatorGadgetGate_eq (φ : (Fin n → Bool) → Bool) (G K : Gate m) :
    commutatorGadgetGate φ G K = djGadgetGate φ G * multiControlled n K *
      djGadgetGate φ G * multiControlled n K := by unfold commutatorGadgetGate; rfl
theorem supGateG_eq : supGateG = place ⟨![0], fun a b _ => Subsingleton.elim a b⟩ Gate.hadamard *
    place ⟨![0, 1], fun a b h => by fin_cases a <;> fin_cases b <;> simp_all⟩ Gate.cnot *
    place ⟨![0], fun a b _ => Subsingleton.elim a b⟩ Gate.hadamard := by unfold supGateG; rfl
theorem supGateK_eq : supGateK =
    place ⟨![1, 2], fun a b h => by fin_cases a <;> fin_cases b <;> simp_all⟩ Gate.cnot := by
  unfold supGateK; rfl
theorem naGateG_eq : naGateG =
    place ⟨![0, 1, 2], fun a b h => by fin_cases a <;> fin_cases b <;> simp_all⟩ Gate.toffoli := by
  unfold naGateG; rfl
theorem naGateK_eq : naGateK =
    place ⟨![2, 3], fun a b h => by fin_cases a <;> fin_cases b <;> simp_all⟩ Gate.cnot := by
  unfold naGateK; rfl
theorem repairedSemanticCircuit_matrix_eq (φ : (Fin n → Bool) → Bool) :
    (repairedSemanticCircuit φ).matrix =
      place (lowerEmb n) (commutatorGadgetGate φ naGateG naGateK) *
        place (upperEmb n) (commutatorGadgetGate φ supGateG supGateK) := by
  simp [repairedSemanticCircuit, Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.matrix]
end Papers.arxiv_2510_16420
