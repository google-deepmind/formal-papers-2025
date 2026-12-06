module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amik Raj Behera, Nutan Limaye, Varun
   Ramanathan, and Srikanth Srinivasan, "New Bounds for the Ideal Proof System in Positive
   Characteristic", lipics-icalp-2025-22, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2025.22.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2025_22.ConstantDepthLowerBound
public import Papers.lipics_icalp_2025_22.GF2Counterexamples
public import Papers.lipics_icalp_2025_22.MultilinearFormulaDepth
public import Papers.lipics_icalp_2025_22.SymmetricUpperBounds
public import Papers.lipics_icalp_2025_22.UpperBounds
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum

/-!
# Joint Non-Vacuity Witnesses

Unconditional, non-degenerate witnesses on concrete intended-domain objects (finite fields of
positive characteristic, non-trivial multi-variable polynomial systems, concrete `IPS_{LIN}` /
`IPS_{LIN'}` refutations, balanced words, ROABPs, and multilinear formulas) verifying that the
hypotheses of every headline theorem and every source-note counterexample are jointly inhabited.
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Logic.PL.Algebraic

/-- Concrete finite-field extension `GF(16) ⊂ GF(256)` (`p = 2, k = 4`) jointly inhabiting the
standing hypotheses of Theorems 3, 4, and 5 (`p = 2`, `k = 4`, `n = 2`, `p^k = 16 ≥ 2^(2*2)`). -/
theorem witness_finiteField_extension_char2 :
    ∃ (F F' : Type) (_ : Field F) (_ : Field F') (_ : Fintype F) (_ : Fintype F')
      (_ : Algebra F F') (β : F'),
      Fintype.card F = 2 ^ 4 ∧ Fintype.card F' = 2 ^ 8 ∧
      β ∉ Set.range (algebraMap F F') := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F, F', hF, hF', hFinF, hFinF', hAlg, hcardF, hcardF'⟩ :=
    exists_finiteField_extension 2 (k := 4) (by norm_num)
  let := hF; let := hF'; let := hFinF; let := hFinF'; let := hAlg
  obtain ⟨β, hβ⟩ := exists_notMem_range_of_card_lt (F := F) (F' := F') (by omega)
  exact ⟨F, F', hF, hF', hFinF, hFinF', hAlg, β, hcardF, hcardF', hβ⟩

/-- Non-degenerate concrete `IsIPSLinRefutation`, `IsIPSLinPrimeRefutation`, and
`IsMultilinearIPSLinPrimeRefutation` witness on `n = 2` variables over `GaloisField 2 2` (via
Frobenius refutation of `x₀ + x₁ - β` with `β ∈ GF(4) \ GF(2)`). -/
theorem witness_ips_refutations_char2 :
    ∃ (β : GaloisField 2 2),
      β ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)) ∧
      HasNoBoolSolution ![(X 0 + X 1 - MvPolynomial.C β :
        MvPolynomial (Fin 2) (GaloisField 2 2))] ∧
      ∃ C : MvPolynomial (Fin (2 + 1 + 2)) (GaloisField 2 2),
        IsMultilinearIPSLinPrimeRefutation
          ![(X 0 + X 1 - MvPolynomial.C β : MvPolynomial (Fin 2) (GaloisField 2 2))]
          C := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := Fintype.ofFinite (GaloisField 2 2)
  have hcard1 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hcard2 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]; norm_num
  obtain ⟨β, hβ⟩ := exists_notMem_range_of_card_lt (F := ZMod 2) (F' := GaloisField 2 2) (by omega)
  let f : MvPolynomial (Fin 2) (GaloisField 2 2) := X 0 + X 1 - MvPolynomial.C β
  have hno : HasNoBoolSolution ![f] := by
    have hmap : f = MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 2))
        (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 2)) - MvPolynomial.C β := by
      simp [f]
    rw [hmap]
    exact hasNoBoolSolution_sub_of_notMem_range _ hβ
  have hfnz : ∀ a : Fin 2 → Bool, MvPolynomial.eval (bitPoint a) f ≠ 0 := fun a => by
    obtain ⟨j, hj⟩ := hno a; fin_cases j; exact hj
  -- Explicit multilinear reciprocal `A` and Boolean-ideal multipliers `B` on `n = 2`.
  let c₀ : GaloisField 2 2 := (-β)⁻¹
  let c₁ : GaloisField 2 2 := (1 - β)⁻¹ - c₀
  let c₂ : GaloisField 2 2 := (1 - β)⁻¹ - c₀
  let c₃ : GaloisField 2 2 := (2 - β)⁻¹ - c₀ - c₁ - c₂
  let A : MvPolynomial (Fin 2) (GaloisField 2 2) :=
    C c₀ + C c₁ * X 0 + C c₂ * X 1 + C c₃ * X 0 * X 1
  let B : Fin 2 → MvPolynomial (Fin 2) (GaloisField 2 2) :=
    ![C c₁ + C c₃ * X 1, C c₂ + C c₃ * X 0]
  have hml4 : ∀ (d₀ d₁ d₂ d₃ : GaloisField 2 2),
      IsMultilinear (C d₀ + C d₁ * X (0 : Fin 2) + C d₂ * X 1 + C d₃ * X 0 * X 1) := by
    intro d₀ d₁ d₂ d₃ v
    have h1 := degreeOf_add_le v (C d₀ + C d₁ * X 0 + C d₂ * X 1) (C d₃ * X 0 * X 1)
    have h2 := degreeOf_add_le v (C d₀ + C d₁ * X 0) (C d₂ * X 1)
    have h3 := degreeOf_add_le v (C d₀) (C d₁ * X 0)
    have hm1 := degreeOf_mul_le v (C d₁) (X 0)
    have hm2 := degreeOf_mul_le v (C d₂) (X 1)
    have hm3 := degreeOf_mul_le v (C d₃ * X 0) (X 1)
    have hm4 := degreeOf_mul_le v (C d₃) (X 0)
    fin_cases v <;> simp [degreeOf_X] at h1 h2 h3 hm1 hm2 hm3 hm4 ⊢ <;> omega
  have hAml : IsMultilinear A := hml4 c₀ c₁ c₂ c₃
  have hR_form : (A * f - 1) - (B 0 * boolAxiom 0 + B 1 * boolAxiom 1) =
      C (-c₀ * β - 1) + C (c₀ + c₁ - c₁ * β) * X 0 + C (c₀ + c₂ - c₂ * β) * X 1 +
        C (c₁ + c₂ + 2 * c₃ - c₃ * β) * X 0 * X 1 := by
    simp only [A, B, f, boolAxiom, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_sub,
      map_add, map_mul, map_neg, map_ofNat]
    ring
  have hB : A * f - 1 = ∑ i : Fin 2, B i * boolAxiom i := by
    rw [Fin.sum_univ_two, ← sub_eq_zero]
    refine eq_of_isMultilinear_of_eval_bitPoint_eq (hR_form ▸ hml4 _ _ _ _)
      (fun _ => by simp) (fun a => ?_)
    have hnz := hfnz a
    simp only [map_sub, map_add, map_mul, map_one, eval_boolAxiom, mul_zero, add_zero, sub_zero,
      map_zero]
    have hAf : MvPolynomial.eval (bitPoint a) A * MvPolynomial.eval (bitPoint a) f = 1 := by
      cases h0 : a 0 <;> cases h1 : a 1
      · have hfeq : MvPolynomial.eval (bitPoint a) f = -β := by
          simp [f, bitPoint, bitVal, h0, h1]
        have hAeq : MvPolynomial.eval (bitPoint a) A = (-β)⁻¹ := by
          simp [A, c₀, bitPoint, bitVal, h0, h1]
        rw [hAeq, hfeq, inv_mul_cancel₀ (hfeq ▸ hnz)]
      · have hfeq : MvPolynomial.eval (bitPoint a) f = 1 - β := by
          simp [f, bitPoint, bitVal, h0, h1]
        have hAeq : MvPolynomial.eval (bitPoint a) A = (1 - β)⁻¹ := by
          simp [A, c₂, bitPoint, bitVal, h0, h1]
        rw [hAeq, hfeq, inv_mul_cancel₀ (hfeq ▸ hnz)]
      · have hfeq : MvPolynomial.eval (bitPoint a) f = 1 - β := by
          simp [f, bitPoint, bitVal, h0, h1]
        have hAeq : MvPolynomial.eval (bitPoint a) A = (1 - β)⁻¹ := by
          simp [A, c₁, bitPoint, bitVal, h0, h1]
        rw [hAeq, hfeq, inv_mul_cancel₀ (hfeq ▸ hnz)]
      · have hfeq : MvPolynomial.eval (bitPoint a) f = 2 - β := by
          simp [f, bitPoint, bitVal, h0, h1]; ring
        have hAeq : MvPolynomial.eval (bitPoint a) A = (2 - β)⁻¹ := by
          simp [A, c₃, bitPoint, bitVal, h0, h1]
        rw [hAeq, hfeq, inv_mul_cancel₀ (hfeq ▸ hnz)]
    rw [hAf, sub_self]
  have hcert : (∑ j : Fin 1, (fun _ => A) j * (![f]) j) +
      ∑ i : Fin 2, (-B i) * boolAxiom i = 1 := by
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, neg_mul, Finset.sum_neg_distrib]
    rw [← hB]; ring
  let C := (∑ j : Fin 1, rename (xVar 2 1) ((fun _ => A) j) * X (yVar 2 1 j)) +
      ∑ i : Fin 2, rename (xVar 2 1) (-B i) * X (zVar 2 1 i)
  have hLin : IsIPSLinRefutation ![f] C :=
    isIPSLinRefutation_of_sum_eq_one (fun _ => A) (fun i => -B i) hcert
  have hZ0 : aeval (ipsSetZZero 2 1 (GaloisField 2 2)) C =
      rename (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin (2 + 1))) A * X ⟨2, by omega⟩ := by
    simp only [C, Fin.sum_univ_one, map_add, map_sum, map_mul, aeval_X,
      ipsSetZZero_yVar, ipsSetZZero_zVar, mul_zero, Finset.sum_const_zero, add_zero]
    congr 1
    rw [aeval_rename]
    have hcomp : ipsSetZZero 2 1 (GaloisField 2 2) ∘ xVar 2 1 =
        fun i : Fin 2 => X ⟨i.1, by omega⟩ := by
      funext i; simp
    rw [hcomp]
    exact (DFunLike.congr_fun (MvPolynomial.rename_eq_aeval _) A).symm
  refine ⟨β, hβ, hno, C, hLin.isIPSLinPrimeRefutation, ?_⟩
  rw [hZ0]
  intro v
  refine (degreeOf_mul_le _ _ _).trans ?_
  by_cases hv : v = ⟨2, by omega⟩
  · subst hv
    have h1 : (rename (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin (2 + 1))) A).degreeOf
        ⟨2, by omega⟩ = 0 := by
      refine Nat.eq_zero_of_le_zero ?_
      rw [degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      by_contra hpos
      have hmem : (⟨2, by omega⟩ : Fin (2 + 1)) ∈
          (rename (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin (2 + 1))) A).vars :=
        (MvPolynomial.mem_vars_iff_mem_support _).2 ⟨m, hm, Finsupp.mem_support_iff.2 (by omega)⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ _ hmem)
      have := congrArg Fin.val hi; dsimp at this; omega
    rw [h1, zero_add, degreeOf_X]
    simp
  · simp only [degreeOf_X, hv, ↓reduceIte, add_zero]
    have hinj : Function.Injective (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin (2 + 1))) :=
      fun i j h => Fin.ext (by simpa using congrArg Fin.val h)
    have hv2 : v.1 < 2 := by
      have := v.2
      have hne : v.1 ≠ 2 := fun h => hv (Fin.ext h)
      omega
    have hEq : v = (⟨(⟨v.1, hv2⟩ : Fin 2).1, by omega⟩ : Fin (2 + 1)) := by ext; rfl
    rw [hEq, degreeOf_rename_of_injective hinj]
    exact hAml ⟨v.1, hv2⟩

/-- Non-degenerate witness that `balancedWord 2 2` satisfies `IsBalancedWord` with positive-weight
and negative-weight entries, confirming non-vacuity of Lemmas 22–23. -/
theorem witness_balancedWord_nondegenerate :
    IsBalancedWord (balancedWord 2 2) ∧
    (∀ i, balancedWord 2 2 i ≠ 0) ∧
    ∃ i j, 0 < balancedWord 2 2 i ∧ balancedWord 2 2 j < 0 := by
  have h1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < √2 := by positivity
  have hfl : ⌊((2 : ℕ) : ℝ) / √2⌋ = 1 := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hpos]; push_cast; linarith
    · rw [div_lt_iff₀ hpos]; push_cast; linarith
  have hfl2 : ⌊(√2 : ℝ)⌋ = 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have hlen : 2 ≤ balancedLength 2 2 := (balancedLength_bounds 2 2).1
  refine ⟨(isBalancedWord_balancedWord (d := 2) (by norm_num)).1, fun i => ?_, ?_⟩
  · rcases sqrtTwoWord_eq_or 2 i with h | h <;> rw [balancedWord_apply, h]
    · rw [hfl]; decide
    · decide
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_⟩
    · simp [balancedWord_apply, sqrtTwoWord, greedyWord, greedyPrefix, hfl2]
    · simp [balancedWord_apply, sqrtTwoWord, greedyWord, greedyPrefix, hfl2]

/-- Non-degenerate witness that `IsMultilinearFormula` and `IsFixedOrderROABP` are inhabited on
non-trivial `n = 2` polynomials (`X 0 * X 1`). -/
theorem witness_multilinearFormula_and_roabp :
    (∃ Φ : SPFormula (ZMod 3) 2, IsMultilinearFormula Φ ∧ Φ.polynomial = X 0 * X 1) ∧
    (∃ w : ℕ, 0 < w ∧
      IsFixedOrderROABP ([0, 1] : List (Fin 2)) w (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 3))) := by
  constructor
  · let Φ : SPFormula (ZMod 3) 2 := SPFormula.mul fun i : Fin 2 => .input i
    refine ⟨Φ, .gate (.mul 2) (fun i => .input i) (fun i => .input i) ?_, ?_⟩
    · intro v
      have hpoly : SPFormula.polynomial Φ = X 0 * X 1 := by
        simp [Φ, SPFormula.polynomial_mul, Fin.prod_univ_two]
      change (SPFormula.polynomial Φ).degreeOf v ≤ 1
      rw [hpoly]
      fin_cases v <;>
        exact (degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X])
    · simp [Φ, SPFormula.polynomial_mul, Fin.prod_univ_two]
  · refine ⟨1, by norm_num, by decide, fun _ => Matrix.of fun _ _ => Polynomial.X, 0, 0, ?_⟩
    simp [roabpProd, Matrix.mul_apply]

end Papers.lipics_icalp_2025_22
