module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Quantum dual extended
   Hamming code immune to collective coherent errors", arXiv:2503.05249 (v5),
   https://arxiv.org/abs/2503.05249v5, DOI: https://doi.org/10.1103/qzd2-b2mx. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05249.DualExtendedHammingDistance

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Smallest Instance `[[8, 1, 3]]`: Stabilizers, Logical Basis, and Concatenated States

Formalization of the smallest `[[8, 1, 3]]` dual extended Hamming code (`r = 2`) in
Section III.A of `arXiv:2503.05249v5`:
1. `code813 := dualCode 2` (`[[8, 1, 3]]`) with stabilizer order `128`, codespace dimension `2`,
   code distance `3`, and exact collective-coherent immunity.
2. Exact generator equalities matching Eqs. (8a)-(8g) (`ZZXXIIXX`, `XXZZXXII`, `XZXZXIXI`,
   `-ZIIIZIII`, `-IZIIIZII`, `-IIZIIIZI`, `-IIIZIIIZ`).
3. Logical Pauli operators `logX813 = IZZYIIIX` and `logZ813 = ZZZZIIII` (Eqs. (9a)-(9b))
   forming a valid `IsLogicalPauliBasis` for `code813`.
4. Explicit outer states `outerZeroState`, `outerOneState`, `outerState`, transversal CNOT
   operator `cnotOp`, concatenated encoded states `encodedLogicalZero`, `encodedLogicalOne`,
   and `encodedLogicalState` (Eq. (10)).

## Source correspondence

- `arxiv.tex`, Section III.A (`Smallest example`, Eqs. (8)-(10),
  lines 313-358) (formalized for `arXiv:2503.05249v5`).

## Formalization Notes

- Section III.A (line 314) writes `r = 3` for `[[8, 1, 3]]`; the actual parameter is `r = 2`
  (`N = 2^{r+1} = 8`), matching lines 348-357 and Eq. (10).
-/

public section

namespace Papers.arxiv_2503_05249

open Finset QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Definition, Parameters, CC Immunity, and Eqs. (8a)-(8g) Generators -/

section Code813Generators

/-- The smallest dual extended Hamming code `[[8, 1, 3]]`, given by `dualCode 2`. -/
@[nolint defsWithUnderscore]
noncomputable def code813 : PauliStabilizerCode 8 := dualCode 2 (by decide)

/-- Definitional expansion of `code813`. -/
theorem code813_def : code813 = dualCode 2 (by decide) := by rfl

/-- Exact parameters of `code813`: `|S| = 128`, `dim codespace = 2`, and `D = 3`. -/
theorem code813_parameters :
    Nat.card code813.stabilizer = 128 ∧ Module.finrank ℂ code813.codespace = 2 ∧
      code813.codeDistanceENat = 3 ∧ code813.codeDistance = 3 := by
  have h1 := dualCode_stabilizer_card 2 (by decide)
  have h2 := dualCode_finrank 2 (by decide)
  have h3 := dualCode_dist_eq_three 2 (by decide)
  norm_num at h1 h2
  exact ⟨h1, h2, h3.1, h3.2⟩

/-- Every codeword of `code813` lies in the half-filling CE subspace `ceSubspace 8 4`. -/
theorem code813_codespace_le_ceSubspace : code813.codespace ≤ ceSubspace 8 4 :=
  dualCode_codespace_le_ceSubspace 2 (by decide)

/-- Collective-coherent evolution fixes every codeword of `code813`. -/
theorem code813_cc_immune (halfHbar dt : ℝ) {ψ : QubitSpace 8} (hψ : ψ ∈ code813.codespace) :
    diagPhaseUnitary dt (intrinsicEnergy 8 halfHbar) ψ = ψ :=
  dualCode_cc_immune 2 (by decide) halfHbar dt hψ

/-- `ccChannel 8 halfHbar dt` fixes every normalized pure codeword density matrix of `code813`. -/
theorem code813_ccChannel_fixed (halfHbar dt : ℝ) {ψ : QubitSpace 8}
    (hnorm : IsNormalizedState ψ) (hψ : ψ ∈ code813.codespace) :
    ccChannel 8 halfHbar dt (CStarMatrix.pureState ψ.ofLp) = CStarMatrix.pureState ψ.ofLp :=
  dualCode_ccChannel_fixed 2 (by decide) halfHbar dt hnorm hψ

/-- Composite CC + weight-`≤ 1` Pauli span containment on `code813.codespace`. -/
theorem code813_cc_comp_pauli_mem_span (halfHbar dt : ℝ) (k : ZMod 4) {x z : Fin 8 → Bool}
    (hw : pauliWeight x z ≤ 1) {ψ : QubitSpace 8} (hψ : ψ ∈ code813.codespace) :
    ∃ m : Fin 8,
      diagPhaseUnitary dt (intrinsicEnergy 8 halfHbar) (Matrix.toEuclideanLin (pauliNMat k x z) ψ) ∈
        Submodule.span ℂ ({ψ, pauliXOp m ψ, pauliYOp m ψ, pauliZOp m ψ} : Set (QubitSpace 8)) :=
  dualCode_cc_comp_pauli_mem_span 2 (by decide) halfHbar dt k hw hψ

private lemma halfIdxEquiv_symm_two (p : Fin 8) :
    (halfIdxEquiv 2).symm p =
      if h : p.1 < 4 then Sum.inl ⟨p.1, h⟩ else Sum.inr ⟨p.1 - 4, by omega⟩ := by
  apply (halfIdxEquiv 2).injective; rw [(halfIdxEquiv 2).apply_symm_apply]
  split_ifs with h
  · exact Fin.ext (halfIdxEquiv_inl_val 2 ⟨p.1, h⟩).symm
  · exact Fin.ext (by rw [halfIdxEquiv_inr_val]; change p.1 = p.1 - 4 + 2 ^ 2; omega)

private lemma dualGenOuter_two_eq (i : Fin 3) (x z : Fin 8 → Bool)
    (hx : ∀ p : Fin 8, dualOuterX 2 i p = x p) (hz : ∀ p : Fin 8, dualOuterZ 2 i p = z p) :
    dualCodeGen 2 (Fin.castAdd 4 i) =
      ⟨pauliNUnitary 0 x z, pauliNUnitary_mem_pauliQubitGroup 0 x z⟩ := by
  change dualCodeGen 2 (Fin.castAdd (2 ^ 2) i) = _
  rw [dualCodeGen_castAdd, dualGenOuter_def]
  exact Subtype.ext (congrArg₂ (pauliNUnitary 0) (funext hx) (funext hz))

private lemma dualGenCDR_two_eq (q : Fin 4) (z : Fin 8 → Bool)
    (hz : ∀ p : Fin 8, dualCDRZ 2 q p = z p) :
    dualCodeGen 2 (Fin.natAdd 3 q) =
      ⟨pauliNUnitary 2 (fun _ ↦ false) z, pauliNUnitary_mem_pauliQubitGroup 2 _ z⟩ := by
  change dualCodeGen 2 (Fin.natAdd (2 + 1) q) = _
  rw [dualCodeGen_natAdd, dualGenCDR_def]
  exact Subtype.ext (congrArg (pauliNUnitary 2 (fun _ ↦ false)) (funext hz))

/-- Eq. (8a): `g₀ = ZZXXIIXX`. -/
theorem dualCodeGen_two_0 :
    dualCodeGen 2 0 =
      ⟨pauliNUnitary 0 ![false, false, true, true, false, false, true, true]
          ![true, true, false, false, false, false, false, false],
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by
  refine dualGenOuter_two_eq 0 _ _ (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [dualOuterX_def, halfIdxEquiv_symm_two]; fin_cases p <;> simp [outerXMask_def]
  · rw [dualOuterZ_def, halfIdxEquiv_symm_two]; fin_cases p <;> simp [outerXMask_def]

/-- Eq. (8b): `g₁ = XXZZXXII`. -/
theorem dualCodeGen_two_1 :
    dualCodeGen 2 1 =
      ⟨pauliNUnitary 0 ![true, true, false, false, true, true, false, false]
          ![false, false, true, true, false, false, false, false],
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by
  refine dualGenOuter_two_eq 1 _ _ (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [dualOuterX_def, halfIdxEquiv_symm_two]; fin_cases p <;> simp [outerXMask_def]
  · rw [dualOuterZ_def, halfIdxEquiv_symm_two]; fin_cases p <;> simp [outerXMask_def]

/-- Eq. (8c): `g₂ = XZXZXIXI`. -/
theorem dualCodeGen_two_2 :
    dualCodeGen 2 2 =
      ⟨pauliNUnitary 0 ![true, false, true, false, true, false, true, false]
          ![false, true, false, true, false, false, false, false],
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by
  refine dualGenOuter_two_eq 2 _ _ (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [dualOuterX_def, halfIdxEquiv_symm_two]; fin_cases p <;> simp [outerXMask_def]
  · rw [dualOuterZ_def, halfIdxEquiv_symm_two]; fin_cases p <;> simp [outerXMask_def]

private lemma dualCDRZ_two_eq (q : Fin 4) (p : Fin 8) :
    dualCDRZ 2 q p = decide (p.1 = q.1 ∨ p.1 = q.1 + 4) := by
  rw [dualCDRZ_def]
  have h1 : (p = halfIdxEquiv 2 (Sum.inl q)) ↔ p.1 = q.1 := by
    rw [Fin.ext_iff, halfIdxEquiv_inl_val]
  have h2 : (p = halfIdxEquiv 2 (Sum.inr q)) ↔ p.1 = q.1 + 4 := by
    rw [Fin.ext_iff, halfIdxEquiv_inr_val]; simp
  simp only [h1, h2]

/-- Eq. (8d): `g₃ = -ZIIIZIII`. -/
theorem dualCodeGen_two_3 :
    dualCodeGen 2 3 =
      ⟨pauliNUnitary 2 (fun _ ↦ false) ![true, false, false, false, true, false, false, false],
        pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ :=
  dualGenCDR_two_eq 0 _ fun p ↦ by rw [dualCDRZ_two_eq]; fin_cases p <;> decide

/-- Eq. (8e): `g₄ = -IZIIIZII`. -/
theorem dualCodeGen_two_4 :
    dualCodeGen 2 4 =
      ⟨pauliNUnitary 2 (fun _ ↦ false) ![false, true, false, false, false, true, false, false],
        pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ :=
  dualGenCDR_two_eq 1 _ fun p ↦ by rw [dualCDRZ_two_eq]; fin_cases p <;> decide

/-- Eq. (8f): `g₅ = -IIZIIIZI`. -/
theorem dualCodeGen_two_5 :
    dualCodeGen 2 5 =
      ⟨pauliNUnitary 2 (fun _ ↦ false) ![false, false, true, false, false, false, true, false],
        pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ :=
  dualGenCDR_two_eq 2 _ fun p ↦ by rw [dualCDRZ_two_eq]; fin_cases p <;> decide

/-- Eq. (8g): `g₆ = -IIIZIIIZ`. -/
theorem dualCodeGen_two_6 :
    dualCodeGen 2 6 =
      ⟨pauliNUnitary 2 (fun _ ↦ false) ![false, false, false, true, false, false, false, true],
        pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ :=
  dualGenCDR_two_eq 3 _ fun p ↦ by rw [dualCDRZ_two_eq]; fin_cases p <;> decide

end Code813Generators

/-! ### 2. Logical Pauli Operators `X̄ = IZZYIIIX`, `Z̄ = ZZZZIIII` (Eqs. (9a)-(9b)) -/

section LogicalOperators813

/-- Logical `X` operator `X̄ = IZZYIIIX` of Eq. (9a). -/
@[nolint defsWithUnderscore]
noncomputable def logX813 : Fin 1 → pauliQubitGroup 8 :=
  fun _ ↦ ⟨pauliNUnitary 0 ![false, false, false, true, false, false, false, true]
      ![false, true, true, true, false, false, false, false],
    pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩

theorem logX813_def (a : Fin 1) :
    logX813 a = ⟨pauliNUnitary 0 ![false, false, false, true, false, false, false, true]
      ![false, true, true, true, false, false, false, false],
      pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by rfl

/-- Logical `Z` operator `Z̄ = ZZZZIIII` of Eq. (9b). -/
@[nolint defsWithUnderscore]
noncomputable def logZ813 : Fin 1 → pauliQubitGroup 8 :=
  fun _ ↦ ⟨pauliNUnitary 0 (fun _ ↦ false) ![true, true, true, true, false, false, false, false],
    pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩

theorem logZ813_def (a : Fin 1) :
    logZ813 a = ⟨pauliNUnitary 0 (fun _ ↦ false)
      ![true, true, true, true, false, false, false, false],
      pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by rfl

private lemma notMem_phaseStabilizer_of_anticommute_normalizer {n : ℕ} (C : PauliStabilizerCode n)
    {k₁ k₂ : ZMod 4} {x₁ z₁ x₂ z₂ : Fin n → Bool}
    (hN : ⟨pauliNUnitary k₂ x₂ z₂, pauliNUnitary_mem_pauliQubitGroup k₂ x₂ z₂⟩ ∈ C.normalizer)
    (hsymp : symplecticInner x₁ z₁ x₂ z₂ = 1) :
    ⟨pauliNUnitary k₁ x₁ z₁, pauliNUnitary_mem_pauliQubitGroup k₁ x₁ z₁⟩ ∉ C.phaseStabilizer := by
  intro hp
  obtain ⟨k₀, s, hs, heq⟩ := (PauliStabilizerCode.mem_phaseStabilizer_iff C _).mp hp
  let u₂ : pauliQubitGroup n :=
    ⟨pauliNUnitary k₂ x₂ z₂, pauliNUnitary_mem_pauliQubitGroup k₂ x₂ z₂⟩
  let pk₀ : pauliQubitGroup n :=
    ⟨pauliNUnitary k₀ (fun _ ↦ false) (fun _ ↦ false),
      pauliNUnitary_mem_pauliQubitGroup k₀ _ _⟩
  have hs_comm : s * u₂ = u₂ * s := (PauliStabilizerCode.mem_normalizer_iff C _).mp hN s hs
  have hk_comm : pk₀ * u₂ = u₂ * pk₀ := Subtype.ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul]
    exact ((commute_pauliNUnitary_iff k₀ k₂ _ _ x₂ z₂).mpr
      (symplecticInner_zero_left x₂ z₂)).eq)
  have hcomm_u : pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₂ x₂ z₂ =
      pauliNUnitary k₂ x₂ z₂ * pauliNUnitary k₁ x₁ z₁ := by
    have hprod : (pk₀ * s) * u₂ = u₂ * (pk₀ * s) := by
      rw [mul_assoc, hs_comm, ← mul_assoc, hk_comm, mul_assoc]
    rw [← heq] at hprod
    simpa [Subgroup.coe_mul, u₂] using congrArg Subtype.val hprod
  have h0 := (commute_pauliNUnitary_iff k₁ k₂ x₁ z₁ x₂ z₂).mp hcomm_u
  rw [hsymp] at h0; exact (by decide : (1 : ZMod 2) ≠ 0) h0

/-- `(logX813, logZ813)` is a valid `IsLogicalPauliBasis` for `code813`. -/
theorem code813_isLogicalPauliBasis : code813.IsLogicalPauliBasis logX813 logZ813 := by
  have hXN : logX813 0 ∈ code813.normalizer := by
    rw [code813_def, dualCode_def, mem_normalizer_ofGenerators_iff]; intro idx
    apply Subtype.ext; rw [Subgroup.coe_mul, Subgroup.coe_mul, logX813_def]
    fin_cases idx <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 7) = 0 from rfl, dualCodeGen_two_0]
      exact ((commute_pauliNUnitary_iff 0 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
    · rw [show (⟨1, by decide⟩ : Fin 7) = 1 from rfl, dualCodeGen_two_1]
      exact ((commute_pauliNUnitary_iff 0 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
    · rw [show (⟨2, by decide⟩ : Fin 7) = 2 from rfl, dualCodeGen_two_2]
      exact ((commute_pauliNUnitary_iff 0 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
    · rw [show (⟨3, by decide⟩ : Fin 7) = 3 from rfl, dualCodeGen_two_3]
      exact ((commute_pauliNUnitary_iff 2 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
    · rw [show (⟨4, by decide⟩ : Fin 7) = 4 from rfl, dualCodeGen_two_4]
      exact ((commute_pauliNUnitary_iff 2 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
    · rw [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl, dualCodeGen_two_5]
      exact ((commute_pauliNUnitary_iff 2 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
    · rw [show (⟨6, by decide⟩ : Fin 7) = 6 from rfl, dualCodeGen_two_6]
      exact ((commute_pauliNUnitary_iff 2 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
  have hZN : logZ813 0 ∈ code813.normalizer := by
    rw [code813_def, dualCode_def, mem_normalizer_ofGenerators_iff]; intro idx
    apply Subtype.ext; rw [Subgroup.coe_mul, Subgroup.coe_mul, logZ813_def]
    fin_cases idx <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 7) = 0 from rfl, dualCodeGen_two_0]
      exact ((commute_pauliNUnitary_iff 0 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
    · rw [show (⟨1, by decide⟩ : Fin 7) = 1 from rfl, dualCodeGen_two_1]
      exact ((commute_pauliNUnitary_iff 0 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
    · rw [show (⟨2, by decide⟩ : Fin 7) = 2 from rfl, dualCodeGen_two_2]
      exact ((commute_pauliNUnitary_iff 0 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
    · rw [show (⟨3, by decide⟩ : Fin 7) = 3 from rfl, dualCodeGen_two_3]
      exact ((commute_pauliNUnitary_iff 2 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
    · rw [show (⟨4, by decide⟩ : Fin 7) = 4 from rfl, dualCodeGen_two_4]
      exact ((commute_pauliNUnitary_iff 2 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
    · rw [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl, dualCodeGen_two_5]
      exact ((commute_pauliNUnitary_iff 2 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
    · rw [show (⟨6, by decide⟩ : Fin 7) = 6 from rfl, dualCodeGen_two_6]
      exact ((commute_pauliNUnitary_iff 2 0 _ _ _ _).mpr (by rw [symplecticInner_def]; decide)).eq
  have hXS : logX813 0 ∉ code813.phaseStabilizer := by
    rw [logX813_def]
    exact notMem_phaseStabilizer_of_anticommute_normalizer code813
      (by simpa [logZ813_def] using hZN) (by rw [symplecticInner_def]; decide)
  have hZS : logZ813 0 ∉ code813.phaseStabilizer := by
    rw [logZ813_def]
    exact notMem_phaseStabilizer_of_anticommute_normalizer code813
      (by simpa [logX813_def] using hXN) (by rw [symplecticInner_def]; decide)
  rw [PauliStabilizerCode.isLogicalPauliBasis_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_, fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · rw [Fin.eq_zero a]; exact ⟨hXN, hXS⟩
  · rw [Fin.eq_zero a]; exact ⟨hZN, hZS⟩
  · rw [Fin.eq_zero a]; constructor <;> apply Subtype.ext
    · rw [Subgroup.coe_mul, logX813_def, (pauliNUnitary_mul_self_eq_one_iff 0 _ _).mpr (Or.inl rfl)]
      rfl
    · rw [Subgroup.coe_mul, logZ813_def, (pauliNUnitary_mul_self_eq_one_iff 0 _ _).mpr (Or.inl rfl)]
      rfl
  · rw [Fin.eq_zero a, Fin.eq_zero b]; exact ⟨Commute.refl _, Commute.refl _⟩
  · exfalso; exact hab (by rw [Fin.eq_zero a, Fin.eq_zero b])
  · rw [Fin.eq_zero a, logX813_def, logZ813_def, coe_pauliNUnitary, coe_pauliNUnitary,
      anticommute_pauliNMat_iff, symplecticInner_def]
    decide

end LogicalOperators813

/-! ### 3. Pointwise Pauli Action, CNOT Gate, and Outer/Concatenated Codewords (Eq. (10)) -/

section EncodedStateDefs813

private lemma pauliBitMat_ket_coeff' (x z a b : Bool) :
    pauliBitMat x z (finTwoEquiv.symm a) (finTwoEquiv.symm b) =
      if b = xor x a then
        (if x && z then Complex.I else 1) * (if z then (bitSpin (xor x a) : ℂ) else 1)
      else 0 := by
  cases x <;> cases z <;> cases a <;> cases b <;> simp [finTwoEquiv]

/-- Pointwise computational-basis action of `Matrix.toEuclideanLin (pauliNMat k x z)` on an
arbitrary state `ψ : QubitSpace n`. -/
theorem toEuclideanLin_pauliNMat_apply {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool)
    (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat k x z) ψ).ofLp a =
      (pauliPhase k * ∏ i : Fin n,
          (if x i && z i then Complex.I else 1) *
            (if z i then (bitSpin (xor (x i) (a i)) : ℂ) else 1)) *
        ψ.ofLp (fun i ↦ xor (x i) (a i)) := by
  change (pauliNMat k x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun i ↦ xor (x i) (a i))]
  · simp only [pauliNMat_def]; congr 2
    exact Finset.prod_congr rfl fun i _ ↦ by
      simpa using pauliBitMat_ket_coeff' (x i) (z i) (a i) (xor (x i) (a i))
  · intro b _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hprod : (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j))
        (finTwoEquiv.symm (b j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [pauliBitMat_ket_coeff', ite_eq_right_iff.mpr fun h ↦ absurd h hi])
    simp [pauliNMat_def, hprod]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Single-qubit `|±Y⟩` amplitude: `s = false` is `|+Y⟩ = (|0⟩ + i|1⟩)/√2`, `s = true` is
`|-Y⟩ = (|0⟩ - i|1⟩)/√2`. -/
@[nolint defsWithUnderscore]
noncomputable def yKetAmp (s b : Bool) : ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) * if b then (if s then -Complex.I else Complex.I) else 1

theorem yKetAmp_def (s b : Bool) :
    yKetAmp s b = ((Real.sqrt 2 : ℂ)⁻¹) * if b then (if s then -Complex.I else Complex.I) else 1 :=
  by rfl

/-- 4-qubit tensor product state `|s₀⟩ ⊗ |s₁⟩ ⊗ |s₂⟩ ⊗ |s₃⟩` in the `{|+Y⟩, |-Y⟩}` basis. -/
@[nolint defsWithUnderscore]
noncomputable def yProdState (s : Fin 4 → Bool) : QubitSpace 4 :=
  WithLp.toLp 2 fun x ↦ ∏ i : Fin 4, yKetAmp (s i) (x i)

@[simp]
theorem yProdState_apply (s x : Fin 4 → Bool) :
    (yProdState s).ofLp x = ∏ i : Fin 4, yKetAmp (s i) (x i) := by rfl

/-- Outer logical zero state `|0⟩_outer` (lines 349-350). -/
@[nolint defsWithUnderscore]
noncomputable def outerZeroState : QubitSpace 4 :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (yProdState ![false, true, true, false] +
    yProdState ![true, false, false, true])

/-- Outer logical one state `|1⟩_outer` (lines 351-352). -/
@[nolint defsWithUnderscore]
noncomputable def outerOneState : QubitSpace 4 :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (yProdState ![false, false, false, false] -
    yProdState ![true, true, true, true])

/-- Arbitrary 4-qubit outer logical state `α|0⟩_outer + β|1⟩_outer`. -/
@[nolint defsWithUnderscore]
noncomputable def outerState (α β : ℂ) : QubitSpace 4 :=
  α • outerZeroState + β • outerOneState

theorem outerZeroState_def :
    outerZeroState = ((Real.sqrt 2 : ℂ)⁻¹) • (yProdState ![false, true, true, false] +
      yProdState ![true, false, false, true]) := by rfl

theorem outerOneState_def :
    outerOneState = ((Real.sqrt 2 : ℂ)⁻¹) • (yProdState ![false, false, false, false] -
      yProdState ![true, true, true, true]) := by rfl

theorem outerState_def (α β : ℂ) :
    outerState α β = α • outerZeroState + β • outerOneState := by rfl

/-- Two-qubit controlled-NOT gate `CNOT_{ctrl → tgt}` on `QubitSpace n`. -/
@[nolint defsWithUnderscore]
def cnotOp {n : ℕ} (ctrl tgt : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦ ψ.ofLp (if x ctrl then bitFlip tgt x else x)
  map_add' ψ φ := by ext x; simp
  map_smul' c ψ := by ext x; simp

@[simp]
theorem cnotOp_apply {n : ℕ} (ctrl tgt : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (cnotOp ctrl tgt ψ).ofLp x = ψ.ofLp (if x ctrl then bitFlip tgt x else x) := by rfl

/-- Product state `ψ ⊗ |1⟩^{⊗ 4}` before the transversal concatenation CNOTs of Eq. (10). -/
@[nolint defsWithUnderscore]
def concatAncilla (ψ : QubitSpace 4) : QubitSpace 8 :=
  WithLp.toLp 2 fun x : Fin 8 → Bool ↦
    if ∀ q : Fin 4, x (Fin.natAdd 4 q) = true then ψ.ofLp (fun q : Fin 4 ↦ x (Fin.castAdd 4 q))
    else 0

/-- Dual-rail lifted state embedding a 4-qubit outer state `ψ` into `QubitSpace 8` on the
complemented subspace `x_{q+4} = !x_q`. -/
@[nolint defsWithUnderscore]
def concatLift (ψ : QubitSpace 4) : QubitSpace 8 :=
  WithLp.toLp 2 fun x : Fin 8 → Bool ↦
    if ∀ q : Fin 4, x (Fin.natAdd 4 q) = !(x (Fin.castAdd 4 q)) then
      ψ.ofLp (fun q : Fin 4 ↦ x (Fin.castAdd 4 q))
    else 0

@[simp]
theorem concatAncilla_apply (ψ : QubitSpace 4) (x : Fin 8 → Bool) :
    (concatAncilla ψ).ofLp x =
      if ∀ q : Fin 4, x (Fin.natAdd 4 q) = true then ψ.ofLp (fun q : Fin 4 ↦ x (Fin.castAdd 4 q))
      else 0 := by rfl

@[simp]
theorem concatLift_apply (ψ : QubitSpace 4) (x : Fin 8 → Bool) :
    (concatLift ψ).ofLp x =
      if ∀ q : Fin 4, x (Fin.natAdd 4 q) = !(x (Fin.castAdd 4 q)) then
        ψ.ofLp (fun q : Fin 4 ↦ x (Fin.castAdd 4 q))
      else 0 := by rfl

/-- Linearity of `concatLift` over `ℂ`. -/
theorem concatLift_linear (α β : ℂ) (ψ φ : QubitSpace 4) :
    concatLift (α • ψ + β • φ) = α • concatLift ψ + β • concatLift φ := by
  ext x; simp only [concatLift_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma bitFlip_eq_ite {n : ℕ} (tgt i : Fin n) (x : Fin n → Bool) :
    bitFlip tgt x i = if i = tgt then !(x tgt) else x i := by
  by_cases h : i = tgt
  · subst h; simp
  · simp [bitFlip_ne x h, h]

/-- **Concatenation Identity (Eq. (10))**: applying the four transversal CNOT gates
`CNOT_{0→4}`, `CNOT_{1→5}`, `CNOT_{2→6}`, `CNOT_{3→7}` to `ψ ⊗ |1⟩^{⊗ 4}` produces
`concatLift ψ`. -/
theorem concatLift_eq_cnot_concatAncilla (ψ : QubitSpace 4) :
    cnotOp 0 4 (cnotOp 1 5 (cnotOp 2 6 (cnotOp 3 7 (concatAncilla ψ)))) = concatLift ψ := by
  ext x
  simp only [cnotOp_apply, concatAncilla_apply, concatLift_apply]
  let y : Fin 8 → Bool :=
    let x1 := if x 0 = true then bitFlip 4 x else x
    let x2 := if x1 1 = true then bitFlip 5 x1 else x1
    let x3 := if x2 2 = true then bitFlip 6 x2 else x2
    if x3 3 = true then bitFlip 7 x3 else x3
  have hyL : ∀ q : Fin 4, y (Fin.castAdd 4 q) = x (Fin.castAdd 4 q) := fun q ↦ by
    dsimp only [y]
    fin_cases q <;> split_ifs <;> simp [bitFlip_eq_ite, Fin.ext_iff]
  have hyR : ∀ q : Fin 4,
      y (Fin.natAdd 4 q) = xor (x (Fin.castAdd 4 q)) (x (Fin.natAdd 4 q)) := fun q ↦ by
    fin_cases q <;> dsimp only [y] <;>
      cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      simp [bitFlip_eq_ite, h0, h1, h2, h3]
  have hy_eq : (fun q : Fin 4 ↦ y (Fin.castAdd 4 q)) = (fun q : Fin 4 ↦ x (Fin.castAdd 4 q)) :=
    funext hyL
  have hcond : (∀ q : Fin 4, y (Fin.natAdd 4 q) = true) ↔
      (∀ q : Fin 4, x (Fin.natAdd 4 q) = !(x (Fin.castAdd 4 q))) := by
    refine forall_congr' fun q ↦ ?_
    rw [hyR q]
    generalize x (Fin.castAdd 4 q) = a; generalize x (Fin.natAdd 4 q) = b; revert a b; decide
  change (if ∀ q : Fin 4, y (Fin.natAdd 4 q) = true then ψ.ofLp (fun q ↦ y (Fin.castAdd 4 q))
      else 0) = _
  rw [hy_eq]
  by_cases hc : ∀ q : Fin 4, x (Fin.natAdd 4 q) = !(x (Fin.castAdd 4 q))
  · simp only [hcond.mpr hc, hc]
  · simp only [mt hcond.mp hc, hc]

/-- Encoded logical zero codeword `|0̄⟩` of the `[[8, 1, 3]]` code. -/
@[nolint defsWithUnderscore]
noncomputable def encodedLogicalZero : QubitSpace 8 := concatLift outerZeroState

/-- Encoded logical one codeword `|1̄⟩` of the `[[8, 1, 3]]` code. -/
@[nolint defsWithUnderscore]
noncomputable def encodedLogicalOne : QubitSpace 8 := concatLift outerOneState

/-- Encoded arbitrary logical qubit state `α|0̄⟩ + β|1̄⟩` of Eq. (10). -/
@[nolint defsWithUnderscore]
noncomputable def encodedLogicalState (α β : ℂ) : QubitSpace 8 := concatLift (outerState α β)

theorem encodedLogicalZero_def : encodedLogicalZero = concatLift outerZeroState := by rfl
theorem encodedLogicalOne_def : encodedLogicalOne = concatLift outerOneState := by rfl
theorem encodedLogicalState_def (α β : ℂ) :
    encodedLogicalState α β = concatLift (outerState α β) := by rfl

/-- Linearity of encoding:
`encodedLogicalState α β = α • encodedLogicalZero + β • encodedLogicalOne`. -/
theorem encodedLogicalState_eq_linear_comb (α β : ℂ) :
    encodedLogicalState α β = α • encodedLogicalZero + β • encodedLogicalOne := by
  rw [encodedLogicalState_def, outerState_def, concatLift_linear]
  rfl

end EncodedStateDefs813

end Papers.arxiv_2503_05249
