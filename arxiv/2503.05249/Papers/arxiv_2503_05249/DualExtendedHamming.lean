module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Quantum dual extended
   Hamming code immune to collective coherent errors", arXiv:2503.05249 (v1),
   https://arxiv.org/abs/2503.05249v1, DOI: https://doi.org/10.1103/qzd2-b2mx. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05249.CompositeErrorModel
public import Papers.arxiv_2503_05249.ExtendedHammingOuter

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Quantum Dual Extended Hamming Codes and Collective-Coherent Immunity

Formalization of the general code construction in Section III of `arXiv:2503.05249v1`:
1. The inner `[[2, 1, 0]]` complemented dual-rail (CDR) code `cdrCode` with stabilizer `-Z₀Z₁`,
   logical Pauli basis `cdrLogX = XX`, `cdrLogZ = ZI`, and exact CC immunity.
2. The concatenated `[[2^{r+1}, 2^r - (r + 1), 3]]` family `dualCode r hr` (`1 ≤ r`), with
   explicit generators `dualCodeGen r` (Eqs. (7a)-(7c)), pairwise commutation, `ZMod 2`-linear
   independence, exact stabilizer order `2 ^ (r + 1 + 2 ^ r)`, and codespace dimension
   `2 ^ (2 ^ r - (r + 1))`.
3. Constant-excitation immunity: every codeword lies in `ceSubspace (2 ^ (r + 1)) (2 ^ r)`, so
   `ccUnitary` fixes codewords and maps weight-`≤ 1` Pauli errors into the single-site recovery
   span (`dualCode_cc_comp_pauli_mem_span`).

## Source correspondence

- `arxiv.tex`, Section III (`Quantum dual extended Hamming code`,
  lines 292-307, Eqs. (7a)-(7c)) (formalized for `arXiv:2503.05249v1`).

## Formalization Notes

- Eq. (7b) (line 301) inherits the outer index bound `j ∈ {0, ..., 2^i - 1}` from Eq. (4b);
  `dualGenOuter` uses the repaired index mask `outerXMask r i` (`j < 2^{i-1}`).
-/

public section

namespace Papers.arxiv_2503_05249

open Finset QuantumInformation TauCeti
open scoped Matrix

/-! ### 1. Pure-Z Stabilization and Inner `[[2, 1, 0]]` CDR Code -/

section InnerCDR

private lemma pauliBitMat_false_apply (z a b : Bool) :
    pauliBitMat false z (finTwoEquiv.symm a) (finTwoEquiv.symm b) =
      if a = b then (if z then (bitSpin b : ℂ) else 1) else 0 := by
  cases z <;> cases a <;> cases b <;> simp [finTwoEquiv]

/-- Action of a pure-`Z` Pauli operator `pauliNMat k 0 z` on an arbitrary state vector `ψ`. -/
theorem toEuclideanLin_pauliNMat_zero_x_apply {n : ℕ} (k : ZMod 4) (z : Fin n → Bool)
    (ψ : QubitSpace n) (y : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat k (fun _ ↦ false) z) ψ).ofLp y =
      (pauliPhase k * ∏ q : Fin n, if z q then (bitSpin (y q) : ℂ) else 1) * ψ.ofLp y := by
  change (pauliNMat k (fun _ ↦ false) z *ᵥ ψ.ofLp) y = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
  · simp only [pauliNMat_def]; congr 2
    exact Finset.prod_congr rfl fun q _ ↦ by simpa using pauliBitMat_false_apply (z q) (y q) (y q)
  · intro y' _ hy'
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hy'
    have hzero : (∏ j : Fin n, pauliBitMat false (z j) (finTwoEquiv.symm (y j))
        (finTwoEquiv.symm (y' j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ q)
        (by rw [pauliBitMat_false_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hq.symm)])
    simp [pauliNMat_def, hzero]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- If a state `ψ` is stabilized by `-Z_{q₁} Z_{q₂}` (`q₁ ≠ q₂`), then every computational basis
ket `y` in the support of `ψ` has opposite bits `y q₂ = !(y q₁)`. -/
theorem pair_negZZ_fixes_imp {n : ℕ} {q₁ q₂ : Fin n} (hne : q₁ ≠ q₂) {ψ : QubitSpace n}
    (hfix : Matrix.toEuclideanLin (pauliNMat 2 (fun _ ↦ false)
      (fun q ↦ decide (q = q₁ ∨ q = q₂))) ψ = ψ)
    {y : Fin n → Bool} (hy : ψ.ofLp y ≠ 0) : y q₂ = !(y q₁) := by
  have hval := congrArg (fun φ : QubitSpace n ↦ φ.ofLp y) hfix
  rw [toEuclideanLin_pauliNMat_zero_x_apply] at hval
  have heig : pauliPhase 2 * (∏ q : Fin n,
      if decide (q = q₁ ∨ q = q₂) then (bitSpin (y q) : ℂ) else 1) = 1 :=
    mul_right_cancel₀ hy (by simpa [one_mul] using hval)
  have hprod : (∏ q : Fin n, if decide (q = q₁ ∨ q = q₂) then (bitSpin (y q) : ℂ) else 1) =
      (bitSpin (y q₁) : ℂ) * (bitSpin (y q₂) : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₁),
      ← Finset.mul_prod_erase (Finset.univ.erase q₁) _ (Finset.mem_erase.mpr ⟨hne.symm,
        Finset.mem_univ q₂⟩)]
    have hrest : (∏ q ∈ (Finset.univ.erase q₁).erase q₂,
        if decide (q = q₁ ∨ q = q₂) then (bitSpin (y q) : ℂ) else 1) = 1 :=
      Finset.prod_eq_one fun q hq ↦ by
        have hq2 := (Finset.mem_erase.mp hq).1
        have hq1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
        simp [hq1, hq2]
    rw [show (if decide (q₁ = q₁ ∨ q₁ = q₂) then (bitSpin (y q₁) : ℂ) else 1) =
        bitSpin (y q₁) by simp,
      show (if decide (q₂ = q₁ ∨ q₂ = q₂) then (bitSpin (y q₂) : ℂ) else 1) =
        bitSpin (y q₂) by simp, hrest, mul_one]
  rw [hprod, pauliPhase_two] at heig
  cases h1 : y q₁ <;> cases h2 : y q₂ <;> simp [h1, h2] at heig ⊢ <;> norm_num at heig

/-- Stabilizer generator `-ZZ` of the inner `[[2, 1, 0]]` CDR code. -/
@[nolint defsWithUnderscore]
noncomputable def cdrGen : Fin 1 → pauliQubitGroup 2 :=
  fun _ ↦ ⟨pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true),
    pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩

theorem cdrGen_def (i : Fin 1) :
    cdrGen i = ⟨pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true),
      pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ := by rfl

theorem cdrGen_mul_self (i : Fin 1) : cdrGen i * cdrGen i = 1 :=
  Subtype.ext (by rw [Subgroup.coe_mul, cdrGen_def,
    (pauliNUnitary_mul_self_eq_one_iff 2 _ _).mpr (Or.inr rfl)]; rfl)

theorem cdrGen_commute (i j : Fin 1) : Commute (cdrGen i) (cdrGen j) := by
  rw [Fin.eq_zero i, Fin.eq_zero j]

theorem cdrGen_linearIndependent (f : Fin 1 → ZMod 2)
    (hf : (∑ i : Fin 1, f i • pauliSympVec (cdrGen i)) = 0) : f = 0 := by
  funext i; rw [Fin.eq_zero i]
  have h0 := congrFun (congrArg Prod.snd hf) 0
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, cdrGen_def, pauliSympVec_pauliNUnitary] at h0
  simpa using h0

/-- Inner `[[2, 1, 0]]` complemented dual-rail (CDR) code (`S = ⟨-ZZ⟩`). -/
@[nolint defsWithUnderscore]
noncomputable def cdrCode : PauliStabilizerCode 2 :=
  PauliStabilizerCode.ofGenerators cdrGen cdrGen_mul_self cdrGen_commute cdrGen_linearIndependent

theorem cdrCode_def :
    cdrCode = PauliStabilizerCode.ofGenerators cdrGen cdrGen_mul_self cdrGen_commute
      cdrGen_linearIndependent := by rfl

/-- Stabilizer order `|cdrCode.stabilizer| = 2`. -/
theorem cdrCode_stabilizer_card : Nat.card cdrCode.stabilizer = 2 :=
  (natCard_and_finrank_ofGenerators cdrGen cdrGen_mul_self cdrGen_commute
    cdrGen_linearIndependent).1

/-- Codespace dimension `dim_ℂ cdrCode.codespace = 2` (encoding `1` logical qubit). -/
theorem cdrCode_finrank : Module.finrank ℂ cdrCode.codespace = 2 :=
  (natCard_and_finrank_ofGenerators cdrGen cdrGen_mul_self cdrGen_commute
    cdrGen_linearIndependent).2 (by decide)

/-- Logical `X` operator `XX` of the inner CDR code. -/
@[nolint defsWithUnderscore]
noncomputable def cdrLogX : Fin 1 → pauliQubitGroup 2 :=
  fun _ ↦ ⟨pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ false),
    pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩

theorem cdrLogX_def (i : Fin 1) :
    cdrLogX i = ⟨pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ false),
      pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by rfl

/-- Logical `Z` operator `ZI` of the inner CDR code. -/
@[nolint defsWithUnderscore]
noncomputable def cdrLogZ : Fin 1 → pauliQubitGroup 2 :=
  fun _ ↦ ⟨pauliNUnitary 0 (fun _ ↦ false) ![true, false],
    pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩

theorem cdrLogZ_def (i : Fin 1) :
    cdrLogZ i = ⟨pauliNUnitary 0 (fun _ ↦ false) ![true, false],
      pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by rfl

/-- `cdrLogX` and `cdrLogZ` form a valid `IsLogicalPauliBasis` for `cdrCode`. -/
theorem cdr_isLogicalPauliBasis : cdrCode.IsLogicalPauliBasis cdrLogX cdrLogZ := by
  rw [PauliStabilizerCode.isLogicalPauliBasis_iff]
  have hmem_s : ∀ s ∈ cdrCode.stabilizer, Commute s (cdrLogX 0) ∧ Commute s (cdrLogZ 0) := by
    intro s hs
    have hp : s ∈ cdrCode.phaseStabilizer :=
      (PauliStabilizerCode.mem_phaseStabilizer_iff cdrCode s).mpr ⟨0, s, hs, by
        rw [show (⟨pauliNUnitary (0 : ZMod 4) (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ : pauliQubitGroup 2) = 1 from
          Subtype.ext pauliNUnitary_zero_false_false, one_mul]⟩
    rw [cdrCode_def, mem_phaseStabilizer_ofGenerators_iff] at hp
    obtain ⟨f, hf⟩ := hp; obtain ⟨k, x, z, hs_eq⟩ := mem_pauliQubitGroup_iff.mp s.2
    have hs' : s = ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ :=
      Subtype.ext hs_eq
    have hx : x = fun _ ↦ false := funext fun q ↦ by
      have hq := congrFun (congrArg Prod.fst hf) q
      rw [hs', pauliSympVec_pauliNUnitary, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, cdrGen_def,
        pauliSympVec_pauliNUnitary] at hq
      cases hxq : x q <;> simp_all
    have hz : z = fun _ ↦ decide (f 0 = 1) := funext fun q ↦ by
      have hq := congrFun (congrArg Prod.snd hf) q
      rw [hs', pauliSympVec_pauliNUnitary, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, cdrGen_def,
        pauliSympVec_pauliNUnitary] at hq
      dsimp only at hq
      cases hzq : z q
      · rw [hzq] at hq; simp only [Bool.false_eq_true, ↓reduceIte] at hq
        generalize f 0 = a at hq ⊢; revert a hq; decide
      · rw [hzq] at hq; simp only [↓reduceIte] at hq
        generalize f 0 = a at hq ⊢; revert a hq; decide
    have hs1 : s = ⟨pauliNUnitary k (fun _ ↦ false) (fun _ ↦ decide (f 0 = 1)),
        pauliNUnitary_mem_pauliQubitGroup k _ _⟩ := Subtype.ext (by rw [hs_eq, hx, hz])
    constructor <;> apply Subtype.ext <;> rw [Subgroup.coe_mul, Subgroup.coe_mul, hs1]
    · rw [cdrLogX_def]; refine ((commute_pauliNUnitary_iff k 0 _ _ _ _).mpr ?_).eq
      rw [symplecticInner_def, Fin.sum_univ_two]
      simp only [decide_eq_true_eq, Bool.and_false, Bool.and_true]
      generalize f 0 = a; revert a; decide
    · rw [cdrLogZ_def]; exact ((commute_pauliNUnitary_iff k 0 _ _ _ _).mpr (by
        rw [symplecticInner_def]; simp)).eq
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_, fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · rw [Fin.eq_zero a]; refine ⟨(PauliStabilizerCode.mem_normalizer_iff _ _).mpr
      fun s hs ↦ (hmem_s s hs).1.eq, ?_⟩
    rw [cdrCode_def, mem_phaseStabilizer_ofGenerators_iff]; rintro ⟨f, hf⟩
    have h0 := congrFun (congrArg Prod.fst hf) 0
    simp [cdrLogX_def, cdrGen_def] at h0
  · rw [Fin.eq_zero a]; refine ⟨(PauliStabilizerCode.mem_normalizer_iff _ _).mpr
      fun s hs ↦ (hmem_s s hs).2.eq, ?_⟩
    rw [cdrCode_def, mem_phaseStabilizer_ofGenerators_iff]; rintro ⟨f, hf⟩
    have h0 := congrFun (congrArg Prod.snd hf) 0
    have h1 := congrFun (congrArg Prod.snd hf) 1
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul, cdrLogZ_def, cdrGen_def, pauliSympVec_pauliNUnitary,
      pauliSympVec_pauliNUnitary] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
      Bool.false_eq_true, mul_one] at h0 h1
    rw [← h0] at h1; revert h1; decide
  · rw [Fin.eq_zero a]; constructor <;> apply Subtype.ext
    · rw [Subgroup.coe_mul, cdrLogX_def, (pauliNUnitary_mul_self_eq_one_iff 0 _ _).mpr (Or.inl rfl)]
      rfl
    · rw [Subgroup.coe_mul, cdrLogZ_def, (pauliNUnitary_mul_self_eq_one_iff 0 _ _).mpr (Or.inl rfl)]
      rfl
  · rw [Fin.eq_zero a, Fin.eq_zero b]; exact ⟨Commute.refl _, Commute.refl _⟩
  · exfalso; exact hab (by rw [Fin.eq_zero a, Fin.eq_zero b])
  · rw [Fin.eq_zero a, cdrLogX_def, cdrLogZ_def, coe_pauliNUnitary, coe_pauliNUnitary,
      anticommute_pauliNMat_iff, symplecticInner_def]
    decide

/-- Every state in `cdrCode.codespace` lies in the half-filling CE subspace `ceSubspace 2 1`. -/
theorem cdrCode_codespace_le_ceSubspace : cdrCode.codespace ≤ ceSubspace 2 1 := by
  intro ψ hψ; rw [mem_ceSubspace_iff]; intro y hy
  have hfix : Matrix.toEuclideanLin (pauliNMat 2 (fun _ ↦ false)
      (fun q : Fin 2 ↦ decide (q = 0 ∨ q = 1))) ψ = ψ := by
    have hg := (PauliStabilizerCode.mem_codespace_iff cdrCode ψ).mp hψ (cdrGen 0) (by
      rw [cdrCode_def, ofGenerators_stabilizer]
      exact Subgroup.subset_closure ⟨0, rfl⟩)
    have hzeq : (fun q : Fin 2 ↦ decide (q = 0 ∨ q = 1)) = (fun _ ↦ true) := by decide
    rw [cdrGen_def, coe_pauliNUnitary] at hg
    rwa [hzeq]
  have hopp := pair_negZZ_fixes_imp (by decide : (0 : Fin 2) ≠ 1) hfix hy
  have hcard : ∀ b : Bool, (Finset.univ.filter fun i : Fin 2 ↦ if i = 0 then b else !b).card = 1 :=
    by decide
  have hfn : y = fun i : Fin 2 ↦ if i = 0 then y 0 else !(y 0) :=
    funext fun i ↦ by fin_cases i <;> simp [hopp]
  rw [numExcited_def, hfn]; exact hcard (y 0)

/-- Exact CC immunity of `cdrCode`: `diagPhaseUnitary` acts as identity on `cdrCode.codespace`. -/
theorem cdrCode_cc_immune (halfHbar dt : ℝ) {ψ : QubitSpace 2} (hψ : ψ ∈ cdrCode.codespace) :
    diagPhaseUnitary dt (intrinsicEnergy 2 halfHbar) ψ = ψ :=
  ccUnitary_apply_of_mem_ceSubspace (by decide : (2 : ℕ) = 2 * 1) halfHbar dt
    (cdrCode_codespace_le_ceSubspace hψ)

end InnerCDR

/-! ### 2. Concatenated `[[2^{r+1}, 2^r - (r+1), 3]]` Stabilizer Family -/

section DualExtendedHammingCode

/-- Canonical partition of `Fin (2 ^ (r + 1))` into left half `[0 .. 2^r - 1]` and right half
`[2^r .. 2^{r+1} - 1]`. -/
@[nolint defsWithUnderscore]
def halfIdxEquiv (r : ℕ) : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) where
  toFun
    | Sum.inl q => ⟨q.1, lt_of_lt_of_le q.2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))⟩
    | Sum.inr q => ⟨q.1 + 2 ^ r, by rw [pow_succ']; omega⟩
  invFun p := if h : p.1 < 2 ^ r then Sum.inl ⟨p.1, h⟩ else
    Sum.inr ⟨p.1 - 2 ^ r, by rw [pow_succ'] at p; omega⟩
  left_inv
    | Sum.inl q => by simp [q.2]
    | Sum.inr q => by
      have hnot : ¬ (q.1 + 2 ^ r < 2 ^ r) := by omega
      simp [hnot]
  right_inv p := by
    by_cases h : p.1 < 2 ^ r
    · simp [h]
    · simp only [h, ↓reduceDIte, Fin.ext_iff]
      have hp2 : p.1 < 2 ^ r + 2 ^ r := Nat.lt_of_lt_of_eq p.2 (by rw [pow_succ', two_mul])
      change p.1 - 2 ^ r + 2 ^ r = p.1
      omega

@[simp]
theorem halfIdxEquiv_inl_val (r : ℕ) (q : Fin (2 ^ r)) :
    (halfIdxEquiv r (Sum.inl q)).1 = q.1 := by rfl

@[simp]
theorem halfIdxEquiv_inr_val (r : ℕ) (q : Fin (2 ^ r)) :
    (halfIdxEquiv r (Sum.inr q)).1 = q.1 + 2 ^ r := by rfl

theorem halfIdxEquiv_inl_ne_inr (r : ℕ) (q₁ q₂ : Fin (2 ^ r)) :
    halfIdxEquiv r (Sum.inl q₁) ≠ halfIdxEquiv r (Sum.inr q₂) := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [halfIdxEquiv_inl_val, halfIdxEquiv_inr_val] at hv
  omega

/-- Left half restriction `[0 .. 2^r - 1]` of a vector indexed by `Fin (2 ^ (r + 1))`. -/
@[nolint defsWithUnderscore]
def leftHalf {r : ℕ} {α : Type*} (f : Fin (2 ^ (r + 1)) → α) : Fin (2 ^ r) → α :=
  fun q ↦ f (halfIdxEquiv r (Sum.inl q))

/-- Right half restriction `[2^r .. 2^{r+1} - 1]` of a vector indexed by `Fin (2 ^ (r + 1))`. -/
@[nolint defsWithUnderscore]
def rightHalf {r : ℕ} {α : Type*} (f : Fin (2 ^ (r + 1)) → α) : Fin (2 ^ r) → α :=
  fun q ↦ f (halfIdxEquiv r (Sum.inr q))

@[simp]
theorem leftHalf_apply {r : ℕ} {α : Type*} (f : Fin (2 ^ (r + 1)) → α) (q : Fin (2 ^ r)) :
    leftHalf f q = f (halfIdxEquiv r (Sum.inl q)) := by rfl

@[simp]
theorem rightHalf_apply {r : ℕ} {α : Type*} (f : Fin (2 ^ (r + 1)) → α) (q : Fin (2 ^ r)) :
    rightHalf f q = f (halfIdxEquiv r (Sum.inr q)) := by rfl

/-- Splitting `symplecticInner` on `2 ^ (r + 1)` qubits into left and right `2 ^ r`-qubit halves. -/
theorem symplecticInner_half_split {r : ℕ} (x₁ z₁ x₂ z₂ : Fin (2 ^ (r + 1)) → Bool) :
    symplecticInner x₁ z₁ x₂ z₂ =
      symplecticInner (leftHalf x₁) (leftHalf z₁) (leftHalf x₂) (leftHalf z₂) +
        symplecticInner (rightHalf x₁) (rightHalf z₁) (rightHalf x₂) (rightHalf z₂) := by
  rw [symplecticInner_def, symplecticInner_def, symplecticInner_def,
    ← (halfIdxEquiv r).sum_comp, Fintype.sum_sum_type]
  rfl

/-- Splitting `pauliWeight` on `2 ^ (r + 1)` qubits into left and right `2 ^ r`-qubit halves. -/
theorem pauliWeight_half_split {r : ℕ} (x z : Fin (2 ^ (r + 1)) → Bool) :
    pauliWeight x z = pauliWeight (leftHalf x) (leftHalf z) +
      pauliWeight (rightHalf x) (rightHalf z) := by
  rw [pauliWeight_def, pauliWeight_def, pauliWeight_def, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← (halfIdxEquiv r).sum_comp, Fintype.sum_sum_type]
  rfl

/-- Combined outer `X`-mask lifted to both halves `[0..2^r-1]` and `[2^r..2^{r+1}-1]`. -/
@[nolint defsWithUnderscore]
def dualOuterX (r : ℕ) (i : Fin (r + 1)) (p : Fin (2 ^ (r + 1))) : Bool :=
  Sum.elim (outerXMask r i) (outerXMask r i) ((halfIdxEquiv r).symm p)

theorem dualOuterX_def (r : ℕ) (i : Fin (r + 1)) (p : Fin (2 ^ (r + 1))) :
    dualOuterX r i p = Sum.elim (outerXMask r i) (outerXMask r i) ((halfIdxEquiv r).symm p) := by
  rfl

@[simp]
theorem leftHalf_dualOuterX (r : ℕ) (i : Fin (r + 1)) :
    leftHalf (dualOuterX r i) = outerXMask r i := by
  ext q; simp [leftHalf, dualOuterX]

@[simp]
theorem rightHalf_dualOuterX (r : ℕ) (i : Fin (r + 1)) :
    rightHalf (dualOuterX r i) = outerXMask r i := by
  ext q; simp [rightHalf, dualOuterX]

/-- Combined outer `Z`-mask placed on the left half `[0..2^r-1]`. -/
@[nolint defsWithUnderscore]
def dualOuterZ (r : ℕ) (i : Fin (r + 1)) (p : Fin (2 ^ (r + 1))) : Bool :=
  Sum.elim (outerZMask r i) (fun _ ↦ false) ((halfIdxEquiv r).symm p)

theorem dualOuterZ_def (r : ℕ) (i : Fin (r + 1)) (p : Fin (2 ^ (r + 1))) :
    dualOuterZ r i p = Sum.elim (outerZMask r i) (fun _ ↦ false) ((halfIdxEquiv r).symm p) := by
  rfl

@[simp]
theorem leftHalf_dualOuterZ (r : ℕ) (i : Fin (r + 1)) :
    leftHalf (dualOuterZ r i) = outerZMask r i := by
  ext q; simp [leftHalf, dualOuterZ]

@[simp]
theorem rightHalf_dualOuterZ (r : ℕ) (i : Fin (r + 1)) :
    rightHalf (dualOuterZ r i) = fun _ ↦ false := by
  ext q; simp [rightHalf, dualOuterZ]

/-- Inner CDR `Z`-mask supported on pair `{q, q + 2^r}` of `Fin (2 ^ (r + 1))`. -/
@[nolint defsWithUnderscore]
def dualCDRZ (r : ℕ) (q : Fin (2 ^ r)) (p : Fin (2 ^ (r + 1))) : Bool :=
  decide (p = halfIdxEquiv r (Sum.inl q) ∨ p = halfIdxEquiv r (Sum.inr q))

theorem dualCDRZ_def (r : ℕ) (q : Fin (2 ^ r)) (p : Fin (2 ^ (r + 1))) :
    dualCDRZ r q p = decide (p = halfIdxEquiv r (Sum.inl q) ∨ p = halfIdxEquiv r (Sum.inr q)) := by
  rfl

@[simp]
theorem leftHalf_dualCDRZ (r : ℕ) (q : Fin (2 ^ r)) :
    leftHalf (dualCDRZ r q) = fun q' ↦ decide (q' = q) := by
  ext q'
  simp [leftHalf, dualCDRZ, halfIdxEquiv_inl_ne_inr r q' q, (halfIdxEquiv r).injective.eq_iff]

@[simp]
theorem rightHalf_dualCDRZ (r : ℕ) (q : Fin (2 ^ r)) :
    rightHalf (dualCDRZ r q) = fun q' ↦ decide (q' = q) := by
  ext q'
  simp [rightHalf, dualCDRZ, (halfIdxEquiv_inl_ne_inr r q q').symm,
    (halfIdxEquiv r).injective.eq_iff]

/-- Outer stabilizer generator `g_i` (`i < r + 1`) of Eqs. (7a)-(7b) on `2 ^ (r + 1)` qubits. -/
@[nolint defsWithUnderscore]
noncomputable def dualGenOuter (r : ℕ) (i : Fin (r + 1)) : pauliQubitGroup (2 ^ (r + 1)) :=
  ⟨pauliNUnitary 0 (dualOuterX r i) (dualOuterZ r i),
    pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩

theorem dualGenOuter_def (r : ℕ) (i : Fin (r + 1)) :
    dualGenOuter r i = ⟨pauliNUnitary 0 (dualOuterX r i) (dualOuterZ r i),
      pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by rfl

/-- Inner CDR stabilizer generator `-Z_q Z_{q + 2^r}` (`q < 2^r`) of Eq. (7c). -/
@[nolint defsWithUnderscore]
noncomputable def dualGenCDR (r : ℕ) (q : Fin (2 ^ r)) : pauliQubitGroup (2 ^ (r + 1)) :=
  ⟨pauliNUnitary 2 (fun _ ↦ false) (dualCDRZ r q),
    pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩

theorem dualGenCDR_def (r : ℕ) (q : Fin (2 ^ r)) :
    dualGenCDR r q = ⟨pauliNUnitary 2 (fun _ ↦ false) (dualCDRZ r q),
      pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ := by rfl

/-- Complete generator family of the `[[2^{r+1}, 2^r - (r+1), 3]]` dual extended Hamming code. -/
@[nolint defsWithUnderscore]
noncomputable def dualCodeGen (r : ℕ) : Fin (r + 1 + 2 ^ r) → pauliQubitGroup (2 ^ (r + 1)) :=
  fun k ↦ Sum.elim (dualGenOuter r) (dualGenCDR r) (finSumFinEquiv.symm k)

theorem dualCodeGen_def (r : ℕ) (k : Fin (r + 1 + 2 ^ r)) :
    dualCodeGen r k = Sum.elim (dualGenOuter r) (dualGenCDR r) (finSumFinEquiv.symm k) := by rfl

@[simp]
theorem dualCodeGen_castAdd (r : ℕ) (i : Fin (r + 1)) :
    dualCodeGen r (Fin.castAdd (2 ^ r) i) = dualGenOuter r i := by
  rw [dualCodeGen_def, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; rfl

@[simp]
theorem dualCodeGen_natAdd (r : ℕ) (q : Fin (2 ^ r)) :
    dualCodeGen r (Fin.natAdd (r + 1) q) = dualGenCDR r q := by
  rw [dualCodeGen_def, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; rfl

theorem dualGenOuter_mul_self (r : ℕ) (i : Fin (r + 1)) :
    dualGenOuter r i * dualGenOuter r i = 1 :=
  Subtype.ext (by rw [Subgroup.coe_mul, dualGenOuter_def,
    (pauliNUnitary_mul_self_eq_one_iff 0 _ _).mpr (Or.inl rfl)]; rfl)

theorem dualGenCDR_mul_self (r : ℕ) (q : Fin (2 ^ r)) :
    dualGenCDR r q * dualGenCDR r q = 1 :=
  Subtype.ext (by rw [Subgroup.coe_mul, dualGenCDR_def,
    (pauliNUnitary_mul_self_eq_one_iff 2 _ _).mpr (Or.inr rfl)]; rfl)

theorem dualCodeGen_mul_self (r : ℕ) (k : Fin (r + 1 + 2 ^ r)) :
    dualCodeGen r k * dualCodeGen r k = 1 := by
  rw [dualCodeGen_def]
  cases finSumFinEquiv.symm k with
  | inl i => exact dualGenOuter_mul_self r i
  | inr q => exact dualGenCDR_mul_self r q

private lemma symplecticInner_dualOuter_cdr (r : ℕ) (i : Fin (r + 1)) (q : Fin (2 ^ r)) :
    symplecticInner (dualOuterX r i) (dualOuterZ r i) (fun _ ↦ false) (dualCDRZ r q) = 0 := by
  rw [symplecticInner_half_split]
  simp only [leftHalf_dualOuterX, leftHalf_dualOuterZ, rightHalf_dualOuterX, rightHalf_dualOuterZ,
    leftHalf_dualCDRZ, rightHalf_dualCDRZ]
  have h0L : leftHalf (fun _ : Fin (2 ^ (r + 1)) ↦ false) = fun _ ↦ false := rfl
  have h0R : rightHalf (fun _ : Fin (2 ^ (r + 1)) ↦ false) = fun _ ↦ false := rfl
  rw [h0L, h0R]
  have h1 : symplecticInner (outerXMask r i) (outerZMask r i) (fun _ ↦ false)
      (fun q' ↦ decide (q' = q)) = if outerXMask r i q then (1 : ZMod 2) else 0 := by
    rw [symplecticInner_def, Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'; simp [hq']
    · intro hmem; exact absurd (Finset.mem_univ q) hmem
  have h2 : symplecticInner (outerXMask r i) (fun _ ↦ false) (fun _ ↦ false)
      (fun q' ↦ decide (q' = q)) = if outerXMask r i q then (1 : ZMod 2) else 0 := by
    rw [symplecticInner_def, Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'; simp [hq']
    · intro hmem; exact absurd (Finset.mem_univ q) hmem
  rw [h1, h2]
  generalize outerXMask r i q = b; revert b; decide

/-- For `1 ≤ r`, all generators `dualCodeGen r` pairwise commute. -/
theorem dualCodeGen_commute {r : ℕ} (hr : 1 ≤ r) (a b : Fin (r + 1 + 2 ^ r)) :
    Commute (dualCodeGen r a) (dualCodeGen r b) := by
  rw [dualCodeGen_def, dualCodeGen_def]
  cases finSumFinEquiv.symm a with
  | inl i =>
    cases finSumFinEquiv.symm b with
    | inl j =>
      apply Subtype.ext
      dsimp only [Sum.elim_inl]
      rw [Subgroup.coe_mul, Subgroup.coe_mul, dualGenOuter_def, dualGenOuter_def]
      refine ((commute_pauliNUnitary_iff 0 0 _ _ _ _).mpr ?_).eq
      rw [symplecticInner_half_split]
      simp only [leftHalf_dualOuterX, leftHalf_dualOuterZ, rightHalf_dualOuterX,
        rightHalf_dualOuterZ, outerXMask_parity_even hr i j, zero_add]
      rw [symplecticInner_def]
      simp
    | inr q =>
      apply Subtype.ext
      dsimp only [Sum.elim_inl, Sum.elim_inr]
      rw [Subgroup.coe_mul, Subgroup.coe_mul, dualGenOuter_def, dualGenCDR_def]
      exact ((commute_pauliNUnitary_iff 0 2 _ _ _ _).mpr
        (symplecticInner_dualOuter_cdr r i q)).eq
  | inr q =>
    cases finSumFinEquiv.symm b with
    | inl i =>
      apply Subtype.ext
      dsimp only [Sum.elim_inr, Sum.elim_inl]
      rw [Subgroup.coe_mul, Subgroup.coe_mul, dualGenCDR_def, dualGenOuter_def]
      exact ((commute_pauliNUnitary_iff 2 0 _ _ _ _).mpr
        ((symplecticInner_comm _ _ _ _).trans (symplecticInner_dualOuter_cdr r i q))).eq
    | inr q' =>
      apply Subtype.ext
      dsimp only [Sum.elim_inr]
      rw [Subgroup.coe_mul, Subgroup.coe_mul, dualGenCDR_def, dualGenCDR_def]
      exact ((commute_pauliNUnitary_iff 2 2 _ _ _ _).mpr (by
        rw [symplecticInner_def]; simp)).eq

/-- For `1 ≤ r`, the symplectic vectors of `dualCodeGen r` are `ZMod 2`-linearly independent. -/
theorem dualCodeGen_linearIndependent {r : ℕ} (hr : 1 ≤ r) (f : Fin (r + 1 + 2 ^ r) → ZMod 2)
    (hf : (∑ k : Fin (r + 1 + 2 ^ r), f k • pauliSympVec (dualCodeGen r k)) = 0) : f = 0 := by
  have hsplit : (∑ i : Fin (r + 1), f (Fin.castAdd (2 ^ r) i) • pauliSympVec (dualGenOuter r i)) +
      (∑ q : Fin (2 ^ r), f (Fin.natAdd (r + 1) q) • pauliSympVec (dualGenCDR r q)) = 0 := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at hf
    simpa [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using hf
  have hx_outer : (∑ i : Fin (r + 1), f (Fin.castAdd (2 ^ r) i) • outerXMaskBitVec r i) = 0 := by
    ext x
    have hfst := congrFun (congrArg Prod.fst hsplit)
      (halfIdxEquiv r (Sum.inl ((finPowTwoEquivBitVec r).symm x)))
    simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, dualGenOuter_def, dualGenCDR_def,
      pauliSympVec_pauliNUnitary, dualOuterX_def, Sum.elim_inl, Equiv.symm_apply_apply,
      Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero] at hfst
    simpa [outerXMaskBitVec_def] using hfst
  have hf_outer : ∀ i : Fin (r + 1), f (Fin.castAdd (2 ^ r) i) = 0 := fun i ↦
    congrFun (linearIndependent_outerXMaskBitVec_fun hr (fun j ↦ f (Fin.castAdd (2 ^ r) j))
      hx_outer) i
  have hf_cdr : ∀ q : Fin (2 ^ r), f (Fin.natAdd (r + 1) q) = 0 := fun q ↦ by
    have hsnd := congrFun (congrArg Prod.snd hsplit) (halfIdxEquiv r (Sum.inr q))
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, dualGenOuter_def, dualGenCDR_def,
      pauliSympVec_pauliNUnitary, hf_outer, zero_mul, Finset.sum_const_zero, zero_add] at hsnd
    rw [Finset.sum_eq_single q] at hsnd
    · have hself : dualCDRZ r q (halfIdxEquiv r (Sum.inr q)) = true := by simp [dualCDRZ]
      simpa [hself] using hsnd
    · intro q' _ hq'
      have hne : halfIdxEquiv r (Sum.inr q) ≠ halfIdxEquiv r (Sum.inl q') :=
        (halfIdxEquiv_inl_ne_inr r q' q).symm
      have hne2 : halfIdxEquiv r (Sum.inr q) ≠ halfIdxEquiv r (Sum.inr q') := fun h ↦
        hq'.symm (Sum.inr.inj ((halfIdxEquiv r).injective h))
      simp [dualCDRZ, hne, hne2]
    · intro hmem; exact absurd (Finset.mem_univ q) hmem
  funext k
  have hk : k = finSumFinEquiv (finSumFinEquiv.symm k) := (finSumFinEquiv.apply_symm_apply k).symm
  rw [hk]
  cases finSumFinEquiv.symm k with
  | inl i => simpa [finSumFinEquiv_apply_left] using hf_outer i
  | inr q => simpa [finSumFinEquiv_apply_right] using hf_cdr q

/-- The concatenated `[[2^{r+1}, 2^r - (r + 1), 3]]` quantum dual extended Hamming code (`1 ≤ r`).
-/
@[nolint defsWithUnderscore]
noncomputable def dualCode (r : ℕ) (hr : 1 ≤ r) : PauliStabilizerCode (2 ^ (r + 1)) :=
  PauliStabilizerCode.ofGenerators (dualCodeGen r) (dualCodeGen_mul_self r)
    (dualCodeGen_commute hr) (dualCodeGen_linearIndependent hr)

theorem dualCode_def (r : ℕ) (hr : 1 ≤ r) :
    dualCode r hr = PauliStabilizerCode.ofGenerators (dualCodeGen r) (dualCodeGen_mul_self r)
      (dualCodeGen_commute hr) (dualCodeGen_linearIndependent hr) := by rfl

private lemma r_add_one_le_two_pow (r : ℕ) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ']; omega

/-- Exact stabilizer order `|(dualCode r hr).stabilizer| = 2 ^ (r + 1 + 2 ^ r)`. -/
theorem dualCode_stabilizer_card (r : ℕ) (hr : 1 ≤ r) :
    Nat.card (dualCode r hr).stabilizer = 2 ^ (r + 1 + 2 ^ r) :=
  (natCard_and_finrank_ofGenerators (dualCodeGen r) (dualCodeGen_mul_self r)
    (dualCodeGen_commute hr) (dualCodeGen_linearIndependent hr)).1

/-- Exact codespace dimension `dim_ℂ (dualCode r hr).codespace = 2 ^ (2 ^ r - (r + 1))`. -/
theorem dualCode_finrank (r : ℕ) (hr : 1 ≤ r) :
    Module.finrank ℂ (dualCode r hr).codespace = 2 ^ (2 ^ r - (r + 1)) := by
  have hle : r + 1 + 2 ^ r ≤ 2 ^ (r + 1) := by
    have := r_add_one_le_two_pow r; rw [pow_succ']; omega
  have hdim := (natCard_and_finrank_ofGenerators (dualCodeGen r) (dualCodeGen_mul_self r)
    (dualCodeGen_commute hr) (dualCodeGen_linearIndependent hr)).2 hle
  rwa [show 2 ^ (r + 1) - (r + 1 + 2 ^ r) = 2 ^ r - (r + 1) by rw [pow_succ']; omega] at hdim

/-- For `2 ≤ r`, `(dualCode r hr).codespace` has dimension at least `2` (encoding `K ≥ 1` logical
qubits). -/
theorem dualCode_two_le_finrank (r : ℕ) (hr : 2 ≤ r) :
    2 ≤ Module.finrank ℂ (dualCode r (by omega)).codespace := by
  rw [dualCode_finrank r (by omega)]
  have h1 : 1 ≤ 2 ^ r - (r + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction k with
    | zero => decide
    | succ k ih => rw [← Nat.add_assoc, pow_succ']; omega
  exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)

/-- **CE Subspace Containment**: every codeword of `dualCode r hr` lies in the half-filling
constant-excitation subspace `ceSubspace (2 ^ (r + 1)) (2 ^ r)`. -/
theorem dualCode_codespace_le_ceSubspace (r : ℕ) (hr : 1 ≤ r) :
    (dualCode r hr).codespace ≤ ceSubspace (2 ^ (r + 1)) (2 ^ r) := by
  intro ψ hψ; rw [mem_ceSubspace_iff]; intro y hy
  have hopp : ∀ q : Fin (2 ^ r), rightHalf y q = !(leftHalf y q) := fun q ↦ by
    have hfix : Matrix.toEuclideanLin (pauliNMat 2 (fun _ ↦ false) (dualCDRZ r q)) ψ = ψ := by
      have hg := (PauliStabilizerCode.mem_codespace_iff (dualCode r hr) ψ).mp hψ
        (dualCodeGen r (Fin.natAdd (r + 1) q)) (by
          rw [dualCode_def, ofGenerators_stabilizer]
          exact Subgroup.subset_closure ⟨Fin.natAdd (r + 1) q, rfl⟩)
      simpa [dualCodeGen_natAdd, dualGenCDR_def, coe_pauliNUnitary] using hg
    exact pair_negZZ_fixes_imp (halfIdxEquiv_inl_ne_inr r q q) hfix hy
  rw [numExcited_def, Finset.card_filter, ← (halfIdxEquiv r).sum_comp, Fintype.sum_sum_type]
  have hpair : ∀ q : Fin (2 ^ r),
      (if leftHalf y q then 1 else 0) + (if rightHalf y q then 1 else 0) = 1 := fun q ↦ by
    rw [hopp q]; cases leftHalf y q <;> decide
  calc (∑ q : Fin (2 ^ r), if y (halfIdxEquiv r (Sum.inl q)) then 1 else 0) +
        (∑ q : Fin (2 ^ r), if y (halfIdxEquiv r (Sum.inr q)) then 1 else 0)
      = ∑ q : Fin (2 ^ r), ((if leftHalf y q then 1 else 0) +
          (if rightHalf y q then 1 else 0)) := by rw [← Finset.sum_add_distrib]; rfl
    _ = ∑ _q : Fin (2 ^ r), 1 := Finset.sum_congr rfl fun q _ ↦ hpair q
    _ = 2 ^ r := by simp

/-- **Exact CC Immunity**: the collective coherent unitary fixes every codeword of
`dualCode r hr`. -/
theorem dualCode_cc_immune (r : ℕ) (hr : 1 ≤ r) (halfHbar dt : ℝ)
    {ψ : QubitSpace (2 ^ (r + 1))} (hψ : ψ ∈ (dualCode r hr).codespace) :
    diagPhaseUnitary dt (intrinsicEnergy (2 ^ (r + 1)) halfHbar) ψ = ψ :=
  ccUnitary_apply_of_mem_ceSubspace (by rw [pow_succ', mul_comm]) halfHbar dt
    (dualCode_codespace_le_ceSubspace r hr hψ)

/-- **Exact CC Channel Immunity**: `ccChannel` acts as the identity on pure codewords of
`dualCode r hr`. -/
theorem dualCode_ccChannel_fixed (r : ℕ) (hr : 1 ≤ r) (halfHbar dt : ℝ)
    {ψ : QubitSpace (2 ^ (r + 1))} (hnorm : IsNormalizedState ψ)
    (hψ : ψ ∈ (dualCode r hr).codespace) :
    ccChannel (2 ^ (r + 1)) halfHbar dt (CStarMatrix.pureState ψ.ofLp) =
      CStarMatrix.pureState ψ.ofLp :=
  ccChannel_apply_of_isCEDensityMatrix halfHbar dt
    (isCEDensityMatrix_pureState hnorm (dualCode_codespace_le_ceSubspace r hr hψ))

/-- **Composite Error Containment**: on any codeword `ψ ∈ (dualCode r hr).codespace`, CC evolution
after any weight-`≤ 1` Pauli error remains in the single-site span
`Submodule.span ℂ {ψ, X_m ψ, Y_m ψ, Z_m ψ}`. -/
theorem dualCode_cc_comp_pauli_mem_span (r : ℕ) (hr : 1 ≤ r) (halfHbar dt : ℝ) (k : ZMod 4)
    {x z : Fin (2 ^ (r + 1)) → Bool} (hw : pauliWeight x z ≤ 1)
    {ψ : QubitSpace (2 ^ (r + 1))} (hψ : ψ ∈ (dualCode r hr).codespace) :
    ∃ m : Fin (2 ^ (r + 1)),
      diagPhaseUnitary dt (intrinsicEnergy (2 ^ (r + 1)) halfHbar)
          (Matrix.toEuclideanLin (pauliNMat k x z) ψ) ∈
        Submodule.span ℂ ({ψ, pauliXOp m ψ, pauliYOp m ψ, pauliZOp m ψ} :
          Set (QubitSpace (2 ^ (r + 1)))) :=
  cc_comp_pauli_mem_span (Nat.two_pow_pos (r + 1)) halfHbar dt k hw
    (dualCode_codespace_le_ceSubspace r hr hψ)

end DualExtendedHammingCode

end Papers.arxiv_2503_05249
