module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Bleiler, Shanyan Chen, Emma O'Neil,
   J. Eliot Reich, Julia Rezvani, Elijah Whitham-Powell, Ali Al-Bayaty, Jerzy Jegier, Sonia
   Yang, Marek Perkowski, "Visualizing the state space and transformations of higher order
   quantum logics via toric geometry", arXiv:2510.01455 (v3), https://arxiv.org/abs/2510.01455v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2510_01455.UniformizingGates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Universal Permutative Ternary Gate Sets, Multiplexers, and Ternary SWAP Circuits

Formalizes universal gate sets for permutative ternary quantum logic, two-qutrit controlled gates
and multiplexers, Muthukrishnan–Stroud synthesis, and ternary SWAP and phased SWAP circuits from
Sections 1.3.2, 2.1, and 2.3 of Bleiler et al. (`arXiv:2510.01455v3`), under standard Lean axioms.

## Main declarations

* `chUnitary_mul_z3Unitary_mul_chUnitary`, `chUnitary_mul_z3Unitary_inv_mul_chUnitary`,
  `chUnitary_inv_mul_z3Unitary_mul_chUnitary`, `chUnitary_mul_z3Unitary_mul_chUnitary_inv`,
  `permUnitary_mem_closure_ch_z3`, `not_permUnitary_subset_closure_singleton`,
  `exists_word_le_three_ch_z3`: single-qutrit universality of `{CH, Z₃}`, 2-gate minimality, and
  word-length `≤ 3` synthesis in `{CH, CH⁻¹, Z₃, Z₃⁻¹}`.
* `permUnitary_mem_closure_qft3Variant_conj_z3`, `sbUnitary_cube_conj_chUnitary_sq`,
  `permUnitary_mem_closure_ch_sb`, `permUnitary_mem_closure_ch_sbDagger`,
  `permUnitary_mem_closure_ch3_sb`, `commutes_swap02_of_mem_closure_ch2_sb`,
  `permUnitary_swap01_notMem_closure_ch2_sb`,
  `permUnitary_mem_closure_ch2_sbVariant_shiftPlus1`: universality of conjugated Chrestenson +
  diagonal pairs and `{CH, SB}`, `{CH, SB†}`, `{CH₃, SB}`, contrasted with `⟨CH₂, SB⟩`.
* `kroneckerUnitary`, `onFirstWire`, `onSecondWire`, `basisVec2`, `controlledFirstHom`,
  `controlledSecondHom`, `muxFirst`, `muxSecond`, `twoQutritPermUnitary`,
  `feynmanGaloisUnitary`, `ternarySwapUnitary`: Kronecker product of unitaries, two-qutrit wire
  embeddings, singly-controlled gates, ternary multiplexers, `⊕₃`, and ternary `SWAP`.
* `localChZ3Subgroup`, `mem_range_kroneckerUnitary_of_mem_localChZ3Subgroup`,
  `feynmanGaloisUnitary_notMem_localChZ3Subgroup`, `ternarySwapUnitary_notMem_localChZ3Subgroup`,
  `cz3Unitary`, `chZ3Cz3Subgroup`, `feynmanGaloisUnitary_mem_chZ3Cz3Subgroup`,
  `controlledChZ3Subgroup`, `controlledFirstHom_permUnitary_mem_controlledChZ3Subgroup`,
  `controlledSecondHom_permUnitary_mem_controlledChZ3Subgroup`: local `{CH, Z₃}` non-entanglement
  counterexamples and repaired synthesis of `⊕₃`, all `21` Muthukrishnan–Stroud gates, and `SWAP`.
* `binaryCnot12`, `binaryCnot21`, `binaryCnot12_mul_binaryCnot21_mul_binaryCnot12`, `swapMux1`,
  `swapMux2`, `swapMux3`, `swapTableW`, `swapTableX`, `swapTableY`, `swapTableZ`,
  `swapMux3_mul_swapMux2_mul_swapMux1`, `chrestensonPhasedSwapCircuit`, `phasedSwapPhase`,
  `chrestensonPhasedSwapCircuit_mulVec_basisVec2`: binary 3-CNOT `SWAP`, 3-multiplexer ternary
  `SWAP` with wire tables `W, X, Y, Z`, and 9-stage Chrestenson phased `SWAP`.

## Source correspondence

* Section 1.3.2 (`manuscript.tex`, lines 609–612):
  `controlledChZ3Subgroup`, `onFirstWire_permUnitary_mem_controlledChZ3Subgroup`,
  `onSecondWire_permUnitary_mem_controlledChZ3Subgroup`,
  `controlledFirstHom_permUnitary_mem_controlledChZ3Subgroup`,
  `controlledSecondHom_permUnitary_mem_controlledChZ3Subgroup`.
* Section 2.1 (`manuscript.tex`, lines 646–723), Figure 20, and the
  unnumbered Theorem (`manuscript.tex`, lines 663–720):
  `chUnitary_mul_z3Unitary_mul_chUnitary`, `chUnitary_mul_z3Unitary_inv_mul_chUnitary`,
  `chUnitary_inv_mul_z3Unitary_mul_chUnitary`, `chUnitary_mul_z3Unitary_mul_chUnitary_inv`,
  `permUnitary_mem_closure_ch_z3`, `not_permUnitary_subset_closure_singleton`,
  `exists_word_le_three_ch_z3`, `permUnitary_mem_closure_qft3Variant_conj_z3`,
  `permUnitary_mem_closure_ch_sb`, `permUnitary_mem_closure_ch_sbDagger`,
  `permUnitary_mem_closure_ch3_sb`, `permUnitary_swap01_notMem_closure_ch2_sb`,
  `permUnitary_mem_closure_ch2_sbVariant_shiftPlus1`.
* Section 2.3 (`manuscript.tex`, lines 749–793) and Figures 23–26:
  `binaryCnot12_mul_binaryCnot21_mul_binaryCnot12`, `feynmanGaloisUnitary_mulVec_basisVec2`,
  `swapTables_explicit`, `swapMux1_mulVec_basisVec2`, `swapMux2_mul_swapMux1_mulVec_basisVec2`,
  `swapMux3_mul_swapMux2_mul_swapMux1`, `chrestensonPhasedSwapCircuit_mulVec_basisVec2`.

## Formalization Notes

* In Section 2.1 (`manuscript.tex`, lines 663–666, `arXiv:2510.01455v3`), the theorem reads "The
  gate set `{CH, Z₃}` forms a universal generating set for permutative ternary quantum circuits",
  while its proof (lines 668–720) synthesizes the six single-qutrit permutations in `S₃`. On two
  qutrits, local single-wire `CH` and `Z₃` gates stay inside `U(3) ⊗ U(3)`
  (`mem_range_kroneckerUnitary_of_mem_localChZ3Subgroup`) and omit entangling permutative gates
  such as `⊕₃` (`feynmanGaloisUnitary_notMem_localChZ3Subgroup`) and `SWAP`
  (`ternarySwapUnitary_notMem_localChZ3Subgroup`). Adjoining `CZ₃` synthesizes `⊕₃`
  (`feynmanGaloisUnitary_mem_chZ3Cz3Subgroup`), and adjoining controlled `CH` and `Z₃` synthesizes
  all `21` Muthukrishnan–Stroud gates plus `SWAP` (`ternarySwapUnitary_mem_controlledChZ3Subgroup`).
* In Section 2.1 (`manuscript.tex`, lines 722–723, `arXiv:2510.01455v3`), `{CH, SB}`, `{CH, SB†}`,
  and `{CH₃, SB}` generate all six single-qutrit permutations, whereas `{CH₂, SB}` commutes with
  `P_{(02)}` (`commutes_swap02_of_mem_closure_ch2_sb`) and omits `P_{(01)}`
  (`permUnitary_swap01_notMem_closure_ch2_sb`); pairing `CH₂` with
  `sbVariant shiftPlus1Perm shiftPlus1Perm` restores full `S₃` universality
  (`permUnitary_mem_closure_ch2_sbVariant_shiftPlus1`).
-/

public section

noncomputable section

open Complex Matrix
open scoped Kronecker

namespace Papers.arxiv_2510_01455

/-! ### Part 1: Single-qutrit permutative universality, minimality, and uniformizing pairs -/

private theorem inv_sqrt_three_sq_C : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = (3 : ℂ)⁻¹ := by
  rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]

private theorem omegaC_pow_mul_val (x y : Fin 3) :
    omegaC ^ (x.val * y.val) = omegaC ^ (x * y).val := omegaC_pow_mod (x.val * y.val)

private theorem omegaC_pow_val_mul (x y : Fin 3) :
    omegaC ^ x.val * omegaC ^ y.val = omegaC ^ (x + y).val := by rw [← pow_add, omegaC_pow_mod]; rfl

private theorem omegaC_fin_sum (d : Fin 3) :
    (∑ x : Fin 3, omegaC ^ (x * d).val) = if d = 0 then 3 else 0 := by
  rw [Fin.sum_univ_three]; fin_cases d
  · change omegaC ^ 0 + omegaC ^ 0 + omegaC ^ 0 = 3; norm_num
  · change omegaC ^ 0 + omegaC ^ 1 + omegaC ^ 2 = 0; simpa using one_add_omegaC_add_omegaC_sq
  · change omegaC ^ 0 + omegaC ^ 2 + omegaC ^ 1 = 0
    linear_combination one_add_omegaC_add_omegaC_sq

/-- Matrix factorization `CH · Z₃ · CH = P_{(02)}` synthesizing the transposition `(02)`. -/
theorem chUnitary_mul_z3Unitary_mul_chUnitary :
    chUnitary * z3Unitary * chUnitary = permUnitary (Equiv.swap 0 2) := by
  apply Subtype.ext; rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val]
  have hz3 : (z3Unitary : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.diagonal fun (k : Fin 3) ↦ omegaC ^ k.val := by
    rw [coe_z3Unitary]; congr 1; ext k; fin_cases k <;> dsimp <;> simp
  ext i j; rw [hz3, Matrix.mul_apply, permUnitary_apply, Equiv.swap_inv]
  have hterm : ∀ k : Fin 3,
      ((chUnitary : Matrix (Fin 3) (Fin 3) ℂ) *
          Matrix.diagonal fun (m : Fin 3) ↦ omegaC ^ m.val) i k *
          (chUnitary : Matrix (Fin 3) (Fin 3) ℂ) k j =
        (3 : ℂ)⁻¹ * omegaC ^ (k * (i + j + 1)).val := fun k ↦ by
    rw [Matrix.mul_diagonal, chUnitary_apply, chUnitary_apply, one_div, Complex.ofReal_inv,
      omegaC_pow_mul_val i k, omegaC_pow_mul_val k j]
    calc ((Real.sqrt 3 : ℂ)⁻¹ * omegaC ^ (i * k).val * omegaC ^ k.val) *
            ((Real.sqrt 3 : ℂ)⁻¹ * omegaC ^ (k * j).val)
        = ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 *
            (omegaC ^ (i * k).val * omegaC ^ k.val * omegaC ^ (k * j).val) := by ring
      _ = (3 : ℂ)⁻¹ * omegaC ^ (i * k + k + k * j).val := by
            rw [inv_sqrt_three_sq_C, omegaC_pow_val_mul, omegaC_pow_val_mul]
      _ = (3 : ℂ)⁻¹ * omegaC ^ (k * (i + j + 1)).val := by congr 2; revert k i j; decide
  simp_rw [hterm, ← Finset.mul_sum, omegaC_fin_sum]
  have hiff : (i + j + 1 = 0) ↔ Equiv.swap 0 2 i = j := by clear hterm; decide +revert
  simp only [hiff]; split_ifs <;> norm_num

/-- Matrix factorization `CH · Z₃⁻¹ · CH = P_{(01)}`, derived via `(01) = (02) ∘ (12) ∘ (02)`. -/
theorem chUnitary_mul_z3Unitary_inv_mul_chUnitary :
    chUnitary * z3Unitary⁻¹ * chUnitary = permUnitary (Equiv.swap 0 1) := by
  have hperm :
      Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 * Equiv.swap 0 2 = Equiv.swap 0 1 := by decide
  have h4 : chUnitary ^ 4 = chUnitary * chUnitary ^ 2 * chUnitary := by group
  calc chUnitary * z3Unitary⁻¹ * chUnitary
      = chUnitary * z3Unitary * chUnitary ^ 4 * z3Unitary * chUnitary := by
          rw [← z3Unitary_sq_eq_inv, chUnitary_pow_four, mul_one, sq]; simp only [mul_assoc]
    _ = (chUnitary * z3Unitary * chUnitary) * chUnitary ^ 2 *
          (chUnitary * z3Unitary * chUnitary) := by rw [h4]; simp only [mul_assoc]
    _ = permUnitary (Equiv.swap 0 1) := by
          rw [chUnitary_mul_z3Unitary_mul_chUnitary, chUnitary_sq, permUnitary_mul,
            permUnitary_mul, hperm]

/-- Matrix factorization `CH⁻¹ · Z₃ · CH = P_{SHIFT+1}`, derived via `(012) = (12) ∘ (02)`. -/
theorem chUnitary_inv_mul_z3Unitary_mul_chUnitary :
    chUnitary⁻¹ * z3Unitary * chUnitary = permUnitary shiftPlus1Perm := by
  calc chUnitary⁻¹ * z3Unitary * chUnitary
      = chUnitary ^ 2 * (chUnitary * z3Unitary * chUnitary) := by
          rw [chUnitary_inv_eq_cube, pow_succ chUnitary 2]; simp only [mul_assoc]
    _ = permUnitary shiftPlus1Perm := by
          rw [chUnitary_sq, chUnitary_mul_z3Unitary_mul_chUnitary, permUnitary_mul,
            ← shiftPlus1Perm_def]

/-- Matrix factorization `CH · Z₃ · CH⁻¹ = P_{SHIFT-1}`, derived via `(021) = (02) ∘ (12)`. -/
theorem chUnitary_mul_z3Unitary_mul_chUnitary_inv :
    chUnitary * z3Unitary * chUnitary⁻¹ = permUnitary shiftMinus1Perm := by
  calc chUnitary * z3Unitary * chUnitary⁻¹
      = (chUnitary * z3Unitary * chUnitary) * chUnitary ^ 2 := by
          rw [chUnitary_inv_eq_cube, pow_succ' chUnitary 2]; simp only [mul_assoc]
    _ = permUnitary shiftMinus1Perm := by
          rw [chUnitary_mul_z3Unitary_mul_chUnitary, chUnitary_sq, permUnitary_mul,
            ← shiftMinus1Perm_def]

/-- Exhaustive enumeration of `Equiv.Perm (Fin 3)` into `1`, three swaps, and `SHIFT±1`. -/
theorem perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 0 1 ∨
      σ = shiftPlus1Perm ∨ σ = shiftMinus1Perm := by
  rw [shiftPlus1Perm_def, shiftMinus1Perm_def]; revert σ; decide

/-- Any subgroup of `U(3)` containing `P_{(01)}` and `P_{(12)}` contains all `permUnitary σ`. -/
theorem permUnitary_mem_of_swap01_swap12 {H : Subgroup (Matrix.unitaryGroup (Fin 3) ℂ)}
    (h01 : permUnitary (Equiv.swap 0 1) ∈ H) (h12 : permUnitary (Equiv.swap 1 2) ∈ H)
    (σ : Equiv.Perm (Fin 3)) : permUnitary σ ∈ H := by
  have hplus : permUnitary shiftPlus1Perm ∈ H := by
    rw [← swap_zero_one_mul_swap_one_two, ← permUnitary_mul]; exact H.mul_mem h01 h12
  have hminus : permUnitary shiftMinus1Perm ∈ H := by
    rw [← shiftPlus1Perm_inv, ← permUnitary_inv]; exact H.inv_mem hplus
  have h02 : permUnitary (Equiv.swap 0 2) ∈ H := by
    rw [← shiftPlus1Perm_conj_swap_one_two, ← permUnitary_mul, ← permUnitary_mul, ← permUnitary_inv]
    exact H.mul_mem (H.mul_mem hplus h12) (H.inv_mem hplus)
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [permUnitary_one.symm ▸ H.one_mem, h12, h02, h01, hplus, hminus]

/-- Single-qutrit permutative universality of `{CH, Z₃}` on `Equiv.Perm (Fin 3)`. -/
theorem permUnitary_mem_closure_ch_z3 (σ : Equiv.Perm (Fin 3)) :
    permUnitary σ ∈
      Subgroup.closure ({chUnitary, z3Unitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ)) := by
  let H := Subgroup.closure ({chUnitary, z3Unitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ))
  have hCH : chUnitary ∈ H := Subgroup.subset_closure (by simp)
  have hZ3 : z3Unitary ∈ H := Subgroup.subset_closure (by simp)
  refine permUnitary_mem_of_swap01_swap12 ?_ (chUnitary_sq ▸ H.pow_mem hCH 2) σ
  rw [← chUnitary_mul_z3Unitary_inv_mul_chUnitary]
  exact H.mul_mem (H.mul_mem hCH (H.inv_mem hZ3)) hCH

/-- Two-gate minimality: no single unitary `U ∈ U(3)` generates all six `permUnitary σ`. -/
theorem not_permUnitary_subset_closure_singleton (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    ¬ ∀ σ : Equiv.Perm (Fin 3),
      permUnitary σ ∈ Subgroup.closure ({U} : Set (Matrix.unitaryGroup (Fin 3) ℂ)) := by
  intro hall
  obtain ⟨m, hm⟩ := Subgroup.mem_closure_singleton.mp (hall (Equiv.swap 0 1))
  obtain ⟨n, hn⟩ := Subgroup.mem_closure_singleton.mp (hall (Equiv.swap 1 2))
  have hcomm : permUnitary (Equiv.swap (0 : Fin 3) 1) * permUnitary (Equiv.swap 1 2) =
      permUnitary (Equiv.swap 1 2) * permUnitary (Equiv.swap 0 1) := by
    rw [← hm, ← hn, ← _root_.zpow_add, add_comm m n, _root_.zpow_add]
  rw [permUnitary_mul, permUnitary_mul] at hcomm
  exact absurd (permUnitary_injective hcomm) (by decide)

/-- Every single-qutrit permutation unitary `P_σ` has word length `≤ 3` in `{CH, CH⁻¹, Z₃, Z₃⁻¹}`.
-/
theorem exists_word_le_three_ch_z3 (σ : Equiv.Perm (Fin 3)) :
    ∃ l : List (Matrix.unitaryGroup (Fin 3) ℂ), l.length ≤ 3 ∧
      (∀ g ∈ l, g ∈ ({chUnitary, chUnitary⁻¹, z3Unitary, z3Unitary⁻¹} :
        Set (Matrix.unitaryGroup (Fin 3) ℂ))) ∧ l.prod = permUnitary σ := by
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[], by decide, by simp, permUnitary_one.symm⟩
  · exact ⟨[chUnitary, chUnitary], by decide, by simp, by simp [← sq, chUnitary_sq]⟩
  · exact ⟨[chUnitary, z3Unitary, chUnitary], by decide, by simp,
      by simpa [mul_assoc] using chUnitary_mul_z3Unitary_mul_chUnitary⟩
  · exact ⟨[chUnitary, z3Unitary⁻¹, chUnitary], by decide, by simp,
      by simpa [mul_assoc] using chUnitary_mul_z3Unitary_inv_mul_chUnitary⟩
  · exact ⟨[chUnitary⁻¹, z3Unitary, chUnitary], by decide, by simp,
      by simpa [mul_assoc] using chUnitary_inv_mul_z3Unitary_mul_chUnitary⟩
  · exact ⟨[chUnitary, z3Unitary, chUnitary⁻¹], by decide, by simp,
      by simpa [mul_assoc] using chUnitary_mul_z3Unitary_mul_chUnitary_inv⟩

/-- Conjugated Chrestenson + diagonal universality for `{qft3Variant π π, P_π · Z₃ · P_π⁻¹}`. -/
theorem permUnitary_mem_closure_qft3Variant_conj_z3 (π σ : Equiv.Perm (Fin 3)) :
    permUnitary σ ∈ Subgroup.closure
      ({qft3Variant π π, permUnitary π * z3Unitary * (permUnitary π)⁻¹} :
        Set (Matrix.unitaryGroup (Fin 3) ℂ)) := by
  let S : Set (Matrix.unitaryGroup (Fin 3) ℂ) :=
    {qft3Variant π π, permUnitary π * z3Unitary * (permUnitary π)⁻¹}
  let conjHom : Matrix.unitaryGroup (Fin 3) ℂ →* Matrix.unitaryGroup (Fin 3) ℂ :=
    MulAut.conj (permUnitary π)
  have hconj_mem : ∀ {U : Matrix.unitaryGroup (Fin 3) ℂ},
      U ∈ Subgroup.closure ({chUnitary, z3Unitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ)) →
        conjHom U ∈ Subgroup.closure S := fun hU ↦ by
    induction hU using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact Subgroup.subset_closure (Or.inl (qft3Variant_def π π).symm)
      · exact Subgroup.subset_closure (Or.inr rfl)
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ ihx ihy => rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy
    | inv _ _ ihx => rw [map_inv]; exact Subgroup.inv_mem _ ihx
  have hmem := hconj_mem (permUnitary_mem_closure_ch_z3 (π⁻¹ * σ * π))
  have heq : conjHom (permUnitary (π⁻¹ * σ * π)) = permUnitary σ := by
    change permUnitary π * permUnitary (π⁻¹ * σ * π) * (permUnitary π)⁻¹ = permUnitary σ
    rw [permUnitary_inv, permUnitary_mul, permUnitary_mul]; exact congrArg permUnitary (by group)
  rwa [heq] at hmem

/-- Conjugating `CH² = P_{(12)}` by `SB³ = i • P_{(02)}` produces `P_{(01)}`. -/
theorem sbUnitary_cube_conj_chUnitary_sq :
    sbUnitary ^ 3 * chUnitary ^ 2 * (sbUnitary⁻¹) ^ 3 = permUnitary (Equiv.swap 0 1) := by
  apply Subtype.ext
  rw [inv_pow, ← Unitary.star_eq_inv, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    Unitary.coe_star, sbUnitary_cube, chUnitary_sq, star_smul, Complex.star_def, Complex.conj_I,
    ← Unitary.coe_star, star_permUnitary]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hI : -Complex.I * Complex.I = (1 : ℂ) := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hperm :
      Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 * (Equiv.swap 0 2)⁻¹ = Equiv.swap 0 1 := by decide
  rw [hI, one_smul, ← Matrix.UnitaryGroup.mul_val, ← Matrix.UnitaryGroup.mul_val,
    permUnitary_mul, permUnitary_mul, hperm]

/-- Uniformizing-pair universality of `{CH, SB}` on single-qutrit permutations. -/
theorem permUnitary_mem_closure_ch_sb (σ : Equiv.Perm (Fin 3)) :
    permUnitary σ ∈
      Subgroup.closure ({chUnitary, sbUnitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ)) := by
  let H := Subgroup.closure ({chUnitary, sbUnitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ))
  have hCH : chUnitary ∈ H := Subgroup.subset_closure (by simp)
  have hSB : sbUnitary ∈ H := Subgroup.subset_closure (by simp)
  refine permUnitary_mem_of_swap01_swap12 ?_ (chUnitary_sq ▸ H.pow_mem hCH 2) σ
  rw [← sbUnitary_cube_conj_chUnitary_sq]
  exact H.mul_mem (H.mul_mem (H.pow_mem hSB 3) (H.pow_mem hCH 2)) (H.pow_mem (H.inv_mem hSB) 3)

/-- Uniformizing-pair universality of `{CH, SB†}` on single-qutrit permutations. -/
theorem permUnitary_mem_closure_ch_sbDagger (σ : Equiv.Perm (Fin 3)) :
    permUnitary σ ∈
      Subgroup.closure ({chUnitary, sbDaggerUnitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ)) := by
  have heq :
      Subgroup.closure ({chUnitary, sbDaggerUnitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ)) =
        Subgroup.closure ({chUnitary, sbUnitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ)) := by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
    · rintro x (rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · rw [sbDaggerUnitary_eq_inv]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    · rintro x (rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · rw [show sbUnitary = sbDaggerUnitary⁻¹ by rw [sbDaggerUnitary_eq_inv, inv_inv]]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
  rw [heq]; exact permUnitary_mem_closure_ch_sb σ

/-- Uniformizing-pair universality of `{CH₃, SB}` on single-qutrit permutations. -/
theorem permUnitary_mem_closure_ch3_sb (σ : Equiv.Perm (Fin 3)) :
    permUnitary σ ∈
      Subgroup.closure ({ch3Unitary, sbUnitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ)) := by
  let H := Subgroup.closure ({ch3Unitary, sbUnitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ))
  have hCH3 : ch3Unitary ∈ H := Subgroup.subset_closure (by simp)
  have hSB : sbUnitary ∈ H := Subgroup.subset_closure (by simp)
  have h01 : permUnitary (Equiv.swap 0 1) ∈ H := ch3Unitary_sq ▸ H.pow_mem hCH3 2
  refine permUnitary_mem_of_swap01_swap12 h01 ?_ σ
  have hconj := sbUnitary_conj_permUnitary (Equiv.swap 0 1)
  have hperm :
      Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * Equiv.swap 0 2 = Equiv.swap 1 2 := by decide
  rw [sbDaggerUnitary_eq_inv, hperm] at hconj
  exact hconj ▸ H.mul_mem (H.mul_mem hSB h01) (H.inv_mem hSB)

/-- Centralizer obstruction: every unitary in `Subgroup.closure {CH₂, SB}` commutes with `P_{(02)}`.
-/
theorem commutes_swap02_of_mem_closure_ch2_sb {U : Matrix.unitaryGroup (Fin 3) ℂ}
    (hU : U ∈ Subgroup.closure ({ch2Unitary, sbUnitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ))) :
    U * permUnitary (Equiv.swap 0 2) = permUnitary (Equiv.swap 0 2) * U := by
  induction hU using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [← ch2Unitary_sq, sq, mul_assoc]
    · have hconj := sbUnitary_conj_permUnitary (Equiv.swap 0 2)
      have h02 :
          Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 2 * Equiv.swap 0 2 = Equiv.swap 0 2 := by decide
      rwa [sbDaggerUnitary_eq_inv, h02, mul_inv_eq_iff_eq_mul] at hconj
  | one => simp
  | mul x y _ _ ihx ihy =>
    calc x * y * permUnitary (Equiv.swap 0 2)
        = x * (permUnitary (Equiv.swap 0 2) * y) := by rw [mul_assoc, ihy]
      _ = permUnitary (Equiv.swap 0 2) * (x * y) := by rw [← mul_assoc, ihx, mul_assoc]
  | inv x _ ihx =>
    calc x⁻¹ * permUnitary (Equiv.swap 0 2)
        = x⁻¹ * (permUnitary (Equiv.swap 0 2) * x) * x⁻¹ := by group
      _ = permUnitary (Equiv.swap 0 2) * x⁻¹ := by rw [← ihx]; group

/-- The transposition `P_{(01)}` does not belong to `Subgroup.closure {CH₂, SB}`. -/
theorem permUnitary_swap01_notMem_closure_ch2_sb :
    permUnitary (Equiv.swap 0 1) ∉
      Subgroup.closure ({ch2Unitary, sbUnitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ)) := by
  intro hmem
  have hcomm := commutes_swap02_of_mem_closure_ch2_sb hmem
  rw [permUnitary_mul, permUnitary_mul] at hcomm
  exact absurd (permUnitary_injective hcomm) (by decide)

/-- Pairing `CH₂` with `sbVariant shiftPlus1Perm shiftPlus1Perm` generates all `permUnitary σ`. -/
theorem permUnitary_mem_closure_ch2_sbVariant_shiftPlus1 (σ : Equiv.Perm (Fin 3)) :
    permUnitary σ ∈ Subgroup.closure
      ({ch2Unitary, sbVariant shiftPlus1Perm shiftPlus1Perm} :
        Set (Matrix.unitaryGroup (Fin 3) ℂ)) := by
  let H := Subgroup.closure
    ({ch2Unitary, sbVariant shiftPlus1Perm shiftPlus1Perm} : Set (Matrix.unitaryGroup (Fin 3) ℂ))
  have hCH2 : ch2Unitary ∈ H := Subgroup.subset_closure (by simp)
  have hSB' : sbVariant shiftPlus1Perm shiftPlus1Perm ∈ H := Subgroup.subset_closure (by simp)
  have h02 : permUnitary (Equiv.swap 0 2) ∈ H := ch2Unitary_sq ▸ H.pow_mem hCH2 2
  have h12 : permUnitary (Equiv.swap 1 2) ∈ H := by
    have hconj := sbVariant_conj_permUnitary shiftPlus1Perm shiftPlus1Perm (Equiv.swap 0 2)
    have hperm :
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 * (Equiv.swap 0 1)⁻¹ = Equiv.swap 1 2 := by
      decide
    rw [shiftPlus1Perm_conj_swap_zero_two, hperm] at hconj
    exact hconj ▸ H.mul_mem (H.mul_mem hSB' h02) (H.inv_mem hSB')
  have h01 : permUnitary (Equiv.swap 0 1) ∈ H := by
    have hperm :
        Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 * Equiv.swap 0 2 = Equiv.swap 0 1 := by decide
    rw [← hperm, ← permUnitary_mul, ← permUnitary_mul]; exact H.mul_mem (H.mul_mem h02 h12) h02
  exact permUnitary_mem_of_swap01_swap12 h01 h12 σ

/-! ### Part 2: Two-qutrit unitaries, multiplexers, local counterexamples, and 21-gate synthesis -/

section KroneckerUnitary
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem kroneckerMap_mem_unitaryGroup
    (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ) :
    Matrix.kroneckerMap (· * ·) (U : Matrix m m ℂ) (V : Matrix n n ℂ) ∈
      Matrix.unitaryGroup (m × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change star ((U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ)) *
      ((U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ)) = 1
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.star_eq_conjTranspose,
    ← Matrix.star_eq_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.UnitaryGroup.star_mul_self,
    Matrix.UnitaryGroup.star_mul_self, Matrix.one_kronecker_one]

/-- Kronecker tensor product `U ⊗ₖ V` of two unitary matrices in `U(m × n)`. -/
def kroneckerUnitary (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ) :
    Matrix.unitaryGroup (m × n) ℂ :=
  ⟨Matrix.kroneckerMap (· * ·) (U : Matrix m m ℂ) (V : Matrix n n ℂ),
    kroneckerMap_mem_unitaryGroup U V⟩

theorem coe_kroneckerUnitary (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ) :
    (kroneckerUnitary U V : Matrix (m × n) (m × n) ℂ) =
      Matrix.kroneckerMap (· * ·) (U : Matrix m m ℂ) (V : Matrix n n ℂ) := by rfl
@[simp] theorem kroneckerUnitary_apply (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ)
    (p q : m × n) :
    (kroneckerUnitary U V : Matrix (m × n) (m × n) ℂ) p q =
      (U : Matrix m m ℂ) p.1 q.1 * (V : Matrix n n ℂ) p.2 q.2 := by rfl
@[simp] theorem kroneckerUnitary_one :
    kroneckerUnitary (1 : Matrix.unitaryGroup m ℂ) (1 : Matrix.unitaryGroup n ℂ) = 1 :=
  Subtype.ext Matrix.one_kronecker_one
@[simp] theorem kroneckerUnitary_mul (U₁ U₂ : Matrix.unitaryGroup m ℂ)
    (V₁ V₂ : Matrix.unitaryGroup n ℂ) :
    kroneckerUnitary U₁ V₁ * kroneckerUnitary U₂ V₂ = kroneckerUnitary (U₁ * U₂) (V₁ * V₂) :=
  Subtype.ext (Matrix.mul_kronecker_mul (U₁ : Matrix m m ℂ) (U₂ : Matrix m m ℂ)
    (V₁ : Matrix n n ℂ) (V₂ : Matrix n n ℂ)).symm
@[simp] theorem kroneckerUnitary_inv (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ) :
    (kroneckerUnitary U V)⁻¹ = kroneckerUnitary U⁻¹ V⁻¹ :=
  inv_eq_of_mul_eq_one_right (by
    rw [kroneckerUnitary_mul, mul_inv_cancel, mul_inv_cancel, kroneckerUnitary_one])

/-- `2 × 2` Kronecker minor identity obstructing entangling gates from `kroneckerUnitary`. -/
theorem kroneckerUnitary_minor_eq (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ)
    (a₁ a₂ c₁ c₂ : m) (b₁ b₂ d₁ d₂ : n) :
    (kroneckerUnitary U V : Matrix (m × n) (m × n) ℂ) (a₁, b₁) (c₁, d₁) *
      (kroneckerUnitary U V : Matrix (m × n) (m × n) ℂ) (a₂, b₂) (c₂, d₂) =
    (kroneckerUnitary U V : Matrix (m × n) (m × n) ℂ) (a₁, b₂) (c₁, d₂) *
      (kroneckerUnitary U V : Matrix (m × n) (m × n) ℂ) (a₂, b₁) (c₂, d₁) := by
  simp only [kroneckerUnitary_apply]; ring
end KroneckerUnitary

/-- Group homomorphism `U ↦ U ⊗ₖ I` applying a single-qutrit unitary to the first (top) wire. -/
def onFirstWire : Matrix.unitaryGroup (Fin 3) ℂ →* Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ where
  toFun U := kroneckerUnitary U 1
  map_one' := kroneckerUnitary_one
  map_mul' _ _ := by rw [kroneckerUnitary_mul, one_mul]

/-- Group homomorphism `V ↦ I ⊗ₖ V` applying a single-qutrit unitary to the second (bottom) wire. -/
def onSecondWire : Matrix.unitaryGroup (Fin 3) ℂ →* Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ where
  toFun V := kroneckerUnitary 1 V
  map_one' := kroneckerUnitary_one
  map_mul' _ _ := by rw [kroneckerUnitary_mul, one_mul]

theorem onFirstWire_eq_kroneckerUnitary (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    onFirstWire U = kroneckerUnitary U 1 := by rfl
theorem onSecondWire_eq_kroneckerUnitary (V : Matrix.unitaryGroup (Fin 3) ℂ) :
    onSecondWire V = kroneckerUnitary 1 V := by rfl
@[simp] theorem onFirstWire_apply (U : Matrix.unitaryGroup (Fin 3) ℂ) (p q : Fin 3 × Fin 3) :
    (onFirstWire U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) p q =
      (U : Matrix (Fin 3) (Fin 3) ℂ) p.1 q.1 * if p.2 = q.2 then 1 else 0 := by
  rw [onFirstWire_eq_kroneckerUnitary, kroneckerUnitary_apply, Matrix.UnitaryGroup.one_apply,
    Matrix.one_apply]
@[simp] theorem onSecondWire_apply (V : Matrix.unitaryGroup (Fin 3) ℂ) (p q : Fin 3 × Fin 3) :
    (onSecondWire V : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) p q =
      (if p.1 = q.1 then 1 else 0) * (V : Matrix (Fin 3) (Fin 3) ℂ) p.2 q.2 := by
  rw [onSecondWire_eq_kroneckerUnitary, kroneckerUnitary_apply, Matrix.UnitaryGroup.one_apply,
    Matrix.one_apply]

/-- Product `(U ⊗ₖ I) * (I ⊗ₖ V) = U ⊗ₖ V`. -/
theorem onFirstWire_mul_onSecondWire (U V : Matrix.unitaryGroup (Fin 3) ℂ) :
    onFirstWire U * onSecondWire V = kroneckerUnitary U V := by
  rw [onFirstWire_eq_kroneckerUnitary, onSecondWire_eq_kroneckerUnitary, kroneckerUnitary_mul,
    mul_one, one_mul]

/-- Tensor product `(u ⊗ v) (i, j) = u i * v j` of two single-qutrit state vectors. -/
def vec2 (u v : Fin 3 → ℂ) : Fin 3 × Fin 3 → ℂ := fun p ↦ u p.1 * v p.2
@[simp] theorem vec2_apply (u v : Fin 3 → ℂ) (p : Fin 3 × Fin 3) :
    vec2 u v p = u p.1 * v p.2 := by rfl

/-- Two-qutrit computational basis state `|a, b⟩` in `Fin 3 × Fin 3 → ℂ`. -/
def basisVec2 (a b : Fin 3) : Fin 3 × Fin 3 → ℂ := Pi.single (a, b) 1
theorem basisVec2_def (a b : Fin 3) : basisVec2 a b = Pi.single (a, b) 1 := by rfl
@[simp] theorem basisVec2_apply (a b : Fin 3) (p : Fin 3 × Fin 3) :
    basisVec2 a b p = if p = (a, b) then 1 else 0 := Pi.single_apply (a, b) (1 : ℂ) p
@[simp] theorem vec2_basisVec_eq_basisVec2 (a b : Fin 3) :
    vec2 (basisVec a) (basisVec b) = basisVec2 a b := by
  ext ⟨i, j⟩; by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj]

private theorem vec2_smul_left (c : ℂ) (u v : Fin 3 → ℂ) : vec2 (c • u) v = c • vec2 u v := by
  ext p; simp [mul_assoc]
private theorem vec2_smul_right (c : ℂ) (u v : Fin 3 → ℂ) : vec2 u (c • v) = c • vec2 u v := by
  ext p; simp [mul_left_comm]
private theorem vec2_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 3 → ℂ) (v : Fin 3 → ℂ) :
    vec2 (∑ x ∈ s, f x) v = ∑ x ∈ s, vec2 (f x) v := by
  ext p; simp [Finset.sum_apply, Finset.sum_mul]
private theorem vec2_sum_right {ι : Type*} (s : Finset ι) (u : Fin 3 → ℂ) (g : ι → Fin 3 → ℂ) :
    vec2 u (∑ x ∈ s, g x) = ∑ x ∈ s, vec2 u (g x) := by
  ext p; simp [Finset.sum_apply, Finset.mul_sum]

@[simp] theorem kroneckerUnitary_mulVec_vec2 (U V : Matrix.unitaryGroup (Fin 3) ℂ)
    (u v : Fin 3 → ℂ) :
    (kroneckerUnitary U V : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ vec2 u v =
      vec2 ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u) ((V : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v) := by
  ext ⟨i, j⟩; simp only [Matrix.mulVec, dotProduct, kroneckerUnitary_apply, vec2_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem onFirstWire_mulVec_vec2 (U : Matrix.unitaryGroup (Fin 3) ℂ) (u v : Fin 3 → ℂ) :
    (onFirstWire U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ vec2 u v =
      vec2 ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u) v := by
  rw [onFirstWire_eq_kroneckerUnitary, kroneckerUnitary_mulVec_vec2, Matrix.UnitaryGroup.one_val,
    Matrix.one_mulVec]
@[simp] theorem onSecondWire_mulVec_vec2 (V : Matrix.unitaryGroup (Fin 3) ℂ) (u v : Fin 3 → ℂ) :
    (onSecondWire V : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ vec2 u v =
      vec2 u ((V : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v) := by
  rw [onSecondWire_eq_kroneckerUnitary, kroneckerUnitary_mulVec_vec2, Matrix.UnitaryGroup.one_val,
    Matrix.one_mulVec]

/-- Extensionality of two-qutrit unitaries on computational basis states `basisVec2 a b`. -/
theorem unitaryGroup_ext_basisVec2 {W₁ W₂ : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ}
    (h : ∀ a b : Fin 3,
      (W₁ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
        (W₂ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b) : W₁ = W₂ := by
  apply Subtype.ext; ext ⟨i, j⟩ ⟨a, b⟩
  simpa [basisVec2_def, Matrix.mulVec_single_one] using congrFun (h a b) (i, j)

private def blockDiagFirstMat (F : Fin 3 → Matrix.unitaryGroup (Fin 3) ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then (F p.1 : Matrix (Fin 3) (Fin 3) ℂ) p.2 q.2 else 0

private theorem blockDiagFirstMat_mul (F G : Fin 3 → Matrix.unitaryGroup (Fin 3) ℂ) :
    blockDiagFirstMat F * blockDiagFirstMat G = blockDiagFirstMat (F * G) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, blockDiagFirstMat, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hij : i₁ = j₁
  · subst hij; rw [Finset.sum_eq_single i₁ (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    simp [Matrix.mul_apply]
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hik : i₁ = k
    · subst hik; simp [hij]
    · simp [hik]

private theorem blockDiagFirstMat_one :
    blockDiagFirstMat 1 = (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [blockDiagFirstMat, Matrix.of_apply, Pi.one_apply, Matrix.UnitaryGroup.one_apply,
    Matrix.one_apply, Prod.mk.injEq]; split_ifs <;> simp_all

private theorem blockDiagFirstMat_star (F : Fin 3 → Matrix.unitaryGroup (Fin 3) ℂ) :
    star (blockDiagFirstMat F) = blockDiagFirstMat F⁻¹ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.star_apply, blockDiagFirstMat, Matrix.of_apply, Pi.inv_apply,
    ← Unitary.star_eq_inv, Unitary.coe_star]
  by_cases h : i₁ = j₁
  · subst h; simp
  · simp [h, Ne.symm h]

private def blockDiagFirstHom :
    (Fin 3 → Matrix.unitaryGroup (Fin 3) ℂ) →* Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ where
  toFun F := ⟨blockDiagFirstMat F, by
    rw [Unitary.mem_iff, blockDiagFirstMat_star, blockDiagFirstMat_mul, blockDiagFirstMat_mul,
      inv_mul_cancel, mul_inv_cancel, blockDiagFirstMat_one]; exact ⟨rfl, rfl⟩⟩
  map_one' := Subtype.ext blockDiagFirstMat_one
  map_mul' F G := Subtype.ext (blockDiagFirstMat_mul F G).symm

/-- Group homomorphism mapping `U ∈ U(3)` to the gate controlled by wire `1 = |c⟩` on wire `2`. -/
def controlledFirstHom (c : Fin 3) :
    Matrix.unitaryGroup (Fin 3) ℂ →* Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ where
  toFun U := blockDiagFirstHom (fun i ↦ if i = c then U else 1)
  map_one' := by
    rw [show (fun i : Fin 3 ↦ if i = c then (1 : Matrix.unitaryGroup (Fin 3) ℂ) else 1) = 1 by
      ext i; split_ifs <;> rfl, map_one]
  map_mul' U V := by
    rw [show (fun i : Fin 3 ↦ if i = c then U * V else 1) =
        (fun i ↦ if i = c then U else 1) * (fun i ↦ if i = c then V else 1) by
      ext i; simp only [Pi.mul_apply]; split_ifs <;> simp, map_mul]

@[simp] theorem controlledFirstHom_apply (c : Fin 3) (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (p q : Fin 3 × Fin 3) :
    (controlledFirstHom c U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) p q =
      if p.1 = q.1 then
        if p.1 = c then (U : Matrix (Fin 3) (Fin 3) ℂ) p.2 q.2 else if p.2 = q.2 then 1 else 0
      else 0 := by
  change blockDiagFirstMat (fun i ↦ if i = c then U else 1) p q = _
  simp only [blockDiagFirstMat, Matrix.of_apply]; split_ifs <;> simp [*]

@[simp] theorem controlledFirstHom_mulVec_vec2_basisVec (c : Fin 3)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (a : Fin 3) (v : Fin 3 → ℂ) :
    (controlledFirstHom c U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ vec2 (basisVec a) v =
      vec2 (basisVec a) (if a = c then (U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v else v) := by
  ext ⟨i₁, i₂⟩
  simp only [Matrix.mulVec, dotProduct, controlledFirstHom_apply, vec2_apply, basisVec_apply,
    Fintype.sum_prod_type]
  by_cases hia : i₁ = a
  · subst hia; rw [Finset.sum_eq_single i₁ (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases hac : i₁ = c
    · subst hac; simp only [↓reduceIte, one_mul]; rfl
    · simp only [hac, ↓reduceIte, one_mul, ite_mul, zero_mul]
      rw [Finset.sum_eq_single i₂ (fun l _ hl ↦ by simp [hl.symm]) (by simp)]; simp
  · simp only [hia, ↓reduceIte, zero_mul]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hik : i₁ = k
    · subst hik; simp [hia]
    · simp [hik]

@[simp] theorem controlledFirstHom_mulVec_basisVec2 (c : Fin 3) (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (a b : Fin 3) :
    (controlledFirstHom c U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      if a = c then vec2 (basisVec a) ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec b)
      else basisVec2 a b := by
  rw [← vec2_basisVec_eq_basisVec2, controlledFirstHom_mulVec_vec2_basisVec]; split_ifs <;> rfl
theorem controlledFirstHom_permUnitary_mulVec_basisVec2 (c : Fin 3) (σ : Equiv.Perm (Fin 3))
    (a b : Fin 3) :
    (controlledFirstHom c (permUnitary σ) :
        Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      basisVec2 a (if a = c then σ b else b) := by
  rw [controlledFirstHom_mulVec_basisVec2, permUnitary_mul_vec, vec2_basisVec_eq_basisVec2]
  split_ifs <;> rfl

/-- Two-qutrit permutation unitary `P_π` associated to `π : Equiv.Perm (Fin 3 × Fin 3)`. -/
def twoQutritPermUnitary (π : Equiv.Perm (Fin 3 × Fin 3)) :
    Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ := Matrix.permutationUnitary π
theorem twoQutritPermUnitary_apply (π : Equiv.Perm (Fin 3 × Fin 3)) (p q : Fin 3 × Fin 3) :
    (twoQutritPermUnitary π : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) p q =
      if π⁻¹ p = q then 1 else 0 := by
  rw [twoQutritPermUnitary, Matrix.coe_permutationUnitary, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply]; simp
@[simp] theorem twoQutritPermUnitary_one :
    twoQutritPermUnitary (1 : Equiv.Perm (Fin 3 × Fin 3)) = 1 := map_one Matrix.permutationUnitary
@[simp] theorem twoQutritPermUnitary_mul (π₁ π₂ : Equiv.Perm (Fin 3 × Fin 3)) :
    twoQutritPermUnitary π₁ * twoQutritPermUnitary π₂ = twoQutritPermUnitary (π₁ * π₂) :=
  (map_mul Matrix.permutationUnitary π₁ π₂).symm
@[simp] theorem twoQutritPermUnitary_inv (π : Equiv.Perm (Fin 3 × Fin 3)) :
    (twoQutritPermUnitary π)⁻¹ = twoQutritPermUnitary π⁻¹ :=
  (map_inv Matrix.permutationUnitary π).symm
@[simp] theorem twoQutritPermUnitary_mulVec_basisVec2 (π : Equiv.Perm (Fin 3 × Fin 3))
    (a b : Fin 3) :
    (twoQutritPermUnitary π : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      basisVec2 (π (a, b)).1 (π (a, b)).2 := by
  ext p; rw [basisVec2_def, Matrix.mulVec_single_one, Matrix.col_apply, twoQutritPermUnitary_apply,
    basisVec2_apply, Prod.mk.eta]
  change (if π.symm p = (a, b) then (1 : ℂ) else 0) = if p = π (a, b) then 1 else 0
  simp only [Equiv.symm_apply_eq]

/-- Two-qutrit `SWAP` unitary mapping `|a, b⟩ ↦ |b, a⟩`. -/
def ternarySwapUnitary : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
  twoQutritPermUnitary (Equiv.prodComm (Fin 3) (Fin 3))
@[simp] theorem ternarySwapUnitary_mulVec_basisVec2 (a b : Fin 3) :
    (ternarySwapUnitary : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      basisVec2 b a := by simp [ternarySwapUnitary]
private theorem prodComm_fin3_inv :
    (Equiv.prodComm (Fin 3) (Fin 3))⁻¹ = Equiv.prodComm (Fin 3) (Fin 3) := by ext ⟨_, _⟩ <;> rfl
@[simp] theorem ternarySwapUnitary_inv : ternarySwapUnitary⁻¹ = ternarySwapUnitary := by
  rw [ternarySwapUnitary, twoQutritPermUnitary_inv, prodComm_fin3_inv]
@[simp] theorem ternarySwapUnitary_mul_self : ternarySwapUnitary * ternarySwapUnitary = 1 := by
  rw [ternarySwapUnitary, twoQutritPermUnitary_mul,
    show Equiv.prodComm (Fin 3) (Fin 3) * Equiv.prodComm (Fin 3) (Fin 3) = 1 by ext ⟨_, _⟩ <;> rfl,
    twoQutritPermUnitary_one]
@[simp] theorem ternarySwapUnitary_mulVec_vec2 (u v : Fin 3 → ℂ) :
    (ternarySwapUnitary : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ vec2 u v = vec2 v u := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, ternarySwapUnitary, twoQutritPermUnitary_apply,
    prodComm_fin3_inv, Equiv.prodComm_apply, Prod.swap_prod_mk, vec2_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (j, i) (fun q _ hq ↦ by simp [Ne.symm hq]) (by simp)]; simp [mul_comm]

/-- Group homomorphism mapping `U ∈ U(3)` to the gate controlled by wire `2 = |c⟩` on wire `1`. -/
def controlledSecondHom (c : Fin 3) :
    Matrix.unitaryGroup (Fin 3) ℂ →* Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
  (MulAut.conj ternarySwapUnitary).toMonoidHom.comp (controlledFirstHom c)

/-- Conjugating `controlledFirstHom c U` by `ternarySwapUnitary` gives `controlledSecondHom c U`. -/
theorem ternarySwapUnitary_conj_controlledFirstHom (c : Fin 3)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    ternarySwapUnitary * controlledFirstHom c U * ternarySwapUnitary⁻¹ =
      controlledSecondHom c U := by rfl

@[simp] theorem controlledSecondHom_mulVec_vec2_basisVec (c : Fin 3)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (u : Fin 3 → ℂ) (b : Fin 3) :
    (controlledSecondHom c U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ vec2 u (basisVec b) =
      vec2 (if b = c then (U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u else u) (basisVec b) := by
  rw [← ternarySwapUnitary_conj_controlledFirstHom, ternarySwapUnitary_inv,
    Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ternarySwapUnitary_mulVec_vec2,
    controlledFirstHom_mulVec_vec2_basisVec, ternarySwapUnitary_mulVec_vec2]
@[simp] theorem controlledSecondHom_mulVec_basisVec2 (c : Fin 3)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (a b : Fin 3) :
    (controlledSecondHom c U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      if b = c then vec2 ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec a) (basisVec b)
      else basisVec2 a b := by
  rw [← vec2_basisVec_eq_basisVec2, controlledSecondHom_mulVec_vec2_basisVec]; split_ifs <;> rfl
@[simp] theorem controlledSecondHom_apply (c : Fin 3) (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (p q : Fin 3 × Fin 3) :
    (controlledSecondHom c U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) p q =
      if p.2 = q.2 then
        if p.2 = c then (U : Matrix (Fin 3) (Fin 3) ℂ) p.1 q.1 else if p.1 = q.1 then 1 else 0
      else 0 := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  have hcol := congrFun (controlledSecondHom_mulVec_basisVec2 c U q₁ q₂) (p₁, p₂)
  rw [basisVec2_def, Matrix.mulVec_single_one, Matrix.col_apply] at hcol; rw [hcol]
  by_cases hq : q₂ = c
  · subst hq
    by_cases h2 : p₂ = q₂
    · subst h2; simp [basisVec_def]
    · simp [h2]
  · by_cases h2 : p₂ = q₂ <;> by_cases h1 : p₁ = q₁ <;> simp [hq, h2, h1]
theorem controlledSecondHom_permUnitary_mulVec_basisVec2 (c : Fin 3) (σ : Equiv.Perm (Fin 3))
    (a b : Fin 3) :
    (controlledSecondHom c (permUnitary σ) :
        Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      basisVec2 (if b = c then σ a else a) b := by
  rw [controlledSecondHom_mulVec_basisVec2, permUnitary_mul_vec, vec2_basisVec_eq_basisVec2]
  split_ifs <;> rfl

/-- Conjugating `controlledFirstHom c U` by `onSecondWire V` conjugates target `U` by `V`. -/
theorem onSecondWire_conj_controlledFirstHom (V U : Matrix.unitaryGroup (Fin 3) ℂ) (c : Fin 3) :
    onSecondWire V * controlledFirstHom c U * (onSecondWire V)⁻¹ =
      controlledFirstHom c (V * U * V⁻¹) := by
  refine unitaryGroup_ext_basisVec2 fun a b ↦ ?_
  rw [← map_inv, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← vec2_basisVec_eq_basisVec2,
    onSecondWire_mulVec_vec2, controlledFirstHom_mulVec_vec2_basisVec,
    onSecondWire_mulVec_vec2, controlledFirstHom_mulVec_vec2_basisVec]
  by_cases hac : a = c
  · subst hac; simp only [↓reduceIte, Matrix.mulVec_mulVec]
    rw [← Matrix.UnitaryGroup.mul_val, ← Matrix.UnitaryGroup.mul_val, mul_assoc]
  · simp only [hac, ↓reduceIte, Matrix.mulVec_mulVec]
    rw [← Matrix.UnitaryGroup.mul_val, mul_inv_cancel, Matrix.UnitaryGroup.one_val,
      Matrix.one_mulVec]

/-- Conjugating `controlledSecondHom c U` by `onFirstWire V` conjugates target `U` by `V`. -/
theorem onFirstWire_conj_controlledSecondHom (V U : Matrix.unitaryGroup (Fin 3) ℂ) (c : Fin 3) :
    onFirstWire V * controlledSecondHom c U * (onFirstWire V)⁻¹ =
      controlledSecondHom c (V * U * V⁻¹) := by
  refine unitaryGroup_ext_basisVec2 fun a b ↦ ?_
  rw [← map_inv, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← vec2_basisVec_eq_basisVec2,
    onFirstWire_mulVec_vec2, controlledSecondHom_mulVec_vec2_basisVec,
    onFirstWire_mulVec_vec2, controlledSecondHom_mulVec_vec2_basisVec]
  by_cases hbc : b = c
  · subst hbc; simp only [↓reduceIte, Matrix.mulVec_mulVec]
    rw [← Matrix.UnitaryGroup.mul_val, ← Matrix.UnitaryGroup.mul_val, mul_assoc]
  · simp only [hbc, ↓reduceIte, Matrix.mulVec_mulVec]
    rw [← Matrix.UnitaryGroup.mul_val, mul_inv_cancel, Matrix.UnitaryGroup.one_val,
      Matrix.one_mulVec]

/-- Conjugating `controlledFirstHom c U` by `onFirstWire (permUnitary σ)` shifts `c` to `σ c`. -/
theorem onFirstWire_permUnitary_conj_controlledFirstHom
    (σ : Equiv.Perm (Fin 3)) (c : Fin 3) (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    onFirstWire (permUnitary σ) * controlledFirstHom c U * (onFirstWire (permUnitary σ))⁻¹ =
      controlledFirstHom (σ c) U := by
  refine unitaryGroup_ext_basisVec2 fun a b ↦ ?_
  have hinv : σ (σ⁻¹ a) = a := σ.apply_symm_apply a
  have hiff : (σ⁻¹ a = c) ↔ (a = σ c) := Equiv.symm_apply_eq σ
  rw [← map_inv, permUnitary_inv, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← vec2_basisVec_eq_basisVec2,
    onFirstWire_mulVec_vec2, permUnitary_mul_vec, controlledFirstHom_mulVec_vec2_basisVec,
    onFirstWire_mulVec_vec2, permUnitary_mul_vec, hinv, controlledFirstHom_mulVec_vec2_basisVec]
  simp only [hiff]

/-- Conjugating `controlledSecondHom c U` by `onSecondWire (permUnitary σ)` shifts `c` to `σ c`. -/
theorem onSecondWire_permUnitary_conj_controlledSecondHom
    (σ : Equiv.Perm (Fin 3)) (c : Fin 3) (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    onSecondWire (permUnitary σ) * controlledSecondHom c U * (onSecondWire (permUnitary σ))⁻¹ =
      controlledSecondHom (σ c) U := by
  refine unitaryGroup_ext_basisVec2 fun a b ↦ ?_
  have hinv : σ (σ⁻¹ b) = b := σ.apply_symm_apply b
  have hiff : (σ⁻¹ b = c) ↔ (b = σ c) := Equiv.symm_apply_eq σ
  rw [← map_inv, permUnitary_inv, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← vec2_basisVec_eq_basisVec2,
    onSecondWire_mulVec_vec2, permUnitary_mul_vec, controlledSecondHom_mulVec_vec2_basisVec,
    onSecondWire_mulVec_vec2, permUnitary_mul_vec, hinv, controlledSecondHom_mulVec_vec2_basisVec]
  simp only [hiff]

/-- Two-qutrit multiplexer controlled by wire `1` applying `U₀, U₁, U₂` on wire `2`. -/
def muxFirst (U₀ U₁ U₂ : Matrix.unitaryGroup (Fin 3) ℂ) :
    Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
  controlledFirstHom 0 U₀ * controlledFirstHom 1 U₁ * controlledFirstHom 2 U₂
theorem muxFirst_def (U₀ U₁ U₂ : Matrix.unitaryGroup (Fin 3) ℂ) :
    muxFirst U₀ U₁ U₂ =
      controlledFirstHom 0 U₀ * controlledFirstHom 1 U₁ * controlledFirstHom 2 U₂ := by rfl

/-- Two-qutrit multiplexer controlled by wire `2` applying `U₀, U₁, U₂` on wire `1`. -/
def muxSecond (U₀ U₁ U₂ : Matrix.unitaryGroup (Fin 3) ℂ) :
    Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
  controlledSecondHom 0 U₀ * controlledSecondHom 1 U₁ * controlledSecondHom 2 U₂
theorem muxSecond_def (U₀ U₁ U₂ : Matrix.unitaryGroup (Fin 3) ℂ) :
    muxSecond U₀ U₁ U₂ =
      controlledSecondHom 0 U₀ * controlledSecondHom 1 U₁ * controlledSecondHom 2 U₂ := by rfl

@[simp] theorem muxFirst_mulVec_basisVec2 (U₀ U₁ U₂ : Matrix.unitaryGroup (Fin 3) ℂ)
    (a b : Fin 3) :
    (muxFirst U₀ U₁ U₂ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      vec2 (basisVec a) ((![U₀, U₁, U₂] a : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec b) := by
  rw [muxFirst_def, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← vec2_basisVec_eq_basisVec2]
  fin_cases a <;> simp
@[simp] theorem muxSecond_mulVec_basisVec2 (U₀ U₁ U₂ : Matrix.unitaryGroup (Fin 3) ℂ)
    (a b : Fin 3) :
    (muxSecond U₀ U₁ U₂ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      vec2 ((![U₀, U₁, U₂] b : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec a) (basisVec b) := by
  rw [muxSecond_def, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← vec2_basisVec_eq_basisVec2]
  fin_cases b <;> simp
theorem muxFirst_permUnitary_mulVec_basisVec2 (σ₀ σ₁ σ₂ : Equiv.Perm (Fin 3)) (a b : Fin 3) :
    (muxFirst (permUnitary σ₀) (permUnitary σ₁) (permUnitary σ₂) :
        Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      basisVec2 a (![σ₀, σ₁, σ₂] a b) := by rw [muxFirst_mulVec_basisVec2]; fin_cases a <;> simp
theorem muxSecond_permUnitary_mulVec_basisVec2 (σ₀ σ₁ σ₂ : Equiv.Perm (Fin 3)) (a b : Fin 3) :
    (muxSecond (permUnitary σ₀) (permUnitary σ₁) (permUnitary σ₂) :
        Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      basisVec2 (![σ₀, σ₁, σ₂] b a) b := by rw [muxSecond_mulVec_basisVec2]; fin_cases b <;> simp

/-- Ternary Feynman–Galois modulo-3 addition gate `⊕₃` (`|a, b⟩ ↦ |a, a + b⟩`). -/
def feynmanGaloisUnitary : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
  muxFirst 1 (permUnitary shiftPlus1Perm) (permUnitary shiftMinus1Perm)
@[simp] theorem feynmanGaloisUnitary_mulVec_basisVec2 (a b : Fin 3) :
    (feynmanGaloisUnitary : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      basisVec2 a (a + b) := by
  rw [feynmanGaloisUnitary, muxFirst_mulVec_basisVec2]; fin_cases a <;> fin_cases b <;> simp

/-- Subgroup of `U(3 × 3)` generated by purely local single-wire applications of `CH` and `Z₃`. -/
def localChZ3Subgroup : Subgroup (Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ) :=
  Subgroup.closure ({onFirstWire chUnitary, onSecondWire chUnitary,
    onFirstWire z3Unitary, onSecondWire z3Unitary} : Set (Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ))

/-- Every unitary in `localChZ3Subgroup` is a separable Kronecker product `U ⊗ₖ V`. -/
theorem mem_range_kroneckerUnitary_of_mem_localChZ3Subgroup
    {W : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ} (hW : W ∈ localChZ3Subgroup) :
    ∃ U V : Matrix.unitaryGroup (Fin 3) ℂ, W = kroneckerUnitary U V := by
  induction hW using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    exacts [⟨chUnitary, 1, rfl⟩, ⟨1, chUnitary, rfl⟩, ⟨z3Unitary, 1, rfl⟩, ⟨1, z3Unitary, rfl⟩]
  | one => exact ⟨1, 1, kroneckerUnitary_one.symm⟩
  | mul _ _ _ _ ihx ihy =>
    obtain ⟨U₁, V₁, rfl⟩ := ihx; obtain ⟨U₂, V₂, rfl⟩ := ihy
    exact ⟨U₁ * U₂, V₁ * V₂, kroneckerUnitary_mul U₁ U₂ V₁ V₂⟩
  | inv _ _ ihx => obtain ⟨U, V, rfl⟩ := ihx; exact ⟨U⁻¹, V⁻¹, kroneckerUnitary_inv U V⟩

private theorem entry_eq_mulVec_basisVec2
    (W : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ) (a b c d : Fin 3) :
    (W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) (a, b) (c, d) =
      ((W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 c d) (a, b) := by
  rw [basisVec2_def, Matrix.mulVec_single_one, Matrix.col_apply]

/-- Local single-wire `{CH, Z₃}` gates on two qutrits cannot synthesize `⊕₃`. -/
theorem feynmanGaloisUnitary_notMem_localChZ3Subgroup :
    feynmanGaloisUnitary ∉ localChZ3Subgroup := by
  intro hmem; obtain ⟨U, V, heq⟩ := mem_range_kroneckerUnitary_of_mem_localChZ3Subgroup hmem
  have hminor := kroneckerUnitary_minor_eq U V 0 1 0 1 0 1 0 0
  rw [← heq, entry_eq_mulVec_basisVec2, entry_eq_mulVec_basisVec2,
    entry_eq_mulVec_basisVec2, entry_eq_mulVec_basisVec2] at hminor
  simp only [feynmanGaloisUnitary_mulVec_basisVec2, basisVec2_apply] at hminor; norm_num at hminor

/-- Local single-wire `{CH, Z₃}` gates on two qutrits cannot synthesize ternary `SWAP`. -/
theorem ternarySwapUnitary_notMem_localChZ3Subgroup :
    ternarySwapUnitary ∉ localChZ3Subgroup := by
  intro hmem; obtain ⟨U, V, heq⟩ := mem_range_kroneckerUnitary_of_mem_localChZ3Subgroup hmem
  have hminor := kroneckerUnitary_minor_eq U V 0 1 0 1 0 1 0 1
  rw [← heq, entry_eq_mulVec_basisVec2, entry_eq_mulVec_basisVec2,
    entry_eq_mulVec_basisVec2, entry_eq_mulVec_basisVec2] at hminor
  simp only [ternarySwapUnitary_mulVec_basisVec2, basisVec2_apply] at hminor; norm_num at hminor

/-- The controlled-`Z₃` two-qutrit gate `CZ₃ = controlledFirstHom 1 z3Unitary`. -/
def cz3Unitary : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ := controlledFirstHom 1 z3Unitary

/-- Two-qutrit subgroup generated by local `{CH, Z₃}` gates together with `cz3Unitary`. -/
def chZ3Cz3Subgroup : Subgroup (Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ) :=
  Subgroup.closure ({onFirstWire chUnitary, onSecondWire chUnitary,
    onFirstWire z3Unitary, onSecondWire z3Unitary, cz3Unitary} :
    Set (Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ))

/-- Conjugating `controlledFirstHom c z3Unitary` on wire `2` by `CH` yields controlled `SHIFT+1`. -/
theorem onSecondWire_inv_ch_conj_controlledFirstHom_z3 (c : Fin 3) :
    (onSecondWire chUnitary)⁻¹ * controlledFirstHom c z3Unitary * onSecondWire chUnitary =
      controlledFirstHom c (permUnitary shiftPlus1Perm) := by
  have h := onSecondWire_conj_controlledFirstHom chUnitary⁻¹ z3Unitary c
  rwa [map_inv, inv_inv, inv_inv, chUnitary_inv_mul_z3Unitary_mul_chUnitary] at h

private theorem monoidHom_mem_of_ch_z3 {H : Subgroup (Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ)}
    (φ : Matrix.unitaryGroup (Fin 3) ℂ →* Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ)
    (hCH : φ chUnitary ∈ H) (hZ3 : φ z3Unitary ∈ H) {U : Matrix.unitaryGroup (Fin 3) ℂ}
    (hU : U ∈ Subgroup.closure ({chUnitary, z3Unitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ))) :
    φ U ∈ H := by
  induction hU using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl; exacts [hCH, hZ3]
  | one => rw [map_one]; exact H.one_mem
  | mul _ _ _ _ ihx ihy => rw [map_mul]; exact H.mul_mem ihx ihy
  | inv _ _ ihx => rw [map_inv]; exact H.inv_mem ihx

/-- Every wire-1 permutation `onFirstWire (permUnitary σ)` lies in `chZ3Cz3Subgroup`. -/
theorem onFirstWire_permUnitary_mem_chZ3Cz3Subgroup (σ : Equiv.Perm (Fin 3)) :
    onFirstWire (permUnitary σ) ∈ chZ3Cz3Subgroup :=
  monoidHom_mem_of_ch_z3 onFirstWire (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)) (permUnitary_mem_closure_ch_z3 σ)

/-- Every wire-2 permutation `onSecondWire (permUnitary σ)` lies in `chZ3Cz3Subgroup`. -/
theorem onSecondWire_permUnitary_mem_chZ3Cz3Subgroup (σ : Equiv.Perm (Fin 3)) :
    onSecondWire (permUnitary σ) ∈ chZ3Cz3Subgroup :=
  monoidHom_mem_of_ch_z3 onSecondWire (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)) (permUnitary_mem_closure_ch_z3 σ)

/-- For every control value `c : Fin 3`, `controlledFirstHom c z3Unitary ∈ chZ3Cz3Subgroup`. -/
theorem controlledFirstHom_z3Unitary_mem_chZ3Cz3Subgroup (c : Fin 3) :
    controlledFirstHom c z3Unitary ∈ chZ3Cz3Subgroup := by
  rw [← Equiv.swap_apply_left 1 c, ← onFirstWire_permUnitary_conj_controlledFirstHom]
  have hp := onFirstWire_permUnitary_mem_chZ3Cz3Subgroup (Equiv.swap 1 c)
  have hcz : controlledFirstHom 1 z3Unitary ∈ chZ3Cz3Subgroup :=
    Subgroup.subset_closure (by simp [cz3Unitary])
  exact chZ3Cz3Subgroup.mul_mem (chZ3Cz3Subgroup.mul_mem hp hcz) (chZ3Cz3Subgroup.inv_mem hp)

/-- For every `c : Fin 3`, `controlledFirstHom c (permUnitary shiftPlus1Perm) ∈ chZ3Cz3Subgroup`. -/
theorem controlledFirstHom_shiftPlus1_mem_chZ3Cz3Subgroup (c : Fin 3) :
    controlledFirstHom c (permUnitary shiftPlus1Perm) ∈ chZ3Cz3Subgroup := by
  rw [← onSecondWire_inv_ch_conj_controlledFirstHom_z3]
  have hch2 : onSecondWire chUnitary ∈ chZ3Cz3Subgroup := Subgroup.subset_closure (by simp)
  exact chZ3Cz3Subgroup.mul_mem (chZ3Cz3Subgroup.mul_mem (chZ3Cz3Subgroup.inv_mem hch2)
    (controlledFirstHom_z3Unitary_mem_chZ3Cz3Subgroup c)) hch2

/-- For every `c : Fin 3`, `controlledFirstHom c (permUnitary shiftMinus1Perm) ∈ chZ3Cz3Subgroup`.
-/
theorem controlledFirstHom_shiftMinus1_mem_chZ3Cz3Subgroup (c : Fin 3) :
    controlledFirstHom c (permUnitary shiftMinus1Perm) ∈ chZ3Cz3Subgroup := by
  rw [← shiftPlus1Perm_inv, ← permUnitary_inv, map_inv]
  exact chZ3Cz3Subgroup.inv_mem (controlledFirstHom_shiftPlus1_mem_chZ3Cz3Subgroup c)

/-- Adjoining `cz3Unitary` to local `{CH, Z₃}` gates synthesizes `feynmanGaloisUnitary`. -/
theorem feynmanGaloisUnitary_mem_chZ3Cz3Subgroup : feynmanGaloisUnitary ∈ chZ3Cz3Subgroup := by
  rw [feynmanGaloisUnitary, muxFirst_def, map_one, one_mul]
  exact chZ3Cz3Subgroup.mul_mem (controlledFirstHom_shiftPlus1_mem_chZ3Cz3Subgroup 1)
    (controlledFirstHom_shiftMinus1_mem_chZ3Cz3Subgroup 2)

/-- Symmetric bichromatic `CZ` identity between wire-1 and wire-2 controlled `Z₃` products. -/
theorem controlledFirstHom_z3_mul_inv_eq_controlledSecondHom :
    controlledFirstHom 1 z3Unitary * controlledFirstHom 2 z3Unitary⁻¹ =
      controlledSecondHom 1 z3Unitary * controlledSecondHom 2 z3Unitary⁻¹ := by
  have hz3 : ∀ k : Fin 3, (z3Unitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec k =
      (![1, omegaC, omegaC ^ 2] k) • basisVec k := fun k ↦ by
    ext m; rw [coe_z3Unitary, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    fin_cases k <;> fin_cases m <;> simp
  have hz3i : ∀ k : Fin 3, star (z3Unitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec k =
      (![1, omegaC ^ 2, omegaC] k) • basisVec k := fun k ↦ by
    ext m; rw [← Unitary.coe_star, Unitary.star_eq_inv, coe_z3Unitary_inv, Matrix.mulVec_diagonal,
      Pi.smul_apply, smul_eq_mul]
    fin_cases k <;> fin_cases m <;> simp
  refine unitaryGroup_ext_basisVec2 fun a b ↦ ?_
  rw [show controlledFirstHom 1 z3Unitary * controlledFirstHom 2 z3Unitary⁻¹ =
        muxFirst 1 z3Unitary z3Unitary⁻¹ by rw [muxFirst_def, map_one, one_mul],
      show controlledSecondHom 1 z3Unitary * controlledSecondHom 2 z3Unitary⁻¹ =
        muxSecond 1 z3Unitary z3Unitary⁻¹ by rw [muxSecond_def, map_one, one_mul],
      muxFirst_mulVec_basisVec2, muxSecond_mulVec_basisVec2]
  fin_cases a <;> fin_cases b <;>
    (repeat (first
      | dsimp | rw [Matrix.one_mulVec] | rw [hz3] | rw [hz3i]
      | rw [vec2_smul_left] | rw [vec2_smul_right] | rw [one_smul]))

/-- Two-qutrit subgroup generated by local `{CH, Z₃}` gates and wire-1 controlled `CH` and `Z₃`. -/
def controlledChZ3Subgroup : Subgroup (Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ) :=
  Subgroup.closure ({onFirstWire chUnitary, onSecondWire chUnitary, onFirstWire z3Unitary,
    onSecondWire z3Unitary, controlledFirstHom 1 chUnitary, controlledFirstHom 1 z3Unitary} :
    Set (Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ))

/-- `chZ3Cz3Subgroup` is contained in `controlledChZ3Subgroup`. -/
theorem chZ3Cz3Subgroup_le_controlledChZ3Subgroup : chZ3Cz3Subgroup ≤ controlledChZ3Subgroup := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro x (rfl | rfl | rfl | rfl | rfl) <;> exact Subgroup.subset_closure (by simp [cz3Unitary])

/-- Every wire-1 permutation `onFirstWire (permUnitary σ)` lies in `controlledChZ3Subgroup`. -/
theorem onFirstWire_permUnitary_mem_controlledChZ3Subgroup (σ : Equiv.Perm (Fin 3)) :
    onFirstWire (permUnitary σ) ∈ controlledChZ3Subgroup :=
  chZ3Cz3Subgroup_le_controlledChZ3Subgroup (onFirstWire_permUnitary_mem_chZ3Cz3Subgroup σ)

/-- Every wire-2 permutation `onSecondWire (permUnitary σ)` lies in `controlledChZ3Subgroup`. -/
theorem onSecondWire_permUnitary_mem_controlledChZ3Subgroup (σ : Equiv.Perm (Fin 3)) :
    onSecondWire (permUnitary σ) ∈ controlledChZ3Subgroup :=
  chZ3Cz3Subgroup_le_controlledChZ3Subgroup (onSecondWire_permUnitary_mem_chZ3Cz3Subgroup σ)

/-- Muthukrishnan–Stroud synthesis of all wire-1 controlled permutations in
`controlledChZ3Subgroup`. -/
theorem controlledFirstHom_permUnitary_mem_controlledChZ3Subgroup
    (c : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    controlledFirstHom c (permUnitary σ) ∈ controlledChZ3Subgroup := by
  have h1 : controlledFirstHom 1 (permUnitary σ) ∈ controlledChZ3Subgroup :=
    monoidHom_mem_of_ch_z3 (controlledFirstHom 1) (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp)) (permUnitary_mem_closure_ch_z3 σ)
  rw [← Equiv.swap_apply_left 1 c, ← onFirstWire_permUnitary_conj_controlledFirstHom]
  have hp := onFirstWire_permUnitary_mem_controlledChZ3Subgroup (Equiv.swap 1 c)
  exact controlledChZ3Subgroup.mul_mem
    (controlledChZ3Subgroup.mul_mem hp h1) (controlledChZ3Subgroup.inv_mem hp)

/-! ### Part 3: Binary SWAP, 3-multiplexer ternary SWAP, and Chrestenson phased SWAP -/

/-- Binary `CNOT` permutation `(a, b) ↦ (a, a + b)` controlled by qubit `1` targeting qubit `2`. -/
def binaryCnot12 : Equiv.Perm (Fin 2 × Fin 2) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.1 + p.2)
  left_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

/-- Binary `CNOT` permutation `(a, b) ↦ (a + b, b)` controlled by qubit `2` targeting qubit `1`. -/
def binaryCnot21 : Equiv.Perm (Fin 2 × Fin 2) where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

@[simp] theorem binaryCnot12_apply (p : Fin 2 × Fin 2) : binaryCnot12 p = (p.1, p.1 + p.2) := by rfl
@[simp] theorem binaryCnot21_apply (p : Fin 2 × Fin 2) : binaryCnot21 p = (p.1 + p.2, p.2) := by rfl

/-- Three-CNOT factorization of binary `SWAP`: `CNOT₁₂ · CNOT₂₁ · CNOT₁₂ = SWAP`. -/
theorem binaryCnot12_mul_binaryCnot21_mul_binaryCnot12 :
    binaryCnot12 * binaryCnot21 * binaryCnot12 = Equiv.prodComm (Fin 2) (Fin 2) := by decide

/-- First multiplexer stage of ternary `SWAP`: wire `1` controls `[SHIFT-1, SHIFT+1, 1]`. -/
def swapMux1 : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
  muxFirst (permUnitary shiftMinus1Perm) (permUnitary shiftPlus1Perm) 1

/-- Second multiplexer stage of ternary `SWAP`: wire `2` controls `[SHIFT+1, SHIFT-1, 1]`. -/
def swapMux2 : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
  muxSecond (permUnitary shiftPlus1Perm) (permUnitary shiftMinus1Perm) 1

/-- Third multiplexer stage of ternary `SWAP`: wire `1` controls `[(02), (12), (01)]`. -/
def swapMux3 : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
  muxFirst (permUnitary (Equiv.swap 0 2)) (permUnitary (Equiv.swap 1 2))
    (permUnitary (Equiv.swap 0 1))

/-- Wire-`B` logical table `W(a, b) = b` before the first multiplexer of ternary `SWAP`. -/
def swapTableW (_a b : Fin 3) : Fin 3 := b
/-- Wire-`B` logical table `X(a, b) = b + 2 - a` after the first multiplexer of ternary `SWAP`. -/
def swapTableX (a b : Fin 3) : Fin 3 := b + 2 - a
/-- Wire-`A` logical table `Y(a, b) = b` after the second multiplexer of ternary `SWAP`. -/
def swapTableY (_a b : Fin 3) : Fin 3 := b
/-- Wire-`B` logical table `Z(a, b) = a` after the third multiplexer of ternary `SWAP`. -/
def swapTableZ (a _b : Fin 3) : Fin 3 := a

/-- Explicit `3 × 3` truth-table entries of `W, X, Y, Z`, including `X(1, 2) = 0`. -/
theorem swapTables_explicit :
    Matrix.of swapTableW = Matrix.of ![![0, 1, 2], ![0, 1, 2], ![0, 1, 2]] ∧
    Matrix.of swapTableX = Matrix.of ![![2, 0, 1], ![1, 2, 0], ![0, 1, 2]] ∧
    Matrix.of swapTableY = Matrix.of ![![0, 1, 2], ![0, 1, 2], ![0, 1, 2]] ∧
    Matrix.of swapTableZ = Matrix.of ![![0, 0, 0], ![1, 1, 1], ![2, 2, 2]] ∧
    swapTableX 1 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> (ext a b; fin_cases a <;> fin_cases b <;> rfl)

/-- State `(a, X(a, b))` after applying `swapMux1` to `|a, b⟩` (where wire `B` enters at
`W(a, b) = b`). -/
theorem swapMux1_mulVec_basisVec2 (a b : Fin 3) :
    (swapMux1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      basisVec2 a (swapTableX a b) := by
  rw [swapMux1, ← permUnitary_one, muxFirst_permUnitary_mulVec_basisVec2]
  refine congrArg (basisVec2 a) ?_
  rw [shiftPlus1Perm_def, shiftMinus1Perm_def, swapTableX]; revert a b; decide

/-- State at `(Y, X)` after applying `swapMux2 * swapMux1` to `|a, b⟩`. -/
theorem swapMux2_mul_swapMux1_mulVec_basisVec2 (a b : Fin 3) :
    ((swapMux2 * swapMux1 : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ) :
        Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      basisVec2 (swapTableY a b) (swapTableX a b) := by
  rw [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, swapMux1_mulVec_basisVec2,
    swapMux2, ← permUnitary_one, muxSecond_permUnitary_mulVec_basisVec2]
  refine congrArg (fun y ↦ basisVec2 y (swapTableX a b)) ?_
  rw [shiftPlus1Perm_def, shiftMinus1Perm_def, swapTableX, swapTableY]
  revert a b; decide

/-- State at `(Y, Z)` after applying `swapMux3 * swapMux2 * swapMux1` to `|a, b⟩`. -/
theorem swapMux3_mul_swapMux2_mul_swapMux1_mulVec_basisVec2 (a b : Fin 3) :
    ((swapMux3 * swapMux2 * swapMux1 : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ) :
        Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      basisVec2 (swapTableY a b) (swapTableZ a b) := by
  rw [mul_assoc, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    swapMux2_mul_swapMux1_mulVec_basisVec2, swapMux3, muxFirst_permUnitary_mulVec_basisVec2]
  refine congrArg (basisVec2 (swapTableY a b)) ?_
  rw [swapTableX, swapTableY, swapTableZ]; revert a b; decide

/-- Exact `9 × 9` unitary factorization `swapMux3 * swapMux2 * swapMux1 = ternarySwapUnitary`. -/
theorem swapMux3_mul_swapMux2_mul_swapMux1 :
    swapMux3 * swapMux2 * swapMux1 = ternarySwapUnitary :=
  unitaryGroup_ext_basisVec2 fun a b ↦
    (swapMux3_mul_swapMux2_mul_swapMux1_mulVec_basisVec2 a b).trans
      (ternarySwapUnitary_mulVec_basisVec2 a b).symm

/-- `swapMux2` belongs to `chZ3Cz3Subgroup` via the symmetry of `C₁(Z₃) · C₂(Z₃⁻¹)`. -/
theorem swapMux2_mem_chZ3Cz3Subgroup : swapMux2 ∈ chZ3Cz3Subgroup := by
  have hsym :
      controlledSecondHom 1 z3Unitary * controlledSecondHom 2 z3Unitary⁻¹ ∈ chZ3Cz3Subgroup := by
    rw [← controlledFirstHom_z3_mul_inv_eq_controlledSecondHom, map_inv]
    exact chZ3Cz3Subgroup.mul_mem (controlledFirstHom_z3Unitary_mem_chZ3Cz3Subgroup 1)
      (chZ3Cz3Subgroup.inv_mem (controlledFirstHom_z3Unitary_mem_chZ3Cz3Subgroup 2))
  have hc : ∀ c : Fin 3,
      MulAut.conj (onFirstWire chUnitary)⁻¹ (controlledSecondHom c z3Unitary) =
        controlledSecondHom c (permUnitary shiftPlus1Perm) := fun c ↦ by
    simpa [MulAut.conj_apply, map_inv, chUnitary_inv_mul_z3Unitary_mul_chUnitary] using
      onFirstWire_conj_controlledSecondHom chUnitary⁻¹ z3Unitary c
  have hconj1 :
      MulAut.conj (onFirstWire chUnitary)⁻¹
          (controlledSecondHom 1 z3Unitary * controlledSecondHom 2 z3Unitary⁻¹) =
        controlledSecondHom 1 (permUnitary shiftPlus1Perm) *
          controlledSecondHom 2 (permUnitary shiftMinus1Perm) := by
    rw [(controlledSecondHom 2).map_inv, map_mul,
      (MulAut.conj (onFirstWire chUnitary)⁻¹).map_inv, hc 1, hc 2,
      ← (controlledSecondHom 2).map_inv, permUnitary_inv, shiftPlus1Perm_inv]
  have hch1 : onFirstWire chUnitary ∈ chZ3Cz3Subgroup := Subgroup.subset_closure (by simp)
  have hm0 : controlledSecondHom 1 (permUnitary shiftPlus1Perm) *
      controlledSecondHom 2 (permUnitary shiftMinus1Perm) ∈ chZ3Cz3Subgroup := by
    rw [← hconj1, MulAut.conj_apply, inv_inv]
    exact chZ3Cz3Subgroup.mul_mem
      (chZ3Cz3Subgroup.mul_mem (chZ3Cz3Subgroup.inv_mem hch1) hsym) hch1
  have hm : controlledSecondHom 2 (permUnitary shiftPlus1Perm) *
      controlledSecondHom 1 (permUnitary shiftMinus1Perm) ∈ chZ3Cz3Subgroup := by
    have hinv_eq : (controlledSecondHom 1 (permUnitary shiftPlus1Perm) *
          controlledSecondHom 2 (permUnitary shiftMinus1Perm))⁻¹ =
        controlledSecondHom 2 (permUnitary shiftPlus1Perm) *
          controlledSecondHom 1 (permUnitary shiftMinus1Perm) := by
      rw [_root_.mul_inv_rev, ← map_inv, ← map_inv, permUnitary_inv, permUnitary_inv,
        shiftMinus1Perm_inv, shiftPlus1Perm_inv]
    exact hinv_eq ▸ chZ3Cz3Subgroup.inv_mem hm0
  have hp2 := onSecondWire_permUnitary_mem_chZ3Cz3Subgroup (Equiv.swap 0 2)
  have hswap_eq :
      MulAut.conj (onSecondWire (permUnitary (Equiv.swap 0 2)))
          (controlledSecondHom 2 (permUnitary shiftPlus1Perm) *
            controlledSecondHom 1 (permUnitary shiftMinus1Perm)) = swapMux2 := by
    rw [map_mul, MulAut.conj_apply, MulAut.conj_apply,
      onSecondWire_permUnitary_conj_controlledSecondHom,
      onSecondWire_permUnitary_conj_controlledSecondHom, swapMux2, muxSecond_def,
      (controlledSecondHom 2).map_one, mul_one]; rfl
  rw [← hswap_eq, MulAut.conj_apply]
  exact chZ3Cz3Subgroup.mul_mem (chZ3Cz3Subgroup.mul_mem hp2 hm) (chZ3Cz3Subgroup.inv_mem hp2)

/-- Ternary `SWAP` belongs to `controlledChZ3Subgroup`. -/
theorem ternarySwapUnitary_mem_controlledChZ3Subgroup :
    ternarySwapUnitary ∈ controlledChZ3Subgroup := by
  rw [← swapMux3_mul_swapMux2_mul_swapMux1]
  have hm1 : swapMux1 ∈ controlledChZ3Subgroup := by
    rw [swapMux1, muxFirst_def, map_one, mul_one]
    exact controlledChZ3Subgroup.mul_mem
      (controlledFirstHom_permUnitary_mem_controlledChZ3Subgroup 0 shiftMinus1Perm)
      (controlledFirstHom_permUnitary_mem_controlledChZ3Subgroup 1 shiftPlus1Perm)
  have hm2 : swapMux2 ∈ controlledChZ3Subgroup :=
    chZ3Cz3Subgroup_le_controlledChZ3Subgroup swapMux2_mem_chZ3Cz3Subgroup
  have hm3 : swapMux3 ∈ controlledChZ3Subgroup := by
    rw [swapMux3, muxFirst_def]
    exact controlledChZ3Subgroup.mul_mem
      (controlledChZ3Subgroup.mul_mem
        (controlledFirstHom_permUnitary_mem_controlledChZ3Subgroup 0 (Equiv.swap 0 2))
        (controlledFirstHom_permUnitary_mem_controlledChZ3Subgroup 1 (Equiv.swap 1 2)))
      (controlledFirstHom_permUnitary_mem_controlledChZ3Subgroup 2 (Equiv.swap 0 1))
  exact controlledChZ3Subgroup.mul_mem (controlledChZ3Subgroup.mul_mem hm3 hm2) hm1

/-- Muthukrishnan–Stroud synthesis of all wire-2 controlled permutations in
`controlledChZ3Subgroup`. -/
theorem controlledSecondHom_permUnitary_mem_controlledChZ3Subgroup
    (c : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    controlledSecondHom c (permUnitary σ) ∈ controlledChZ3Subgroup := by
  rw [← ternarySwapUnitary_conj_controlledFirstHom]
  exact controlledChZ3Subgroup.mul_mem
    (controlledChZ3Subgroup.mul_mem ternarySwapUnitary_mem_controlledChZ3Subgroup
      (controlledFirstHom_permUnitary_mem_controlledChZ3Subgroup c σ))
    (controlledChZ3Subgroup.inv_mem ternarySwapUnitary_mem_controlledChZ3Subgroup)

/-- Nine-stage Chrestenson-enhanced phased `SWAP` unitary circuit. -/
def chrestensonPhasedSwapCircuit : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
  onSecondWire chUnitary * controlledSecondHom 2 (permUnitary (Equiv.swap 0 1)) *
    controlledSecondHom 1 (permUnitary (Equiv.swap 0 2)) *
    controlledSecondHom 0 (permUnitary (Equiv.swap 1 2)) *
    controlledFirstHom 0 (permUnitary (Equiv.swap 1 2)) *
    controlledFirstHom 1 (permUnitary (Equiv.swap 0 2)) *
    controlledFirstHom 2 (permUnitary (Equiv.swap 0 1)) *
    onFirstWire chUnitary * kroneckerUnitary d3Unitary d3Unitary

/-- Output phase `phasedSwapPhase a b : Circle` of `chrestensonPhasedSwapCircuit` on `|a, b⟩`. -/
def phasedSwapPhase (a b : Fin 3) : Circle :=
  if (a, b) ∈ ({(0, 2), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 3)) then omegaCircle
  else if (a, b) ∈ ({(1, 1), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) then omegaCircle ^ 2
  else 1
theorem phasedSwapPhase_eq_omegaCircle {a b : Fin 3}
    (h : (a, b) ∈ ({(0, 2), (2, 0), (2, 2)} : Set (Fin 3 × Fin 3))) :
    phasedSwapPhase a b = omegaCircle := by
  rcases h with h | h | h <;> rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, rfl⟩ <;>
    simp [phasedSwapPhase]
theorem phasedSwapPhase_eq_omegaCircle_sq {a b : Fin 3}
    (h : (a, b) ∈ ({(1, 1), (1, 2), (2, 1)} : Set (Fin 3 × Fin 3))) :
    phasedSwapPhase a b = omegaCircle ^ 2 := by
  rcases h with h | h | h <;> rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, rfl⟩ <;>
    simp [phasedSwapPhase]
theorem phasedSwapPhase_eq_one {a b : Fin 3}
    (h : (a, b) ∈ ({(0, 0), (0, 1), (1, 0)} : Set (Fin 3 × Fin 3))) :
    phasedSwapPhase a b = 1 := by
  rcases h with h | h | h <;> rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, rfl⟩ <;>
    simp [phasedSwapPhase]

private theorem chUnitary_mulVec_basisVec_sum (a : Fin 3) :
    (chUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec a =
      ∑ x : Fin 3, ((chUnitary : Matrix (Fin 3) (Fin 3) ℂ) x a) • basisVec x := by
  ext i; rw [basisVec_def, Matrix.mulVec_single_one, Matrix.col_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, basisVec_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]; simp

private def phasedSwapCore : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
  controlledSecondHom 2 (permUnitary (Equiv.swap 0 1)) *
    controlledSecondHom 1 (permUnitary (Equiv.swap 0 2)) *
    controlledSecondHom 0 (permUnitary (Equiv.swap 1 2)) *
    controlledFirstHom 0 (permUnitary (Equiv.swap 1 2)) *
    controlledFirstHom 1 (permUnitary (Equiv.swap 0 2)) *
    controlledFirstHom 2 (permUnitary (Equiv.swap 0 1))
private theorem phasedSwapCore_basisVec2 (x b : Fin 3) :
    (phasedSwapCore : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 x b =
      basisVec2 b (-x - b) := by
  simp only [phasedSwapCore, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    controlledFirstHom_permUnitary_mulVec_basisVec2,
    controlledSecondHom_permUnitary_mulVec_basisVec2]
  fin_cases x <;> fin_cases b <;> rfl
private theorem fin3_phased_exp_eq (x a j b : Fin 3) :
    x * a + j * (-x - b) = -j * b + x * (a - j) := by decide +revert
private theorem fin3_sub_eq_zero_iff (a j : Fin 3) : a - j = 0 ↔ j = a := by decide +revert

/-- Exact action of `chrestensonPhasedSwapCircuit` on `basisVec2 a b`. -/
theorem chrestensonPhasedSwapCircuit_mulVec_basisVec2 (a b : Fin 3) :
    (chrestensonPhasedSwapCircuit :
        Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b =
      (phasedSwapPhase a b : ℂ) • basisVec2 b a := by
  have hfac : chrestensonPhasedSwapCircuit =
      onSecondWire chUnitary * phasedSwapCore * onFirstWire chUnitary *
        kroneckerUnitary d3Unitary d3Unitary := by
    simp only [chrestensonPhasedSwapCircuit, phasedSwapCore, mul_assoc]
  have hd3 : ∀ k : Fin 3, (d3Unitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec k =
      (if k = 2 then omegaC else 1) • basisVec k := fun k ↦ by
    ext i; rw [coe_d3Unitary, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    fin_cases k <;> fin_cases i <;> simp
  have hd3_2 :
      (kroneckerUnitary d3Unitary d3Unitary : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ
          basisVec2 a b =
        ((if a = 2 then omegaC else 1) * (if b = 2 then omegaC else 1)) • basisVec2 a b := by
    rw [← vec2_basisVec_eq_basisVec2, kroneckerUnitary_mulVec_vec2, hd3 a, hd3 b,
      vec2_smul_left, vec2_smul_right, smul_smul]
  have hcore_sum :
      (phasedSwapCore : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ
          ((onFirstWire chUnitary : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ basisVec2 a b) =
        vec2 (basisVec b)
          (∑ x : Fin 3, ((chUnitary : Matrix (Fin 3) (Fin 3) ℂ) x a) • basisVec (-x - b)) := by
    rw [← vec2_basisVec_eq_basisVec2, onFirstWire_mulVec_vec2, chUnitary_mulVec_basisVec_sum,
      vec2_sum_left, Matrix.mulVec_sum, vec2_sum_right]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [vec2_smul_left, vec2_basisVec_eq_basisVec2, Matrix.mulVec_smul, phasedSwapCore_basisVec2,
      vec2_smul_right, vec2_basisVec_eq_basisVec2]
  rw [hfac, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hd3_2, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hcore_sum,
    onSecondWire_mulVec_vec2]
  have hwire2 :
      ((if a = 2 then omegaC else 1) * (if b = 2 then omegaC else 1)) •
          ((chUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
            (∑ x : Fin 3, ((chUnitary : Matrix (Fin 3) (Fin 3) ℂ) x a) • basisVec (-x - b))) =
        (phasedSwapPhase a b : ℂ) • basisVec a := by
    ext j; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.mulVec_sum,
      Finset.sum_apply]
    have hterm : ∀ x : Fin 3,
        ((chUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
            (((chUnitary : Matrix (Fin 3) (Fin 3) ℂ) x a) • basisVec (-x - b))) j =
          ((3 : ℂ)⁻¹ * omegaC ^ (-j * b).val) * omegaC ^ (x * (a - j)).val := fun x ↦ by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, basisVec_def, Matrix.mulVec_single_one,
        Matrix.col_apply, chUnitary_apply, chUnitary_apply, one_div, Complex.ofReal_inv,
        omegaC_pow_mul_val x a, omegaC_pow_mul_val j (-x - b)]
      calc ((Real.sqrt 3 : ℂ)⁻¹ * omegaC ^ (x * a).val) *
              ((Real.sqrt 3 : ℂ)⁻¹ * omegaC ^ (j * (-x - b)).val)
          = ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 *
              (omegaC ^ (x * a).val * omegaC ^ (j * (-x - b)).val) := by ring
        _ = (3 : ℂ)⁻¹ * omegaC ^ (x * a + j * (-x - b)).val := by
              rw [inv_sqrt_three_sq_C, omegaC_pow_val_mul]
        _ = ((3 : ℂ)⁻¹ * omegaC ^ (-j * b).val) * omegaC ^ (x * (a - j)).val := by
              rw [fin3_phased_exp_eq, ← omegaC_pow_val_mul, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum, omegaC_fin_sum, basisVec_apply]
    by_cases hja : j = a
    · subst j; rw [(fin3_sub_eq_zero_iff a a).mpr rfl]; simp only [↓reduceIte, mul_one]
      have h3 : ((3 : ℂ)⁻¹ * omegaC ^ (-a * b).val) * 3 = omegaC ^ (-a * b).val := by
        calc ((3 : ℂ)⁻¹ * omegaC ^ (-a * b).val) * 3
            = ((3 : ℂ)⁻¹ * 3) * omegaC ^ (-a * b).val := by ring
          _ = omegaC ^ (-a * b).val := by norm_num
      rw [h3]; fin_cases a <;> fin_cases b
      · change (1 * 1) * omegaC ^ 0 = 1; ring
      · change (1 * 1) * omegaC ^ 0 = 1; ring
      · rw [phasedSwapPhase_eq_omegaCircle (by simp), coe_omegaCircle]
        change (1 * omegaC) * omegaC ^ 0 = omegaC; ring
      · change (1 * 1) * omegaC ^ 0 = 1; ring
      · rw [phasedSwapPhase_eq_omegaCircle_sq (by simp), Circle.coe_pow, coe_omegaCircle]
        change (1 * 1) * omegaC ^ 2 = omegaC ^ 2; ring
      · rw [phasedSwapPhase_eq_omegaCircle_sq (by simp), Circle.coe_pow, coe_omegaCircle]
        change (1 * omegaC) * omegaC ^ 1 = omegaC ^ 2; ring
      · rw [phasedSwapPhase_eq_omegaCircle (by simp), coe_omegaCircle]
        change (omegaC * 1) * omegaC ^ 0 = omegaC; ring
      · rw [phasedSwapPhase_eq_omegaCircle_sq (by simp), Circle.coe_pow, coe_omegaCircle]
        change (omegaC * 1) * omegaC ^ 1 = omegaC ^ 2; ring
      · rw [phasedSwapPhase_eq_omegaCircle (by simp), coe_omegaCircle]
        change (omegaC * omegaC) * omegaC ^ 2 = omegaC; linear_combination omegaC * omegaC_cube
    · have hsub : a - j ≠ 0 := mt (fin3_sub_eq_zero_iff a j).mp hja
      simp only [hsub, hja, ↓reduceIte, mul_zero]
  rw [← vec2_smul_right, hwire2, vec2_smul_right, vec2_basisVec_eq_basisVec2]

end Papers.arxiv_2510_01455
