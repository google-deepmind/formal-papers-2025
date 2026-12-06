module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19542.Obfuscation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Obfuscation Feeding Combinators and Tensor-Slot Plumbing

This module provides the quantum register-slot lemmas, single-copy obfuscation-feeding combinators
(`ClassicalEncObf.exists_feedSingle`, `QuantumEncObf.exists_feedSingle`), and hybrid tuple
distributions (`ClassicalEncObf.hybridTuple`, `QuantumEncObf.hybridTuple`) used to prove multi-copy
indistinguishability (`ObfHybrid.lean`) and single-point differing-inputs extraction (`DiO.lean`).

## Main definitions

* `ClassicalEncObf.hybridTuple`, `QuantumEncObf.hybridTuple`: `ℓ`-copy hybrid distributions placing
  independent obfuscations of `C₀` in slots `< cut` and `C₁` in slots `≥ cut`.

## Main results

* `tensorTuple_density`, `toDevice_tensorTuple_single_slot`,
  `traceSuffix_permDevice_swapBlock_slot`: density-matrix identities for placing and swapping
  individual quantum obfuscations inside an `ℓ`-slot tensor register.
* `runWith_shiftProgram_zero_classical`, `runWith_shiftProgram_zero_classicalObf`,
  `runWith_shiftProgram_zero_quantumInput`, `traceSuffix_productDevice_zero`: zero-offset register
  embedding lemmas for shifted sub-programs.
* `ClassicalEncObf.exists_feedSingle`, `QuantumEncObf.exists_feedSingle`: uniform `ClassicalQPT`
  combinators running `O.obf(lam, C)` and feeding the obfuscated circuit into a distinguisher `A`.
* `pmf_pi_update_bind`: product-distribution coordinate replacement identity.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Quantum Cslib.Probability Cslib.Crypto
open Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-! ### `tensorTuple` Product Formula and Block-Swap Slot Insertion -/

/-- Entrywise product formula for `QuantumState.tensorTuple`. -/
theorem tensorTuple_density {q k : ℕ} (f : Fin k → QuantumState q)
    (u v : Fin (k * q) → Bool) :
    (QuantumState.tensorTuple f).density u v =
      ∏ i : Fin k, (f i).density
        (fun r : Fin q => u ⟨i.val * q + r.val, by
          have := i.isLt; have := r.isLt; nlinarith⟩)
        (fun r : Fin q => v ⟨i.val * q + r.val, by
          have := i.isLt; have := r.isLt; nlinarith⟩) := by
  induction k with
  | zero =>
    rw [QuantumState.tensorTuple_zero, QuantumState.cast_density, QuantumState.zero_density]
    simp only [pureState_apply, ket_apply, Finset.univ_eq_empty, Finset.prod_empty]
    have h0 (z : Fin 0 → Bool) : z = fun _ => false := funext fun i => Fin.elim0 i
    rw [h0 (u ∘ Fin.cast (Nat.zero_mul q).symm), h0 (v ∘ Fin.cast (Nat.zero_mul q).symm)]
    simp
  | succ k ih =>
    rw [QuantumState.tensorTuple_succ, QuantumState.cast_density, QuantumState.tensor_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply]
    rw [ih (fun i : Fin k => f i.castSucc), Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
    · congr 1

/-- `blockSwapEquiv` is an involution. -/
private theorem blockSwapEquiv_invol {m : ℕ} (a b q : ℕ) (ha : a + q ≤ m) (hb : b + q ≤ m)
    (hdisj : a + q ≤ b ∨ b + q ≤ a) (i : Fin m) :
    blockSwapEquiv a b q ha hb hdisj (blockSwapEquiv a b q ha hb hdisj i) = i := by
  ext
  by_cases h1 : a ≤ i.val ∧ i.val < a + q
  · have hstep1 : (blockSwapEquiv a b q ha hb hdisj i).val = b + (i.val - a) := by
      simp [blockSwapEquiv_apply, h1]
    have hn1 : ¬ (a ≤ b + (i.val - a) ∧ b + (i.val - a) < a + q) := by rcases hdisj <;> omega
    have h2 : b ≤ b + (i.val - a) ∧ b + (i.val - a) < b + q := by omega
    rw [blockSwapEquiv_apply]
    simp only [hstep1, hn1, h2, and_self, ↓reduceDIte]
    omega
  · by_cases h2 : b ≤ i.val ∧ i.val < b + q
    · have hstep1 : (blockSwapEquiv a b q ha hb hdisj i).val = a + (i.val - b) := by
        simp [blockSwapEquiv_apply, h1, h2]
      have h1' : a ≤ a + (i.val - b) ∧ a + (i.val - b) < a + q := by omega
      rw [blockSwapEquiv_apply]
      simp only [hstep1, h1', and_self, ↓reduceDIte]
      omega
    · have hstep1 : blockSwapEquiv a b q ha hb hdisj i = i := by
        ext; simp [blockSwapEquiv_apply, h1, h2]
      rw [hstep1, hstep1]

/-- Swapping `[0, q)` with `[idx * q, (idx + 1) * q)` (or doing nothing when `idx = 0`) places
`ρ` at slot `idx` of a `k`-slot `tensorTuple` whose other slots hold `QuantumState.zero q`. -/
theorem toDevice_tensorTuple_single_slot {q k M : ℕ} (idx : Fin k) (hkM : k * q ≤ M)
    (ρ : QuantumState q) :
    (if h0 : idx.val = 0 then
        ρ.toDevice (by have := idx.isLt; nlinarith : q ≤ M)
      else
        permDevice (blockSwapEquiv 0 (idx.val * q) q
          (by have := idx.isLt; nlinarith)
          (by have := idx.isLt; nlinarith)
          (Or.inl (by have : 1 ≤ idx.val := Nat.pos_of_ne_zero h0; nlinarith)))
          (ρ.toDevice (by have := idx.isLt; nlinarith : q ≤ M))) =
    (QuantumState.tensorTuple
      (Function.update (fun _ : Fin k => QuantumState.zero q) idx ρ)).toDevice hkM := by
  apply DeviceState.ext
  · ext p r
    rw [QuantumState.toDevice_density, QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, tensorTuple_density, QuantumState.zero_density,
      pureState_apply, ket_apply]
    have hprod_rhs (u v : Fin M → Bool) :
        ((∏ i : Fin k,
            (Function.update (fun _ : Fin k => QuantumState.zero q) idx ρ i).density
              (fun a => (QuantumState.splitPrefix hkM u).1 ⟨i.val * q + a.val, by
                have := i.isLt; have := a.isLt; nlinarith⟩)
              (fun a => (QuantumState.splitPrefix hkM v).1 ⟨i.val * q + a.val, by
                have := i.isLt; have := a.isLt; nlinarith⟩)) *
          ((if (QuantumState.splitPrefix hkM u).2 = fun _ => false then (1 : ℂ) else 0) *
            star (if (QuantumState.splitPrefix hkM v).2 = fun _ => false then (1 : ℂ) else 0)))
        =
        ρ.density
            (fun a => u ⟨idx.val * q + a.val, by have := idx.isLt; have := a.isLt; nlinarith⟩)
            (fun a => v ⟨idx.val * q + a.val, by have := idx.isLt; have := a.isLt; nlinarith⟩) *
          (if (∀ w : Fin M, ¬ (idx.val * q ≤ w.val ∧ w.val < idx.val * q + q) → u w = false) ∧
              (∀ w : Fin M, ¬ (idx.val * q ≤ w.val ∧ w.val < idx.val * q + q) → v w = false)
           then 1 else 0) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), Function.update_self]
      have hrest :
          (∏ i ∈ Finset.univ.erase idx,
            (Function.update (fun _ : Fin k => QuantumState.zero q) idx ρ i).density
              (fun a => (QuantumState.splitPrefix hkM u).1 ⟨i.val * q + a.val, by
                have := i.isLt; have := a.isLt; nlinarith⟩)
              (fun a => (QuantumState.splitPrefix hkM v).1 ⟨i.val * q + a.val, by
                have := i.isLt; have := a.isLt; nlinarith⟩)) =
          if (∀ i : Fin k, i ≠ idx → ∀ a : Fin q,
              u ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ = false ∧
              v ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ = false)
          then (1 : ℂ) else 0 := by
        by_cases hall : ∀ i : Fin k, i ≠ idx → ∀ a : Fin q,
            u ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ = false ∧
            v ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ = false
        · rw [ite_eq_left hall]
          refine Finset.prod_eq_one fun i hi => ?_
          have hne : i ≠ idx := (Finset.mem_erase.mp hi).1
          rw [Function.update_of_ne hne, QuantumState.zero_density, pureState_apply, ket_apply]
          have hu : (fun a : Fin q => (QuantumState.splitPrefix hkM u).1
              ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩) =
              fun _ => false := funext fun a => by
            simpa [QuantumState.splitPrefix_apply] using (hall i hne a).1
          have hv : (fun a : Fin q => (QuantumState.splitPrefix hkM v).1
              ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩) =
              fun _ => false := funext fun a => by
            simpa [QuantumState.splitPrefix_apply] using (hall i hne a).2
          simp [hu, hv]
        · rw [ite_eq_right hall]
          push Not at hall
          obtain ⟨i, hne, a, hne0⟩ := hall
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩) ?_
          rw [Function.update_of_ne hne, QuantumState.zero_density, pureState_apply, ket_apply]
          by_cases hu : (fun b : Fin q => (QuantumState.splitPrefix hkM u).1
              ⟨i.val * q + b.val, by have := i.isLt; have := b.isLt; nlinarith⟩) = fun _ => false
          · have hv : (fun b : Fin q => (QuantumState.splitPrefix hkM v).1
                ⟨i.val * q + b.val, by have := i.isLt; have := b.isLt; nlinarith⟩) ≠
                fun _ => false := by
              intro hveq
              have h1 := congrFun hu a
              have h2 := congrFun hveq a
              simp only [QuantumState.splitPrefix_apply] at h1 h2
              exact hne0 h1 h2
            simp [hv]
          · simp [hu]
      rw [hrest, mul_assoc]
      refine congrArg₂ (· * ·) ?_ ?_
      · congr 1
      · have hiff :
            ((∀ i : Fin k, i ≠ idx → ∀ a : Fin q,
                u ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ = false ∧
                v ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ = false) ∧
              (QuantumState.splitPrefix hkM u).2 = (fun _ => false) ∧
              (QuantumState.splitPrefix hkM v).2 = (fun _ => false)) ↔
            ((∀ w : Fin M, ¬ (idx.val * q ≤ w.val ∧ w.val < idx.val * q + q) → u w = false) ∧
              (∀ w : Fin M, ¬ (idx.val * q ≤ w.val ∧ w.val < idx.val * q + q) → v w = false)) := by
          constructor
          · rintro ⟨h1, h2, h3⟩
            have hside (z : Fin M → Bool)
                (hz1 : ∀ i : Fin k, i ≠ idx → ∀ a : Fin q,
                  z ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ = false)
                (hz2 : (QuantumState.splitPrefix hkM z).2 = fun _ => false) :
                ∀ w : Fin M, ¬ (idx.val * q ≤ w.val ∧ w.val < idx.val * q + q) → z w = false := by
              intro w hw
              by_cases hwk : w.val < k * q
              · have hqpos : 0 < q := by
                  by_contra hq0
                  have : q = 0 := by omega
                  subst this; simp at hwk
                let i : Fin k := ⟨w.val / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                let a : Fin q := ⟨w.val % q, Nat.mod_lt w.val hqpos⟩
                have hne : i ≠ idx := by
                  intro heq
                  have hdiv : w.val / q = idx.val := congrArg Fin.val heq
                  have hdm : idx.val * q + w.val % q = w.val := by
                    rw [← hdiv, mul_comm]; exact Nat.div_add_mod w.val q
                  have hmod := Nat.mod_lt w.val hqpos
                  apply hw; constructor <;> omega
                have hw_eq : (⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ :
                    Fin M) = w := Fin.ext (by
                  dsimp [i, a]; rw [mul_comm, Nat.div_add_mod])
                simpa [hw_eq] using hz1 i hne a
              · have := congrFun hz2 ⟨w.val - k * q, by omega⟩
                simpa [QuantumState.splitPrefix_apply,
                  show k * q + (w.val - k * q) = w.val by omega]
                  using this
            exact ⟨hside u (fun i hi a => (h1 i hi a).1) h2,
              hside v (fun i hi a => (h1 i hi a).2) h3⟩
          · rintro ⟨hu, hv⟩
            refine ⟨fun i hi a => ⟨hu _ (by
                have hne : i.val ≠ idx.val := Fin.val_ne_of_ne hi
                have ha := a.isLt
                rintro ⟨hge, hlt⟩
                have hlt' : i.val < idx.val ∨ idx.val < i.val := Nat.lt_or_gt.mp hne
                rcases hlt' with h | h <;> nlinarith),
              hv _ (by
                have hne : i.val ≠ idx.val := Fin.val_ne_of_ne hi
                have ha := a.isLt
                rintro ⟨hge, hlt⟩
                have hlt' : i.val < idx.val ∨ idx.val < i.val := Nat.lt_or_gt.mp hne
                rcases hlt' with h | h <;> nlinarith)⟩,
              (funext fun j => by
                simpa [QuantumState.splitPrefix_apply] using hu ⟨k * q + j.val, by omega⟩ (by
                  have := idx.isLt; rintro ⟨_, hlt⟩; nlinarith)),
              (funext fun j => by
                simpa [QuantumState.splitPrefix_apply] using hv ⟨k * q + j.val, by omega⟩ (by
                  have := idx.isLt; rintro ⟨_, hlt⟩; nlinarith))⟩
        by_cases hL : (∀ i : Fin k, i ≠ idx → ∀ a : Fin q,
              u ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ = false ∧
              v ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ = false) ∧
            (QuantumState.splitPrefix hkM u).2 = (fun _ => false) ∧
            (QuantumState.splitPrefix hkM v).2 = (fun _ => false)
        · have hR := hiff.mp hL
          rw [ite_eq_left hL.1, ite_eq_left hR, ite_eq_left hL.2.1, ite_eq_left hL.2.2]
          simp
        · have hR := mt hiff.mpr hL
          rw [ite_eq_right hR]
          by_cases h1 : ∀ i : Fin k, i ≠ idx → ∀ a : Fin q,
              u ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ = false ∧
              v ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ = false
          · by_cases h2 : (QuantumState.splitPrefix hkM u).2 = fun _ => false
            · have h3 : (QuantumState.splitPrefix hkM v).2 ≠ fun _ => false :=
                fun h3 => hL ⟨h1, h2, h3⟩
              rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]; simp
            · rw [ite_eq_left h1, ite_eq_right h2]; simp
          · rw [ite_eq_right h1]; simp
    rw [hprod_rhs p.1 r.1]
    by_cases h0 : idx.val = 0
    · rw [dite_eq_left h0, QuantumState.toDevice_density, QuantumState.embedPrefix_density]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply, h0,
        zero_mul, zero_add]
      congr 1
      have hziff (z : Fin M → Bool) :
          (QuantumState.splitPrefix (by have := idx.isLt; nlinarith : q ≤ M) z).2 =
            (fun _ => false) ↔
          ∀ w : Fin M, ¬ (0 ≤ w.val ∧ w.val < q) → z w = false := by
        constructor
        · intro hz w hw
          have := congrFun hz ⟨w.val - q, by omega⟩
          simpa [QuantumState.splitPrefix_apply, show q + (w.val - q) = w.val by omega] using this
        · intro hw; funext j
          simpa [QuantumState.splitPrefix_apply] using hw ⟨q + j.val, by omega⟩ (by dsimp; omega)
      by_cases hp : (QuantumState.splitPrefix (by have := idx.isLt; nlinarith : q ≤ M) p.1).2 =
          fun _ => false <;>
        by_cases hr : (QuantumState.splitPrefix (by have := idx.isLt; nlinarith : q ≤ M) r.1).2 =
          fun _ => false
      · rw [ite_eq_left hp, ite_eq_left hr,
          ite_eq_left ⟨(hziff p.1).mp hp, (hziff r.1).mp hr⟩]; simp
      · rw [ite_eq_left hp, ite_eq_right hr,
          ite_eq_right (fun h => hr ((hziff r.1).mpr h.2))]; simp
      · rw [ite_eq_right hp, ite_eq_left hr,
          ite_eq_right (fun h => hp ((hziff p.1).mpr h.1))]; simp
      · rw [ite_eq_right hp, ite_eq_right hr,
          ite_eq_right (fun h => hp ((hziff p.1).mpr h.1))]; simp
    · have hidxq : idx.val * q + q ≤ M := by
        have h1 := Nat.mul_le_mul_right q (Nat.succ_le_of_lt idx.isLt)
        rw [Nat.succ_mul] at h1; omega
      have hqM : q ≤ M := by omega
      have hq_le_idxq : q ≤ idx.val * q := by
        simpa using Nat.mul_le_mul_right q (Nat.pos_of_ne_zero h0)
      let e : Fin M ≃ Fin M :=
        blockSwapEquiv (m := M) 0 (idx.val * q) q (by omega) hidxq (Or.inl (by omega))
      rw [dite_eq_right h0, permDevice_density, QuantumState.toDevice_density,
        QuantumState.embedPrefix_density]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
      have he_eq : blockSwapEquiv (m := M) 0 (idx.val * q) q
          (by have := idx.isLt; nlinarith) (by have := idx.isLt; nlinarith)
          (Or.inl (by have : 1 ≤ idx.val := Nat.pos_of_ne_zero h0; nlinarith)) = e := rfl
      rw [he_eq]
      have he_left (a : Fin q) :
          e (Fin.castLE hqM a) = ⟨idx.val * q + a.val, by have := a.isLt; omega⟩ := by
        simp only [e, blockSwapEquiv_apply, Fin.val_castLE, zero_le, true_and,
          zero_add, a.isLt, ↓reduceDIte, Nat.sub_zero]
      have hziff (z : Fin M → Bool) :
          (QuantumState.splitPrefix hqM (z ∘ e)).2 = (fun _ => false) ↔
          ∀ w : Fin M, ¬ (idx.val * q ≤ w.val ∧ w.val < idx.val * q + q) → z w = false := by
        constructor
        · intro hz w hw
          have hge : q ≤ (e w).val := by
            simp only [e, blockSwapEquiv_apply, zero_le, true_and, zero_add]
            by_cases hw1 : w.val < q
            · rw [dite_eq_left hw1]; dsimp; omega
            · rw [dite_eq_right hw1, dite_eq_right hw]; omega
          have := congrFun hz ⟨(e w).val - q, by omega⟩
          simp only [QuantumState.splitPrefix_apply, Function.comp_apply,
            show (⟨q + ((e w).val - q), by omega⟩ : Fin M) = e w from
              Fin.ext (by dsimp; omega)] at this
          have he2 : e (e w) = w := blockSwapEquiv_invol 0 (idx.val * q) q _ _ _ w
          simpa [he2] using this
        · intro hw; funext j
          simp only [QuantumState.splitPrefix_apply, Function.comp_apply]
          apply hw
          have hge : ¬ ((q + j.val : ℕ) < q) := by omega
          simp only [e, blockSwapEquiv_apply, zero_le, true_and, zero_add, hge,
            ↓reduceDIte]
          by_cases h2 : idx.val * q ≤ q + j.val ∧ q + j.val < idx.val * q + q
          · rw [dite_eq_left h2]; dsimp; rintro ⟨_, _⟩; omega
          · rw [dite_eq_right h2]; exact h2
      congr 1
      · congr 1 <;> funext a <;>
          simp only [QuantumState.splitPrefix_apply, Function.comp_apply, he_left]
      · by_cases hp : (QuantumState.splitPrefix hqM (p.1 ∘ e)).2 = fun _ => false <;>
          by_cases hr : (QuantumState.splitPrefix hqM (r.1 ∘ e)).2 = fun _ => false
        · rw [ite_eq_left hp, ite_eq_left hr,
            ite_eq_left ⟨(hziff p.1).mp hp, (hziff r.1).mp hr⟩]; simp
        · rw [ite_eq_left hp, ite_eq_right hr,
            ite_eq_right (fun h => hr ((hziff r.1).mpr h.2))]; simp
        · rw [ite_eq_right hp, ite_eq_left hr,
            ite_eq_right (fun h => hp ((hziff p.1).mpr h.1))]; simp
        · rw [ite_eq_right hp, ite_eq_right hr,
            ite_eq_right (fun h => hp ((hziff p.1).mpr h.1))]; simp
  · exact Subsingleton.elim _ _

/-- Swapping slot `j` (currently `|0^q⟩`) with the scratch output `[k * q, k * q + q)` of
`s_dev : DeviceState w Unit Unit` placed at `[k * q, k * q + w)`, then tracing out `[k * q, M)`,
produces `QuantumState.tensorTuple (Function.update f j
((deviceToQuantumState s_dev).traceSuffix hqw))`. -/
theorem traceSuffix_permDevice_swapBlock_slot {q w k M : ℕ} (hqw : q ≤ w)
    (hkwM : k * q + w ≤ M) (j : Fin k) (f : Fin k → QuantumState q)
    (hfj : f j = QuantumState.zero q) (s_dev : DeviceState w Unit Unit) :
    (deviceToQuantumState (permDevice
      (blockSwapEquiv (j.val * q) (k * q) q
        (by have := j.isLt; nlinarith) (by omega)
        (Or.inl (by have := j.isLt; nlinarith)))
      (productDevice (off := k * q) hkwM s_dev
        ((QuantumState.tensorTuple f).embedPrefix (by omega : k * q ≤ M - w))))).traceSuffix
      (by omega : k * q ≤ M) =
    QuantumState.tensorTuple (Function.update f j ((deviceToQuantumState s_dev).traceSuffix hqw))
    := by
  have hjq : j.val * q + q ≤ k * q := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
  let e : Fin M ≃ Fin M := blockSwapEquiv (m := M) (j.val * q) (k * q) q
    (by omega) (by omega) (Or.inl (by omega))
  have he_goal : blockSwapEquiv (m := M) (j.val * q) (k * q) q
      (by have := j.isLt; nlinarith) (by omega)
      (Or.inl (by have := j.isLt; nlinarith)) = e := rfl
  rw [he_goal]
  ext u v
  rw [QuantumState.traceSuffix_density, partialTraceRight_apply, tensorTuple_density]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    deviceToQuantumState_density, permDevice_density, productDevice_density,
    QuantumState.embedPrefix_density, Matrix.kroneckerMap_apply, tensorTuple_density]
  let eZ : (Fin (M - k * q) → Bool) ≃
      (Fin q → Bool) × ((Fin (w - q) → Bool) × (Fin (M - w - k * q) → Bool)) :=
    { toFun := fun z =>
        (fun a => z ⟨a.val, by omega⟩,
         (fun b => z ⟨q + b.val, by omega⟩,
          fun c => z ⟨w + c.val, by omega⟩))
      invFun := fun abc i =>
        if h1 : i.val < q then abc.1 ⟨i.val, h1⟩
        else if h2 : i.val < w then abc.2.1 ⟨i.val - q, by omega⟩
        else abc.2.2 ⟨i.val - w, by omega⟩
      left_inv := fun z => by
        funext i
        by_cases h1 : i.val < q
        · simp [h1]
        · by_cases h2 : i.val < w
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg z (Fin.ext (by dsimp; omega))
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg z (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨a, b, c⟩ => by
        refine Prod.ext (funext fun i => by simp [i.isLt]) (Prod.ext ?_ ?_)
        · funext i
          have hn1 : ¬ (q + i.val < q) := by omega
          have h2 : q + i.val < w := by omega
          simp only [hn1, h2, ↓reduceDIte]
          exact congrArg b (Fin.ext (by dsimp; omega))
        · funext i
          have hn1 : ¬ (w + i.val < q) := by omega
          have hn2 : ¬ (w + i.val < w) := by omega
          simp only [hn1, hn2, ↓reduceDIte]
          exact congrArg c (Fin.ext (by dsimp; omega)) }
  rw [← Equiv.sum_comp eZ.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hcoord_sdev (x : Fin (k * q) → Bool) (z0 : Fin q → Bool) (z1 : Fin (w - q) → Bool)
      (z2 : Fin (M - w - k * q) → Bool) :
      (splitBlock (off := k * q) hkwM
        ((QuantumState.splitPrefix (by omega : k * q ≤ M)).symm
          (x, eZ.symm (z0, z1, z2)) ∘ e)).1 =
      (QuantumState.splitPrefix hqw).symm
        (fun a => x ⟨j.val * q + a.val, by have := j.isLt; have := a.isLt; nlinarith⟩, z1) := by
    funext i
    simp only [splitBlock_apply,
      QuantumState.splitPrefix_symm_apply, Equiv.coe_fn_symm_mk,
      Function.comp_apply, e, blockSwapEquiv_apply, eZ]
    by_cases hi : i.val < q
    · have hn1 : ¬ (j.val * q ≤ k * q + i.val ∧ k * q + i.val < j.val * q + q) := by omega
      have h2 : k * q ≤ k * q + i.val ∧ k * q + i.val < k * q + q := by omega
      have hlt : j.val * q + (k * q + i.val - k * q) < k * q := by omega
      simp only [hn1, h2, and_self, hlt, hi, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp; omega))
    · have hn1 : ¬ (j.val * q ≤ k * q + i.val ∧ k * q + i.val < j.val * q + q) := by omega
      have hn2 : ¬ (k * q ≤ k * q + i.val ∧ k * q + i.val < k * q + q) := by omega
      have hge : ¬ (k * q + i.val < k * q) := by omega
      have hsub1 : ¬ (k * q + i.val - k * q < q) := by omega
      have hsub2 : k * q + i.val - k * q < w := by omega
      simp only [hn1, hn2, hge, hsub1, hsub2, hi, ↓reduceDIte]
      exact congrArg z1 (Fin.ext (by dsimp; omega))
  have hcoord_slot (x : Fin (k * q) → Bool) (z0 : Fin q → Bool) (z1 : Fin (w - q) → Bool)
      (z2 : Fin (M - w - k * q) → Bool) (i : Fin k) (a : Fin q) :
      (QuantumState.splitPrefix (by omega : k * q ≤ M - w)
        (splitBlock (off := k * q) hkwM
          ((QuantumState.splitPrefix (by omega : k * q ≤ M)).symm
            (x, eZ.symm (z0, z1, z2)) ∘ e)).2).1
        ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ =
      if i = j then z0 a
      else x ⟨i.val * q + a.val, by have := i.isLt; have := a.isLt; nlinarith⟩ := by
    simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
      splitBlock_apply, Equiv.coe_fn_symm_mk,
      Function.comp_apply, Fin.val_castLE, e, blockSwapEquiv_apply, eZ]
    have hlt_kq : i.val * q + a.val < k * q := by have := i.isLt; have := a.isLt; nlinarith
    simp only [hlt_kq, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      have h1 : i.val * q ≤ i.val * q + a.val ∧ i.val * q + a.val < i.val * q + q := by
        have := a.isLt; omega
      have hge : ¬ (k * q + (i.val * q + a.val - i.val * q) < k * q) := by omega
      have hltq : k * q + (i.val * q + a.val - i.val * q) - k * q < q := by
        have := a.isLt; omega
      simp only [h1, and_self, hge, hltq, ↓reduceDIte, ↓reduceIte]
      exact congrArg z0 (Fin.ext (by dsimp; omega))
    · have hn1 : ¬ (j.val * q ≤ i.val * q + a.val ∧ i.val * q + a.val < j.val * q + q) := by
        have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
        have ha := a.isLt
        rcases Nat.lt_or_gt.mp hne with h | h <;> rintro ⟨_, _⟩ <;> nlinarith
      have hn2 : ¬ (k * q ≤ i.val * q + a.val ∧ i.val * q + a.val < k * q + q) := by omega
      simp only [hn1, hn2, hlt_kq, hij, ↓reduceDIte, ↓reduceIte]
  have hcoord_tail (x : Fin (k * q) → Bool) (z0 : Fin q → Bool) (z1 : Fin (w - q) → Bool)
      (z2 : Fin (M - w - k * q) → Bool) :
      (QuantumState.splitPrefix (by omega : k * q ≤ M - w)
        (splitBlock (off := k * q) hkwM
          ((QuantumState.splitPrefix (by omega : k * q ≤ M)).symm
            (x, eZ.symm (z0, z1, z2)) ∘ e)).2).2 = z2 := by
    funext c
    simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
      splitBlock_apply, Equiv.coe_fn_symm_mk,
      Function.comp_apply, e, blockSwapEquiv_apply, eZ]
    have hge1 : ¬ (k * q + c.val < k * q) := by omega
    have hn1 : ¬ (j.val * q ≤ k * q + c.val + w ∧ k * q + c.val + w < j.val * q + q) := by omega
    have hn2 : ¬ (k * q ≤ k * q + c.val + w ∧ k * q + c.val + w < k * q + q) := by omega
    have hge2 : ¬ (k * q + c.val + w < k * q) := by omega
    have hn3 : ¬ (k * q + c.val + w - k * q < q) := by omega
    have hn4 : ¬ (k * q + c.val + w - k * q < w) := by omega
    simp only [hge1, hn1, hn2, hge2, hn3, hn4, ↓reduceIte, ↓reduceDIte]
    exact congrArg z2 (Fin.ext (by dsimp; omega))
  simp_rw [hcoord_sdev, hcoord_tail]
  have hsum_z0 : ∀ z0 : Fin q → Bool, z0 ≠ (fun _ => false) →
      (∑ z1 : Fin (w - q) → Bool, ∑ z2 : Fin (M - w - k * q) → Bool,
        s_dev.density
            ((QuantumState.splitPrefix hqw).symm
              (fun a => u ⟨j.val * q + a.val, by have := j.isLt; have := a.isLt; nlinarith⟩, z1),
              ())
            ((QuantumState.splitPrefix hqw).symm
              (fun a => v ⟨j.val * q + a.val, by have := j.isLt; have := a.isLt; nlinarith⟩, z1),
              ()) *
          ((∏ i : Fin k, (f i).density
              (fun r => (QuantumState.splitPrefix (by omega : k * q ≤ M - w)
                (splitBlock (off := k * q) hkwM
                  ((QuantumState.splitPrefix (by omega : k * q ≤ M)).symm
                    (u, eZ.symm (z0, z1, z2)) ∘ e)).2).1
                ⟨i.val * q + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩)
              (fun r => (QuantumState.splitPrefix (by omega : k * q ≤ M - w)
                (splitBlock (off := k * q) hkwM
                  ((QuantumState.splitPrefix (by omega : k * q ≤ M)).symm
                    (v, eZ.symm (z0, z1, z2)) ∘ e)).2).1
                ⟨i.val * q + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩)) *
            (QuantumState.zero (M - w - k * q)).density z2 z2)) = 0 := by
    intro z0 hz0
    refine Finset.sum_eq_zero fun z1 _ => Finset.sum_eq_zero fun z2 _ => ?_
    have hzero_j : (∏ i : Fin k, (f i).density
        (fun r => (QuantumState.splitPrefix (by omega : k * q ≤ M - w)
          (splitBlock (off := k * q) hkwM
            ((QuantumState.splitPrefix (by omega : k * q ≤ M)).symm
              (u, eZ.symm (z0, z1, z2)) ∘ e)).2).1
          ⟨i.val * q + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩)
        (fun r => (QuantumState.splitPrefix (by omega : k * q ≤ M - w)
          (splitBlock (off := k * q) hkwM
            ((QuantumState.splitPrefix (by omega : k * q ≤ M)).symm
              (v, eZ.symm (z0, z1, z2)) ∘ e)).2).1
          ⟨i.val * q + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp_rw [hcoord_slot _ _ _ _ j]
      simp [hfj, QuantumState.zero_density, pureState_apply, ket_apply, hz0]
    rw [hzero_j, zero_mul, mul_zero]
  rw [Finset.sum_eq_single (fun _ => false) (fun z0 _ hz0 => hsum_z0 z0 hz0)
    (fun hm => absurd (Finset.mem_univ _) hm)]
  have hprod_0 (z1 : Fin (w - q) → Bool) (z2 : Fin (M - w - k * q) → Bool) :
      (∏ i : Fin k, (f i).density
        (fun r => (QuantumState.splitPrefix (by omega : k * q ≤ M - w)
          (splitBlock (off := k * q) hkwM
            ((QuantumState.splitPrefix (by omega : k * q ≤ M)).symm
              (u, eZ.symm (fun _ => false, z1, z2)) ∘ e)).2).1
          ⟨i.val * q + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩)
        (fun r => (QuantumState.splitPrefix (by omega : k * q ≤ M - w)
          (splitBlock (off := k * q) hkwM
            ((QuantumState.splitPrefix (by omega : k * q ≤ M)).symm
              (v, eZ.symm (fun _ => false, z1, z2)) ∘ e)).2).1
          ⟨i.val * q + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩)) =
      ∏ i ∈ Finset.univ.erase j, (f i).density
        (fun r => u ⟨i.val * q + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩)
        (fun r => v ⟨i.val * q + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hj_one : (f j).density
        (fun r => (QuantumState.splitPrefix (by omega : k * q ≤ M - w)
          (splitBlock (off := k * q) hkwM
            ((QuantumState.splitPrefix (by omega : k * q ≤ M)).symm
              (u, eZ.symm (fun _ => false, z1, z2)) ∘ e)).2).1
          ⟨j.val * q + r.val, by have := j.isLt; have := r.isLt; nlinarith⟩)
        (fun r => (QuantumState.splitPrefix (by omega : k * q ≤ M - w)
          (splitBlock (off := k * q) hkwM
            ((QuantumState.splitPrefix (by omega : k * q ≤ M)).symm
              (v, eZ.symm (fun _ => false, z1, z2)) ∘ e)).2).1
          ⟨j.val * q + r.val, by have := j.isLt; have := r.isLt; nlinarith⟩) = 1 := by
      simp_rw [hcoord_slot _ _ _ _ j]
      simp [hfj, QuantumState.zero_density, pureState_apply, ket_apply]
    rw [hj_one, one_mul]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    simp_rw [hcoord_slot _ _ _ _ i, ite_eq_right hne]
  simp_rw [hprod_0]
  have htr_z2 : (∑ z2 : Fin (M - w - k * q) → Bool,
      (QuantumState.zero (M - w - k * q)).density z2 z2) = 1 :=
    (QuantumState.zero (M - w - k * q)).isDensityMatrix.trace_eq_one
  simp_rw [← mul_assoc]
  simp_rw [← Finset.mul_sum, htr_z2, mul_one, ← Finset.sum_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  · rw [QuantumState.traceSuffix_density, partialTraceRight_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
      deviceToQuantumState_density]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-! ### Zero-Offset Shifted Sub-Program Helpers -/

/-- Tracing out `[q, M)` after placing `s_dev` at offset `0` in `M` qubits (with `|0^(M-w)⟩`
ancillas) equals tracing out `[q, w)` of `s_dev`. -/
theorem traceSuffix_productDevice_zero {q w M : ℕ} (hqw : q ≤ w) (hwM : w ≤ M)
    (s_dev : DeviceState w Unit Unit) :
    (deviceToQuantumState
      (productDevice (off := 0) (by simpa using hwM) s_dev
        (QuantumState.zero (M - w)))).traceSuffix (le_trans hqw hwM) =
      (deviceToQuantumState s_dev).traceSuffix hqw := by
  have h0wM : 0 + w ≤ M := by simpa using hwM
  have hqM : q ≤ M := le_trans hqw hwM
  ext u v
  rw [QuantumState.traceSuffix_density, QuantumState.traceSuffix_density,
    partialTraceRight_apply, partialTraceRight_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    deviceToQuantumState_density, productDevice_density]
  let eS : (Fin (M - q) → Bool) ≃ (Fin (w - q) → Bool) × (Fin (M - w) → Bool) :=
    { toFun := fun z => (fun a => z ⟨a.val, by omega⟩, fun b => z ⟨w - q + b.val, by omega⟩)
      invFun := fun ab i =>
        if hi : i.val < w - q then ab.1 ⟨i.val, hi⟩ else ab.2 ⟨i.val - (w - q), by omega⟩
      left_inv := fun z => by
        funext i
        by_cases hi : i.val < w - q
        · simp [hi]
        · simp only [hi, ↓reduceDIte]; exact congrArg z (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => by simp [i.isLt]) (funext fun i => ?_)
        have hnot : ¬ (w - q + i.val < w - q) := by omega
        simp only [hnot, ↓reduceDIte]; exact congrArg b (Fin.ext (by dsimp; omega)) }
  rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
  have h1 (x : Fin q → Bool) (a : Fin (w - q) → Bool) (b : Fin (M - w) → Bool) :
      (splitBlock (off := 0) h0wM ((QuantumState.splitPrefix hqM).symm
        (x, eS.symm (a, b)))).1 = (QuantumState.splitPrefix hqw).symm (x, a) := by
    funext i
    simp only [splitBlock_apply,
      QuantumState.splitPrefix_symm_apply, Equiv.coe_fn_symm_mk,
      zero_add, eS]
    by_cases hi : i.val < q
    · simp [hi]
    · have hlt : i.val - q < w - q := by omega
      simp [hi, hlt]
  have h2 (x : Fin q → Bool) (a : Fin (w - q) → Bool) (b : Fin (M - w) → Bool) :
      (splitBlock (off := 0) h0wM ((QuantumState.splitPrefix hqM).symm
        (x, eS.symm (a, b)))).2 = b := by
    funext i
    simp only [splitBlock_apply,
      QuantumState.splitPrefix_symm_apply, Equiv.coe_fn_symm_mk,
      Nat.not_lt_zero, ↓reduceIte, eS]
    have hn1 : ¬ (i.val + w < q) := by omega
    have hn2 : ¬ (i.val + w - q < w - q) := by omega
    simp only [hn1, hn2, ↓reduceDIte]
    exact congrArg b (Fin.ext (by dsimp; omega))
  simp_rw [h1, h2, ← Finset.mul_sum]
  have htr : (∑ b : Fin (M - w) → Bool, (QuantumState.zero (M - w)).density b b) = 1 :=
    (QuantumState.zero (M - w)).isDensityMatrix.trace_eq_one
  simp_rw [htr, mul_one]

/-- Running a shifted `ClassicalQPT` algorithm at offset `0` on `zeroDevice M` outputs
`A.eval x`. -/
theorem runWith_shiftProgram_zero_classical (A : ClassicalQPT) (x : List Bool)
    {M : ℕ} (hwM : A.width x.length ≤ M) :
    (ProbOracleComp.runWith (qHandler M)
      (shiftProgram 0 (A.width x.length) (A.program x))
      (zeroDevice M)).map Prod.fst = A.eval x := by
  have h0wM : 0 + A.width x.length ≤ M := by simpa using hwM
  rw [← productDevice_zero (off := 0) h0wM, runWith_shiftProgram_product (off := 0) h0wM,
    PMF.map_comp, ClassicalQPT.eval_eq]
  rfl

/-- Running a shifted `ClassicalEncObf.obfProgram` at offset `0` on `zeroDevice M` outputs
`O.obfEval lam C`. -/
theorem runWith_shiftProgram_zero_classicalObf {X Y : Mode} (O : ClassicalEncObf X Y)
    (lam : ℕ) (C : BoolCircuit) {M : ℕ} (hwM : O.obfWidth lam C.1 C.2.size ≤ M) :
    (ProbOracleComp.runWith (qHandler M)
      (shiftProgram 0 (O.obfWidth lam C.1 C.2.size) (O.obfProgram (lam, C)))
      (zeroDevice M)).map Prod.fst = O.obfEval lam C := by
  have h0wM : 0 + O.obfWidth lam C.1 C.2.size ≤ M := by simpa using hwM
  rw [← productDevice_zero (off := 0) h0wM, runWith_shiftProgram_product (off := 0) h0wM,
    PMF.map_comp, ClassicalEncObf.obfEval_eq]
  rfl

/-- Running a shifted `QuantumInputQPT` algorithm at offset `0` on `ρ.toDevice hqM` outputs
`A.eval cls ρ`. -/
theorem runWith_shiftProgram_zero_quantumInput (A : QuantumInputQPT) (cls : List Bool)
    {q M : ℕ} (hqM : q ≤ M) (hwM : A.width cls.length q ≤ M) (ρ : QuantumState q) :
    (ProbOracleComp.runWith (qHandler M)
      (shiftProgram 0 (A.width cls.length q) (A.program (cls, q)))
      (ρ.toDevice hqM)).map Prod.fst = A.eval cls ρ := by
  have h0wAM : 0 + A.width cls.length q ≤ M := by simpa using hwM
  have hprod : ρ.toDevice hqM =
      productDevice (off := 0) h0wAM (ρ.toDevice (A.inWidth_le cls.length q))
        (QuantumState.zero (M - A.width cls.length q)) := by
    apply DeviceState.ext
    · ext u v
      rw [productDevice_density, QuantumState.toDevice_density, QuantumState.toDevice_density,
        QuantumState.embedPrefix_density, QuantumState.embedPrefix_density]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
      have hqA := A.inWidth_le cls.length q
      have hp1 (y : Fin M → Bool) :
          (QuantumState.splitPrefix hqA (splitBlock (off := 0) h0wAM y).1).1 =
          (QuantumState.splitPrefix hqM y).1 := by
        funext i; simp only [QuantumState.splitPrefix_apply,
          splitBlock_apply]
        exact congrArg y (Fin.ext (by simp))
      have hiff (y : Fin M → Bool) :
          (QuantumState.splitPrefix hqM y).2 = (fun _ => false) ↔
          (QuantumState.splitPrefix hqA (splitBlock (off := 0) h0wAM y).1).2 = (fun _ => false) ∧
            (splitBlock (off := 0) h0wAM y).2 = (fun _ => false) := by
        constructor
        · intro hy
          refine ⟨funext fun i => ?_, funext fun i => ?_⟩
          · simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using congrFun hy ⟨i.val,
            by omega⟩
          · have hiLt := i.isLt
            have := congrFun hy ⟨A.width cls.length q - q + i.val, by omega⟩
            simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
              show q + (A.width cls.length q - q + i.val) = i.val + A.width cls.length q by
                omega] using this
        · rintro ⟨h1, h2⟩
          funext i
          by_cases hi : q + i.val < A.width cls.length q
          · simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using congrFun h1 ⟨i.val,
            by omega⟩
          · have hiLt := i.isLt
            have := congrFun h2 ⟨q + i.val - A.width cls.length q, by omega⟩
            simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
              show q + i.val - A.width cls.length q + A.width cls.length q = q + i.val by
                omega] using this
      rw [hp1 u.1, hp1 v.1]
      by_cases hu : (QuantumState.splitPrefix hqM u.1).2 = fun _ => false <;>
        by_cases hv : (QuantumState.splitPrefix hqM v.1).2 = fun _ => false
      · have hu' := (hiff u.1).mp hu; have hv' := (hiff v.1).mp hv
        simp [hu, hv, hu'.1, hu'.2, hv'.1, hv'.2]
      · have hv' := mt (hiff v.1).mpr hv
        by_cases h1 : (QuantumState.splitPrefix hqA
            (splitBlock (off := 0) h0wAM v.1).1).2 = fun _ => false
        · have h2 : (splitBlock (off := 0) h0wAM v.1).2 ≠ fun _ => false := fun h2 => hv' ⟨h1, h2⟩
          simp [hu, hv, h2]
        · simp [hu, hv, h1]
      · have hu' := mt (hiff u.1).mpr hu
        by_cases h1 : (QuantumState.splitPrefix hqA
            (splitBlock (off := 0) h0wAM u.1).1).2 = fun _ => false
        · have h2 : (splitBlock (off := 0) h0wAM u.1).2 ≠ fun _ => false := fun h2 => hu' ⟨h1, h2⟩
          simp [hu, hv, h2]
        · simp [hu, hv, h1]
      · have hu' := mt (hiff u.1).mpr hu
        by_cases h1 : (QuantumState.splitPrefix hqA
            (splitBlock (off := 0) h0wAM u.1).1).2 = fun _ => false
        · have h2 : (splitBlock (off := 0) h0wAM u.1).2 ≠ fun _ => false := fun h2 => hu' ⟨h1, h2⟩
          simp [hu, hv, h2]
        · simp [hu, hv, h1]
    · exact Subsingleton.elim _ _
  rw [hprod, runWith_shiftProgram_product (off := 0) h0wAM, PMF.map_comp, QuantumInputQPT.eval_eq]
  rfl

/-! ### Single-Copy Obfuscation Feeding Combinators -/

/-- Feed a single classical obfuscation `O.obf(lam, C)` into `A : ClassicalQPT` along with
auxiliary classical data `cls`: input is `(lam, (C, cls))`, and `A` receives `(obfC, cls)`. -/
theorem ClassicalEncObf.exists_feedSingle {X Y : Mode} (O : ClassicalEncObf X Y)
    (A : ClassicalQPT) :
    ∃ F : ClassicalQPT, ∀ (lam : ℕ) (C : BoolCircuit) (cls : List Bool),
      F.eval (encPair encUnary (encPair (Boolean.encCircuit 1) encBits) (lam, (C, cls))) =
        (O.obfEval lam C).bind (fun obfC => A.eval (encPair encBits encBits (obfC, cls))) := by
  let E := encPair encUnary (encPair (Boolean.encCircuit 1) encBits)
  obtain ⟨cO, dO, hpbO⟩ := exists_poly_bound O.polyTime_obfWidth
  obtain ⟨cL, dL, hlenO⟩ := O.obfOraclePPT.length_le
  obtain ⟨cA, dA, hpbA⟩ := exists_poly_bound A.polyTime_width
  let W (L : ℕ) : ℕ :=
    max (cO * (2 * (2 * L + 1 + L) + 1 + L + 1) ^ dO)
      (cA * (2 * (cL * (L + 1) ^ dL) + 1 + L + 1) ^ dA)
  have hW : ComputableInPolyTime W encUnary encUnary := by
    have hL := ComputableInPolyTime.id' (encIn := encUnary)
    have h1 := (ComputableInPolyTime.const cO).unary_mul'
      ((ComputableInPolyTime.unary_pow dO).comp
        (((((ComputableInPolyTime.const 2).unary_mul'
          ((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
            hL)).unary_add' (.const 1)).unary_add' hL).unary_add' (.const 1)))
    have h2 := (ComputableInPolyTime.const cA).unary_mul'
      ((ComputableInPolyTime.unary_pow dA).comp
        (((((ComputableInPolyTime.const 2).unary_mul'
          ((ComputableInPolyTime.const cL).unary_mul'
            ((ComputableInPolyTime.unary_pow dL).comp (hL.unary_add' (.const 1))))).unary_add'
            (.const 1)).unary_add' hL).unary_add' (.const 1)))
    exact ComputableInPolyTime.unary_max.comp (h1.prod h2)
  let prog (p : ℕ × (BoolCircuit × List Bool)) : WordOracleComp DeviceOp (List Bool) := do
    let obfC ← shiftProgram 0 (O.obfWidth p.1 p.2.1.1 p.2.1.2.size) (O.obfProgram (p.1, p.2.1))
    resetRange 0 (W (E p).length)
    let inp := encPair encBits encBits (obfC, p.2.2)
    shiftProgram 0 (A.width inp.length) (A.program inp)
  have hprog : IsOraclePPTOn (Operation := DeviceOp) E encBits prog := by
    have hlam := ComputableInPolyTime.fst encUnary (encPair (Boolean.encCircuit 1) encBits)
    have hp2 := ComputableInPolyTime.snd encUnary (encPair (Boolean.encCircuit 1) encBits)
    have hC := (ComputableInPolyTime.fst (Boolean.encCircuit 1) encBits).comp hp2
    have hcls := (ComputableInPolyTime.snd (Boolean.encCircuit 1) encBits).comp hp2
    have hn := computableInPolyTime_circuit_inLen.comp hC
    have hs := computableInPolyTime_circuit_size.comp hC
    have hwO := O.polyTime_obfWidth.comp ((hlam.prod hn).prod hs)
    have hL : ComputableInPolyTime (fun p : ℕ × (BoolCircuit × List Bool) => (E p).length)
        E encUnary :=
      ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := E)))
    have h1 := isOraclePPTOn_shiftProgram O.obfOraclePPT (hlam.prod hC) (.const 0) hwO
    have hreset := isOraclePPTOn_resetRange (.const 0)
      ((hW.comp hL).comp (ComputableInPolyTime.fst E encBits))
    have hrun : IsOraclePPTOn (Operation := DeviceOp) (encPair (encPair E encBits) encUnit) encBits
        (fun r : ((ℕ × (BoolCircuit × List Bool)) × List Bool) × Unit =>
          let inp := encPair encBits encBits (r.1.2, r.1.1.2.2)
          shiftProgram 0 (A.width inp.length) (A.program inp)) := by
      have hr1 := ComputableInPolyTime.fst (encPair E encBits) encUnit
      have hobf := (ComputableInPolyTime.snd E encBits).comp hr1
      have hcls' := hcls.comp ((ComputableInPolyTime.fst E encBits).comp hr1)
      have hinp := ComputableInPolyTime.encoding_comp (hobf.prod hcls')
      exact isOraclePPTOn_shiftProgram A.oraclePPT hinp (.const 0)
        (A.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
    exact h1.bind_with (hreset.bind_with hrun)
  obtain ⟨F, hF⟩ := exists_classicalQPT_ofOraclePPTOn W hW prog hprog
  refine ⟨F, fun lam C cls => ?_⟩
  rw [hF (lam, (C, cls))]
  set L := (E (lam, (C, cls))).length
  set M := W L
  set wO := O.obfWidth lam C.1 C.2.size
  have hlamL : lam ≤ L := by
    simp only [L, E, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hCL : (Boolean.encCircuit 1 C).length ≤ L := by
    simp only [L, E, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hclsL : cls.length ≤ L := by
    simp only [L, E, length_encPair, encUnary_apply, encBits, Function.Embedding.coe_refl, id_eq,
      List.length_replicate]; omega
  have hnL : C.1 ≤ L := le_trans (inLen_le_length_encCircuit C) hCL
  have hsL : C.2.size ≤ L := le_trans (size_le_length_encCircuit C) hCL
  have htri_le : ((encPair (encPair encUnary encUnary) encUnary) ((lam, C.1), C.2.size)).length ≤
      2 * (2 * L + 1 + L) + 1 + L := by
    simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hwO_le : wO ≤ M := by
    have h1 := hpbO ((lam, C.1), C.2.size)
    exact le_trans (le_trans h1 (Nat.mul_le_mul_left cO
      (Nat.pow_le_pow_left (by omega) dO))) (le_max_left _ _)
  have h0wO : 0 + wO ≤ M := by simpa using hwO_le
  have hpair_le : (encPair encUnary (Boolean.encCircuit 1) (lam, C)).length ≤ L := by
    simp only [L, E, length_encPair, encUnary_apply, List.length_replicate]; omega
  dsimp only [prog]
  rw [ProbOracleComp.runWith_bind, ← productDevice_zero (off := 0) h0wO,
    runWith_shiftProgram_product (off := 0) h0wO, PMF.map_bind, PMF.bind_map,
    ClassicalEncObf.obfEval_eq, PMF.bind_map]
  refine pmf_bind_congr_support _ _ _ fun p hp => ?_
  dsimp only [Function.comp_apply]
  rw [ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind]
  have hobf_len : p.1.length ≤ cL * (L + 1) ^ dL := by
    have h1 := hlenO (lam, C) (DeviceState wO Unit Unit) (qHandler wO) (zeroDevice wO) p.2 p.1 hp
    exact le_trans h1 (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (by omega) dL))
  have hinp_len :
      (encPair encBits encBits (p.1, cls)).length ≤ 2 * (cL * (L + 1) ^ dL) + 1 + L := by
    simp only [length_encPair, encBits, Function.Embedding.coe_refl, id_eq]; omega
  have hwA_le : A.width (encPair encBits encBits (p.1, cls)).length ≤ M := by
    have h1 := hpbA (encPair encBits encBits (p.1, cls)).length
    simp only [encUnary_apply, List.length_replicate] at h1
    exact le_trans (le_trans h1 (Nat.mul_le_mul_left cA
      (Nat.pow_le_pow_left (by omega) dA))) (le_max_right _ _)
  exact runWith_shiftProgram_zero_classical A (encPair encBits encBits (p.1, cls)) hwA_le

/-- Feed a single quantum obfuscation `O.obf(lam, C)` into `A : QuantumInputQPT` along with
auxiliary classical data `cls`: input is `(lam, (C, cls))`, and `A` receives `(cls, ρ)`. -/
theorem QuantumEncObf.exists_feedSingle (O : QuantumEncObf) (A : QuantumInputQPT) :
    ∃ F : ClassicalQPT, ∀ (lam : ℕ) (C : BoolCircuit) (cls : List Bool),
      F.eval (encPair encUnary (encPair (Boolean.encCircuit 1) encBits) (lam, (C, cls))) =
        (O.obfEval lam C).bind (fun ρ => A.eval cls ρ) := by
  let E := encPair encUnary (encPair (Boolean.encCircuit 1) encBits)
  obtain ⟨cO, dO, hpbO⟩ := exists_poly_bound O.polyTime_width
  obtain ⟨cQ, dQ, hpbQ⟩ := exists_poly_bound O.polyTime_outWidth
  obtain ⟨cA, dA, hpbA⟩ := exists_poly_bound A.polyTime_width
  let W (L : ℕ) : ℕ :=
    let qB := cQ * (2 * (2 * L + 1 + L) + 1 + L + 1) ^ dQ
    max (cO * (2 * (2 * L + 1 + L) + 1 + L + 1) ^ dO)
      (cA * (2 * L + 1 + qB + 1) ^ dA)
  have hW : ComputableInPolyTime W encUnary encUnary := by
    have hL := ComputableInPolyTime.id' (encIn := encUnary)
    have htri := ((((ComputableInPolyTime.const 2).unary_mul'
      ((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
        hL)).unary_add' (.const 1)).unary_add' hL).unary_add' (.const 1)
    have hqB := (ComputableInPolyTime.const cQ).unary_mul'
      ((ComputableInPolyTime.unary_pow dQ).comp htri)
    have h1 := (ComputableInPolyTime.const cO).unary_mul'
      ((ComputableInPolyTime.unary_pow dO).comp htri)
    have h2 := (ComputableInPolyTime.const cA).unary_mul'
      ((ComputableInPolyTime.unary_pow dA).comp
        (((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
          hqB).unary_add' (.const 1)))
    exact ComputableInPolyTime.unary_max.comp (h1.prod h2)
  let prog (p : ℕ × (BoolCircuit × List Bool)) : WordOracleComp DeviceOp (List Bool) :=
    let q := O.outWidth p.1 p.2.1.1 p.2.1.2.size
    do
      shiftProgram 0 (O.width p.1 p.2.1.1 p.2.1.2.size) (O.program (p.1, p.2.1))
      resetRange q (W (E p).length - q)
      shiftProgram 0 (A.width p.2.2.length q) (A.program (p.2.2, q))
  have hprog : IsOraclePPTOn (Operation := DeviceOp) E encBits prog := by
    have hlam := ComputableInPolyTime.fst encUnary (encPair (Boolean.encCircuit 1) encBits)
    have hp2 := ComputableInPolyTime.snd encUnary (encPair (Boolean.encCircuit 1) encBits)
    have hC := (ComputableInPolyTime.fst (Boolean.encCircuit 1) encBits).comp hp2
    have hcls := (ComputableInPolyTime.snd (Boolean.encCircuit 1) encBits).comp hp2
    have hn := computableInPolyTime_circuit_inLen.comp hC
    have hs := computableInPolyTime_circuit_size.comp hC
    have hwO := O.polyTime_width.comp ((hlam.prod hn).prod hs)
    have hqO := O.polyTime_outWidth.comp ((hlam.prod hn).prod hs)
    have hL : ComputableInPolyTime (fun p : ℕ × (BoolCircuit × List Bool) => (E p).length)
        E encUnary :=
      ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := E)))
    have hM := hW.comp hL
    have h1 := isOraclePPTOn_shiftProgram O.oraclePPT (hlam.prod hC) (.const 0) hwO
    have h2 : IsOraclePPTOn (Operation := DeviceOp) (encPair E encUnit) encUnit
        (fun r : (ℕ × (BoolCircuit × List Bool)) × Unit =>
          resetRange (O.outWidth r.1.1 r.1.2.1.1 r.1.2.1.2.size)
            (W (E r.1).length - O.outWidth r.1.1 r.1.2.1.1 r.1.2.1.2.size)) := by
      have hr1 := ComputableInPolyTime.fst E encUnit
      exact isOraclePPTOn_resetRange (hqO.comp hr1) ((hM.comp hr1).unary_sub' (hqO.comp hr1))
    have h3 : IsOraclePPTOn (Operation := DeviceOp) (encPair (encPair E encUnit) encUnit) encBits
        (fun r : ((ℕ × (BoolCircuit × List Bool)) × Unit) × Unit =>
          let q := O.outWidth r.1.1.1 r.1.1.2.1.1 r.1.1.2.1.2.size
          shiftProgram 0 (A.width r.1.1.2.2.length q) (A.program (r.1.1.2.2, q))) := by
      have hr11 := (ComputableInPolyTime.fst E encUnit).comp
        (ComputableInPolyTime.fst (encPair E encUnit) encUnit)
      have hq' := hqO.comp hr11
      have hcls' := hcls.comp hr11
      exact isOraclePPTOn_shiftProgram A.oraclePPT (hcls'.prod hq') (.const 0)
        (A.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hcls').prod hq'))
    exact h1.bind_with (h2.bind_with h3)
  obtain ⟨F, hF⟩ := exists_classicalQPT_ofOraclePPTOn W hW prog hprog
  refine ⟨F, fun lam C cls => ?_⟩
  rw [hF (lam, (C, cls))]
  set L := (E (lam, (C, cls))).length
  set M := W L
  set w := O.width lam C.1 C.2.size
  set q := O.outWidth lam C.1 C.2.size
  have hlamL : lam ≤ L := by
    simp only [L, E, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hCL : (Boolean.encCircuit 1 C).length ≤ L := by
    simp only [L, E, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hclsL : cls.length ≤ L := by
    simp only [L, E, length_encPair, encUnary_apply, encBits, Function.Embedding.coe_refl, id_eq,
      List.length_replicate]; omega
  have hnL : C.1 ≤ L := le_trans (inLen_le_length_encCircuit C) hCL
  have hsL : C.2.size ≤ L := le_trans (size_le_length_encCircuit C) hCL
  have htri_le : ((encPair (encPair encUnary encUnary) encUnary) ((lam, C.1), C.2.size)).length ≤
      2 * (2 * L + 1 + L) + 1 + L := by
    simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hw_le : w ≤ M :=
    le_trans (le_trans (hpbO ((lam, C.1), C.2.size))
      (Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (by omega) dO))) (le_max_left _ _)
  have hq_le_qB : q ≤ cQ * (2 * (2 * L + 1 + L) + 1 + L + 1) ^ dQ :=
    le_trans (hpbQ ((lam, C.1), C.2.size))
      (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) dQ))
  have hwA_le : A.width cls.length q ≤ M := by
    have h1 := hpbA (cls.length, q)
    simp only [length_encPair, encUnary_apply, List.length_replicate] at h1
    exact le_trans (le_trans h1
      (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) dA))) (le_max_right _ _)
  have hqM : q ≤ M := le_trans (O.outWidth_le lam C.1 C.2.size) hw_le
  have h0wM : 0 + w ≤ M := by simpa using hw_le
  dsimp only [prog]
  rw [ProbOracleComp.runWith_bind, ← productDevice_zero (off := 0) h0wM,
    runWith_shiftProgram_product (off := 0) h0wM, PMF.map_bind, PMF.bind_map,
    QuantumEncObf.obfEval_eq, PMF.bind_map]
  congr 1; funext p
  dsimp only [Function.comp_apply]
  rw [runWith_resetRange_suffix_bind hqM,
    traceSuffix_productDevice_zero (O.outWidth_le lam C.1 C.2.size) hw_le p.2]
  exact runWith_shiftProgram_zero_quantumInput A cls hqM hwA_le _

/-! ### Hybrid-Slot `ℓ`-Copy Distributions -/

/-- Hybrid distribution of `ℓ` classical obfuscations: slots `< cut` are independent draws of
`O.obfEval lam C₀`, and slots `≥ cut` are independent draws of `O.obfEval lam C₁`. -/
@[expose] noncomputable def ClassicalEncObf.hybridTuple {X Y : Mode} (O : ClassicalEncObf X Y)
    (lam : ℕ) (C₀ C₁ : BoolCircuit) (ℓ cut : ℕ) : PMF (Fin ℓ → List Bool) :=
  PMF.piFin (fun j : Fin ℓ => if j.val < cut then O.obfEval lam C₀ else O.obfEval lam C₁)

/-- Hybrid distribution of `ℓ` quantum obfuscations (`C₀` and `C₁` of equal input length and size):
slots `< cut` are independent draws of `O.obfEval lam C₀`, and slots `≥ cut` are independent draws
of `O.obfEval lam C₁` (cast to `C₀`'s width). -/
@[expose] noncomputable def QuantumEncObf.hybridTuple (O : QuantumEncObf)
    (lam : ℕ) {n : ℕ} (C₀ C₁ : Circuit Boolean.signature n 1) (hsz : C₀.size = C₁.size)
    (ℓ cut : ℕ) : PMF (Fin ℓ → QuantumState (O.outWidth lam n C₀.size)) :=
  PMF.piFin (fun j : Fin ℓ =>
    if j.val < cut then O.obfEval lam ⟨n, C₀⟩
    else (O.obfEval lam ⟨n, C₁⟩).map (QuantumState.cast (by rw [hsz])))

/-- Product-distribution formula for `ClassicalEncObf.hybridTuple`. -/
theorem ClassicalEncObf.hybridTuple_eq_piFin {X Y : Mode} (O : ClassicalEncObf X Y)
    (lam : ℕ) (C₀ C₁ : BoolCircuit) (ℓ cut : ℕ) :
    O.hybridTuple lam C₀ C₁ ℓ cut =
      PMF.piFin (fun j : Fin ℓ =>
        if j.val < cut then O.obfEval lam C₀ else O.obfEval lam C₁) := rfl

/-- Product-distribution formula for `QuantumEncObf.hybridTuple`. -/
theorem QuantumEncObf.hybridTuple_eq_piFin (O : QuantumEncObf)
    (lam : ℕ) {n : ℕ} (C₀ C₁ : Circuit Boolean.signature n 1) (hsz : C₀.size = C₁.size)
    (ℓ cut : ℕ) :
    O.hybridTuple lam C₀ C₁ hsz ℓ cut =
      PMF.piFin (fun j : Fin ℓ =>
        if j.val < cut then O.obfEval lam ⟨n, C₀⟩
        else (O.obfEval lam ⟨n, C₁⟩).map (QuantumState.cast (by rw [hsz]))) := rfl

/-- At `cut = 0`, `ClassicalEncObf.hybridTuple` is `PMF.iid (O.obfEval lam C₁) ℓ`. -/
theorem ClassicalEncObf.hybridTuple_zero {X Y : Mode} (O : ClassicalEncObf X Y)
    (lam : ℕ) (C₀ C₁ : BoolCircuit) (ℓ : ℕ) :
    O.hybridTuple lam C₀ C₁ ℓ 0 = PMF.iid (O.obfEval lam C₁) ℓ := by
  rw [hybridTuple, ← PMF.piFin_const]
  congr 1

/-- At `cut = ℓ`, `ClassicalEncObf.hybridTuple` is `PMF.iid (O.obfEval lam C₀) ℓ`. -/
theorem ClassicalEncObf.hybridTuple_self {X Y : Mode} (O : ClassicalEncObf X Y)
    (lam : ℕ) (C₀ C₁ : BoolCircuit) (ℓ : ℕ) :
    O.hybridTuple lam C₀ C₁ ℓ ℓ = PMF.iid (O.obfEval lam C₀) ℓ := by
  rw [hybridTuple, ← PMF.piFin_const]
  congr 1; funext j; simp [j.isLt]

/-- At `cut = 0`, `QuantumEncObf.hybridTuple` is `PMF.iid (O.obfEval lam C₁) ℓ`
(cast along `hsz`). -/
theorem QuantumEncObf.hybridTuple_zero (O : QuantumEncObf) (lam : ℕ) {n : ℕ}
    (C₀ C₁ : Circuit Boolean.signature n 1) (hsz : C₀.size = C₁.size) (ℓ : ℕ) :
    O.hybridTuple lam C₀ C₁ hsz ℓ 0 =
      PMF.iid ((O.obfEval lam ⟨n, C₁⟩).map (QuantumState.cast (by rw [hsz]))) ℓ := by
  rw [hybridTuple, ← PMF.piFin_const]
  congr 1

/-- At `cut = ℓ`, `QuantumEncObf.hybridTuple` is `PMF.iid (O.obfEval lam C₀) ℓ`. -/
theorem QuantumEncObf.hybridTuple_self (O : QuantumEncObf) (lam : ℕ) {n : ℕ}
    (C₀ C₁ : Circuit Boolean.signature n 1) (hsz : C₀.size = C₁.size) (ℓ : ℕ) :
    O.hybridTuple lam C₀ C₁ hsz ℓ ℓ = PMF.iid (O.obfEval lam ⟨n, C₀⟩) ℓ := by
  rw [hybridTuple, ← PMF.piFin_const]
  congr 1; funext j; simp [j.isLt]

/-- Replacing coordinate `idx` of a product `PMF.piFin` by an independent draw from `μ` yields
`PMF.piFin (Function.update F idx μ)`. -/
theorem pmf_pi_update_bind {α : Type*} {k : ℕ} (F : Fin k → PMF α) (idx : Fin k) (μ : PMF α) :
    (μ.bind fun a => (PMF.piFin F).map fun f => Function.update f idx a) =
      PMF.piFin (Function.update F idx μ) := by
  classical
  ext g
  rw [PMF.bind_apply, PMF.piFin_apply]
  simp_rw [PMF.map_apply, PMF.piFin_apply]
  have hterm (a : α) :
      (∑' f : Fin k → α, if g = Function.update f idx a then ∏ i : Fin k, F i (f i) else 0) =
      if g idx = a then ∏ i ∈ Finset.univ.erase idx, F i (g i) else 0 := by
    by_cases hga : g idx = a
    · rw [ite_eq_left hga]
      have hsum :
          (∑' f : Fin k → α, if g = Function.update f idx a then ∏ i : Fin k, F i (f i) else 0) =
          ∑' b : α, (∏ i : Fin k, F i (Function.update g idx b i)) := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun b => Function.update g idx b.1)
          (fun b₁ b₂ h => Subtype.ext (by
            have := congrFun h idx; simpa using this))
          ?_ (fun b => ?_)
        · rintro f hf
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hf
          obtain ⟨hfg, hne⟩ := hf
          refine ⟨⟨f idx, ?_⟩, ?_⟩
          · simp only [Function.mem_support, ne_eq]
            have hfeq : Function.update g idx (f idx) = f := by
              funext i
              by_cases hi : i = idx
              · subst hi; simp
              · rw [Function.update_of_ne hi, hfg, Function.update_of_ne hi]
            rwa [hfeq]
          · funext i
            dsimp only
            by_cases hi : i = idx
            · subst hi; simp
            · rw [Function.update_of_ne hi, hfg, Function.update_of_ne hi]
        · have hupd : Function.update (Function.update g idx b.1) idx a = g := by
            funext i
            by_cases hi : i = idx
            · subst hi; simp [hga]
            · simp [Function.update_of_ne hi]
          rw [hupd, ite_eq_left rfl]
      rw [hsum]
      have hfactor (b : α) :
          (∏ i : Fin k, F i (Function.update g idx b i)) =
            F idx b * ∏ i ∈ Finset.univ.erase idx, F i (g i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      simp_rw [hfactor, ENNReal.tsum_mul_right, (F idx).tsum_coe, one_mul]
    · rw [ite_eq_right hga, tsum_eq_zero_iff]
      intro f
      rw [ite_eq_right]
      intro hfg
      apply hga
      have := congrFun hfg idx
      simpa using this
  simp_rw [hterm]
  rw [tsum_eq_single (g idx) (fun a ha => by rw [ite_eq_right (Ne.symm ha), mul_zero]),
    ite_eq_left rfl, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx),
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

end Papers.arxiv_2506_19542
