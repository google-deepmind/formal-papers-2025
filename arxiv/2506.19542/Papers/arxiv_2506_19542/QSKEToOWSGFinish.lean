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

public import Papers.arxiv_2506_19542.QSKEToOWSGBundle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind

/-!
# IND-CPA Finish Stage for `QSKE → MixedOWSG`

This module constructs the `QuantumInputQPT` finish-stage algorithm rearranging `k` quantum
ciphertexts `ct_0 ⊗ … ⊗ ct_{k-1}` into `tensorTuple copies`, running the OWSG adversary `A`,
swapping `ct*` into a disjoint register, and verifying `S.dec(unframe k', ct*) = m*`
(`TQC:MorYam24`, `cor:QQQ_OWSG_EFI`).

## Main results

* `Papers.arxiv_2506_19542.exists_qskeOWSGFinishQPT`: constructs the `QuantumInputQPT` finish
  stage for the `QSKE → MixedOWSG` reduction.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-- Helper for `exists_qskeOWSGFinishQPT`: swapping `ctStar` from `[k * q_ct, q_fin)` into
`[q_fin + wA, q_fin + wA + q_ct)` leaves the `wA`-qubit state `p2` on `[q_fin, q_fin + wA)` and
places `ctStar.toDevice` on `[q_fin + wA, q_fin + wA + wD)`. -/
private theorem qskeOWSG_finish_swap_eq {k q_ct q_fin wA wD M : ℕ}
    (hq_fin : q_fin = k * q_ct + q_ct) (hq_wD : q_ct ≤ wD)
    (hA_fit : q_fin + wA ≤ M) (hrest_fit : k * q_ct + q_ct ≤ M - wA)
    (hdec_fit : (q_fin + wA) + wD ≤ M) (hrem_A : q_fin + wA ≤ M - wD)
    (hsw1 : k * q_ct + q_ct ≤ M) (hsw2 : (q_fin + wA) + q_ct ≤ M)
    (hdisj : k * q_ct + q_ct ≤ q_fin + wA ∨ (q_fin + wA) + q_ct ≤ k * q_ct)
    (p2 : DeviceState wA Unit Unit) (ctStar : QuantumState q_ct) :
    let ρ_star : QuantumState (M - wA) := embedBlockState hrest_fit ctStar
    let ρ_A : QuantumState (M - wD) :=
      deviceToQuantumState (productDevice (off := q_fin) hrem_A p2
        (QuantumState.zero (M - wD - wA)))
    permDevice (blockSwapEquiv (k * q_ct) (q_fin + wA) q_ct hsw1 hsw2 hdisj)
      (productDevice (off := q_fin) hA_fit p2 ρ_star) =
    productDevice (off := q_fin + wA) hdec_fit (ctStar.toDevice hq_wD) ρ_A := by
  intro ρ_star ρ_A
  apply DeviceState.ext
  · ext u v
    rw [permDevice_density, productDevice_density, productDevice_density,
      embedBlockState_density, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, deviceToQuantumState_density, productDevice_density,
      Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.zero_density, QuantumState.zero_density,
      pureState_apply, pureState_apply]
    simp_rw [ket_apply]
    let sw := blockSwapEquiv (m := M) (k * q_ct) (q_fin + wA) q_ct hsw1 hsw2 hdisj
    have hA_arg (x : Fin M → Bool) :
        (splitBlock hA_fit (x ∘ sw)).1 =
          (splitBlock hrem_A (splitBlock hdec_fit x).2).1 := by
      funext i
      simp only [splitBlock_apply, Function.comp_apply, sw, blockSwapEquiv_apply,
        show ¬ (k * q_ct ≤ q_fin + i.val ∧ q_fin + i.val < k * q_ct + q_ct) by omega,
        show ¬ (q_fin + wA ≤ q_fin + i.val ∧ q_fin + i.val < q_fin + wA + q_ct) by
          have := i.isLt; omega,
        show q_fin + i.val < q_fin + wA by have := i.isLt; omega,
        ↓reduceDIte, ↓reduceIte]
    have hct_arg (x : Fin M → Bool) :
        (splitBlock hrest_fit (splitBlock hA_fit (x ∘ sw)).2).1 =
          (QuantumState.splitPrefix hq_wD (splitBlock hdec_fit x).1).1 := by
      funext i
      simp only [splitBlock_apply, QuantumState.splitPrefix_apply,
        Function.comp_apply,
        sw, blockSwapEquiv_apply,
        show k * q_ct + i.val < q_fin by have := i.isLt; omega,
        show k * q_ct ≤ k * q_ct + i.val ∧ k * q_ct + i.val < k * q_ct + q_ct by
          have := i.isLt; omega,
        and_self, ↓reduceIte, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp; omega))
    have hz_iff (x : Fin M → Bool) :
        (splitBlock hrest_fit (splitBlock hA_fit (x ∘ sw)).2).2 = (fun _ => false) ↔
        ((QuantumState.splitPrefix hq_wD (splitBlock hdec_fit x).1).2 = (fun _ => false) ∧
         (splitBlock hrem_A (splitBlock hdec_fit x).2).2 = (fun _ => false)) := by
      have hchar1 :
          (splitBlock hrest_fit (splitBlock hA_fit (x ∘ sw)).2).2 = (fun _ => false) ↔
          (∀ a : Fin M, (a.val < q_fin → x a = false) ∧
            (q_fin + wA + q_ct ≤ a.val → x a = false)) := by
        constructor
        · intro hz a
          constructor
          · intro ha
            by_cases ha1 : a.val < k * q_ct
            · have := congrFun hz ⟨a.val, by omega⟩
              simp only [splitBlock_apply, Function.comp_apply, sw,
                blockSwapEquiv_apply, ha1, ha,
                show ¬ (k * q_ct ≤ a.val ∧ a.val < k * q_ct + q_ct) by omega,
                show ¬ (q_fin + wA ≤ a.val ∧ a.val < q_fin + wA + q_ct) by omega,
                ↓reduceIte, ↓reduceDIte] at this
              exact this
            · have hidx : a.val - k * q_ct + (q_fin - q_ct) < M - wA - q_ct := by omega
              have := congrFun hz ⟨a.val - k * q_ct + (q_fin - q_ct), hidx⟩
              have hn1 : ¬ (a.val - k * q_ct + (q_fin - q_ct) < k * q_ct) := by omega
              have hn2 : ¬ (a.val - k * q_ct + (q_fin - q_ct) + q_ct < q_fin) := by omega
              have hb1 : ¬ (k * q_ct ≤ a.val - k * q_ct + (q_fin - q_ct) + q_ct + wA ∧
                  a.val - k * q_ct + (q_fin - q_ct) + q_ct + wA < k * q_ct + q_ct) := by omega
              have hb2 : q_fin + wA ≤ a.val - k * q_ct + (q_fin - q_ct) + q_ct + wA ∧
                  a.val - k * q_ct + (q_fin - q_ct) + q_ct + wA < q_fin + wA + q_ct := by omega
              simp only [splitBlock_apply, Function.comp_apply, sw,
                blockSwapEquiv_apply, hn1, hn2, hb1, hb2, ↓reduceIte, ↓reduceDIte] at this
              convert this using 2; exact Fin.ext (by dsimp; omega)
          · intro ha
            have := congrFun hz ⟨a.val - wA - q_ct, by omega⟩
            have hn1 : ¬ (a.val - wA - q_ct < k * q_ct) := by omega
            have hn2 : ¬ (a.val - wA - q_ct + q_ct < q_fin) := by omega
            simp only [splitBlock_apply, Function.comp_apply, sw,
              blockSwapEquiv_apply, hn1, hn2,
              show ¬ (k * q_ct ≤ a.val - wA - q_ct + q_ct + wA ∧
                a.val - wA - q_ct + q_ct + wA < k * q_ct + q_ct) by omega,
              show ¬ (q_fin + wA ≤ a.val - wA - q_ct + q_ct + wA ∧
                a.val - wA - q_ct + q_ct + wA < q_fin + wA + q_ct) by omega,
              ↓reduceIte, ↓reduceDIte] at this
            convert this using 2; exact Fin.ext (by dsimp; omega)
        · intro hx
          funext j
          simp only [splitBlock_apply, Function.comp_apply, sw,
            blockSwapEquiv_apply]
          by_cases hj : j.val < k * q_ct
          · simp only [hj, show j.val < q_fin by omega,
              show ¬ (k * q_ct ≤ j.val ∧ j.val < k * q_ct + q_ct) by omega,
              show ¬ (q_fin + wA ≤ j.val ∧ j.val < q_fin + wA + q_ct) by omega,
              ↓reduceIte, ↓reduceDIte]
            exact (hx ⟨j.val, by omega⟩).1 (show j.val < q_fin by omega)
          · simp only [hj, show ¬ (j.val + q_ct < q_fin) by omega, ↓reduceIte]
            by_cases hj2 : j.val + q_ct + wA < q_fin + wA + q_ct
            · have hn1 : ¬ (k * q_ct ≤ j.val + q_ct + wA ∧
                  j.val + q_ct + wA < k * q_ct + q_ct) := by omega
              have hb2 : q_fin + wA ≤ j.val + q_ct + wA ∧
                  j.val + q_ct + wA < q_fin + wA + q_ct := by omega
              simp only [hn1, hb2, ↓reduceDIte]
              exact (hx _).1 (by dsimp; omega)
            · simp only [show ¬ (k * q_ct ≤ j.val + q_ct + wA ∧
                  j.val + q_ct + wA < k * q_ct + q_ct) by omega,
                show ¬ (q_fin + wA ≤ j.val + q_ct + wA ∧
                  j.val + q_ct + wA < q_fin + wA + q_ct) by omega, ↓reduceDIte]
              exact (hx ⟨j.val + q_ct + wA, by omega⟩).2
                (show q_fin + wA + q_ct ≤ j.val + q_ct + wA by omega)
      have hchar2 :
          ((QuantumState.splitPrefix hq_wD (splitBlock hdec_fit x).1).2 = (fun _ => false) ∧
           (splitBlock hrem_A (splitBlock hdec_fit x).2).2 = (fun _ => false)) ↔
          (∀ a : Fin M, (a.val < q_fin → x a = false) ∧
            (q_fin + wA + q_ct ≤ a.val → x a = false)) := by
        constructor
        · rintro ⟨h1, h2⟩ a
          constructor
          · intro ha
            have := congrFun h2 ⟨a.val, by omega⟩
            simp only [splitBlock_apply, ha,
              show a.val < q_fin + wA by omega, ↓reduceIte] at this
            exact this
          · intro ha
            by_cases haD : a.val < q_fin + wA + wD
            · have := congrFun h1 ⟨a.val - (q_fin + wA + q_ct), by omega⟩
              simp only [QuantumState.splitPrefix_apply, splitBlock_apply] at this
              convert this using 2; exact Fin.ext (by dsimp; omega)
            · have := congrFun h2 ⟨a.val - wD - wA, by omega⟩
              simp only [splitBlock_apply,
                show ¬ (a.val - wD - wA < q_fin) by omega,
                show ¬ (a.val - wD - wA + wA < q_fin + wA) by omega, ↓reduceIte] at this
              convert this using 2; exact Fin.ext (by dsimp; omega)
        · intro hx
          refine ⟨funext fun j => ?_, funext fun j => ?_⟩
          · simp only [QuantumState.splitPrefix_apply, splitBlock_apply]
            exact (hx _).2 (by dsimp; omega)
          · simp only [splitBlock_apply]
            by_cases hj : j.val < q_fin
            · simp only [hj, show j.val < q_fin + wA by omega, ↓reduceIte]
              exact (hx _).1 hj
            · simp only [hj, show ¬ (j.val + wA < q_fin + wA) by omega, ↓reduceIte]
              exact (hx _).2 (by dsimp; omega)
      exact hchar1.trans hchar2.symm
    rw [hA_arg u.1, hA_arg v.1, hct_arg u.1, hct_arg v.1]
    by_cases hu : (splitBlock hrest_fit (splitBlock hA_fit (u.1 ∘ sw)).2).2 = fun _ => false
    · have hu' := (hz_iff u.1).mp hu
      by_cases hv : (splitBlock hrest_fit (splitBlock hA_fit (v.1 ∘ sw)).2).2 = fun _ => false
      · have hv' := (hz_iff v.1).mp hv
        rw [ite_eq_left hu, ite_eq_left hv, ite_eq_left hu'.1, ite_eq_left hu'.2,
          ite_eq_left hv'.1, ite_eq_left hv'.2, star_one]
        ring
      · have hv' := mt (hz_iff v.1).mpr hv
        by_cases h1 : (QuantumState.splitPrefix hq_wD (splitBlock hdec_fit v.1).1).2 =
            fun _ => false
        · have h2 : (splitBlock hrem_A (splitBlock hdec_fit v.1).2).2 ≠ fun _ => false :=
            fun hb => hv' ⟨h1, hb⟩
          rw [ite_eq_right hv, ite_eq_right h2, star_zero]; ring
        · rw [ite_eq_right hv, ite_eq_right h1, star_zero]; ring
    · have hu' := mt (hz_iff u.1).mpr hu
      by_cases h1 : (QuantumState.splitPrefix hq_wD (splitBlock hdec_fit u.1).1).2 =
          fun _ => false
      · have h2 : (splitBlock hrem_A (splitBlock hdec_fit u.1).2).2 ≠ fun _ => false :=
          fun hb => hu' ⟨h1, hb⟩
        rw [ite_eq_right hu, ite_eq_right h2]; ring
      · rw [ite_eq_right hu, ite_eq_right h1]; ring
  · rfl

private theorem mul_add_lt_mul' {a b c d : ℕ} (ha : a < b) (hc : c < d) : a * d + c < b * d := by
  calc a * d + c < a * d + d := Nat.add_lt_add_left hc _
    _ = (a + 1) * d := by ring
    _ ≤ b * d := Nat.mul_le_mul_right d ha

/-- Helper: equate the rearranged device state `s_k` with the product device holding
`tensorTuple copies` at `[q_fin, q_fin + wA)` and `embedBlockState ctStar` on the complement. -/
private theorem qskeOWSG_finish_sk_eq {k q_ct Q0 S0 wA M : ℕ}
    (hq_le_Q0 : q_ct ≤ Q0) (hwA_in : k * (Q0 + S0) ≤ wA)
    (hA_fit : (k * q_ct + q_ct) + wA ≤ M) (hrest_fit : k * q_ct + q_ct ≤ M - wA)
    (cts : Fin k → QuantumState q_ct) (ctStar : QuantumState q_ct)
    (sufs : Fin k → List Bool) (hsufs : ∀ i : Fin k, (sufs i).length = S0)
    (s_k : DeviceState M Unit Unit)
    (hdens_k : ∀ p q : (Fin M → Bool) × Unit,
      s_k.density p q =
        (∏ i : Fin k, (cts i).density
          (fun j : Fin q_ct =>
            p.1 ⟨(if i.val < k then (k * q_ct + q_ct) + i.val * (Q0 + S0) else i.val * q_ct) +
              j.val, by
                split_ifs
                · have := mul_add_lt_mul' i.isLt (by omega : j.val < Q0 + S0); omega
                · have := mul_add_lt_mul' i.isLt j.isLt; omega⟩)
          (fun j : Fin q_ct =>
            q.1 ⟨(if i.val < k then (k * q_ct + q_ct) + i.val * (Q0 + S0) else i.val * q_ct) +
              j.val, by
                split_ifs
                · have := mul_add_lt_mul' i.isLt (by omega : j.val < Q0 + S0); omega
                · have := mul_add_lt_mul' i.isLt j.isLt; omega⟩)) *
        ctStar.density
          (fun j : Fin q_ct => p.1 ⟨k * q_ct + j.val, by have := j.isLt; omega⟩)
          (fun j : Fin q_ct => q.1 ⟨k * q_ct + j.val, by have := j.isLt; omega⟩) *
        ((if (∀ a : Fin M,
            (a.val < k * q_ct → p.1 a = false) ∧
            (∀ i : Fin k, i.val < k →
              ((k * q_ct + q_ct) + i.val * (Q0 + S0) + q_ct ≤ a.val →
                a.val < (k * q_ct + q_ct) + i.val * (Q0 + S0) + Q0 → p.1 a = false) ∧
              (∀ (_h1 : (k * q_ct + q_ct) + i.val * (Q0 + S0) + Q0 ≤ a.val)
                (_h2 : a.val < (k * q_ct + q_ct) + (i.val + 1) * (Q0 + S0)),
                p.1 a = (sufs i)[a.val - ((k * q_ct + q_ct) + i.val * (Q0 + S0) + Q0)]'(by
                  rw [hsufs]; have : (i.val + 1) * (Q0 + S0) = i.val * (Q0 + S0) + (Q0 + S0) := by
                    ring
                  omega))) ∧
            ((k * q_ct + q_ct) + k * (Q0 + S0) ≤ a.val → p.1 a = false))
          then (1 : ℂ) else 0) *
         star (if (∀ a : Fin M,
            (a.val < k * q_ct → q.1 a = false) ∧
            (∀ i : Fin k, i.val < k →
              ((k * q_ct + q_ct) + i.val * (Q0 + S0) + q_ct ≤ a.val →
                a.val < (k * q_ct + q_ct) + i.val * (Q0 + S0) + Q0 → q.1 a = false) ∧
              (∀ (_h1 : (k * q_ct + q_ct) + i.val * (Q0 + S0) + Q0 ≤ a.val)
                (_h2 : a.val < (k * q_ct + q_ct) + (i.val + 1) * (Q0 + S0)),
                q.1 a = (sufs i)[a.val - ((k * q_ct + q_ct) + i.val * (Q0 + S0) + Q0)]'(by
                  rw [hsufs]; have : (i.val + 1) * (Q0 + S0) = i.val * (Q0 + S0) + (Q0 + S0) := by
                    ring
                  omega))) ∧
            ((k * q_ct + q_ct) + k * (Q0 + S0) ≤ a.val → q.1 a = false))
          then (1 : ℂ) else 0))) :
    let outW0 := Q0 + S0
    let q_fin := k * q_ct + q_ct
    let copies : Fin k → QuantumState outW0 := fun i =>
      ((cts i).embedPrefix hq_le_Q0).tensor ((QuantumState.ofBits (sufs i)).cast (hsufs i))
    s_k = productDevice (off := q_fin) hA_fit
      ((QuantumState.tensorTuple copies).toDevice hwA_in) (embedBlockState hrest_fit ctStar) := by
  classical
  dsimp only
  set outW0 := Q0 + S0
  set q_fin := k * q_ct + q_ct
  let copies : Fin k → QuantumState outW0 := fun i =>
    ((cts i).embedPrefix hq_le_Q0).tensor ((QuantumState.ofBits (sufs i)).cast (hsufs i))
  have hmul_lt {a b c d : ℕ} (ha : a < b) (hc : c < d) : a * d + c < b * d :=
    mul_add_lt_mul' ha hc
  have h_star_ite (A : Prop) [Decidable A] :
      star (if A then (1 : ℂ) else 0) = if A then (1 : ℂ) else 0 := by
    by_cases hA : A <;> simp [hA]
  have h_mul_ite (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (h : A ∧ B ↔ C) :
      (if A then (1 : ℂ) else 0) * (if B then (1 : ℂ) else 0) = if C then (1 : ℂ) else 0 := by
    by_cases hA : A <;> by_cases hB : B
    · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left (h.mp ⟨hA, hB⟩), mul_one]
    · rw [ite_eq_right hB, ite_eq_right (fun hc => hB (h.mpr hc).2), mul_zero]
    · rw [ite_eq_right hA, ite_eq_right (fun hc => hA (h.mpr hc).1), zero_mul]
    · rw [ite_eq_right hA, ite_eq_right (fun hc => hA (h.mpr hc).1), zero_mul]
  let segPred (u : Fin M → Bool) (i : Fin k) : Prop :=
    ∀ a : Fin M,
      (q_fin + i.val * outW0 + q_ct ≤ a.val → a.val < q_fin + i.val * outW0 + Q0 → u a = false) ∧
      (∀ (_h1 : q_fin + i.val * outW0 + Q0 ≤ a.val)
        (_h2 : a.val < q_fin + (i.val + 1) * outW0),
        u a = (sufs i)[a.val - (q_fin + i.val * outW0 + Q0)]'(by
          rw [hsufs]; have : (i.val + 1) * outW0 = i.val * outW0 + outW0 := by ring
          omega))
  apply DeviceState.ext
  · ext p q
    rw [hdens_k, productDevice_density, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensorTuple_density,
      embedBlockState_density, QuantumState.zero_density, pureState_apply]
    simp_rw [ket_apply, h_star_ite]
    have hcopies_term (i : Fin k) :
        (copies i).density
          (fun j : Fin outW0 =>
            (QuantumState.splitPrefix hwA_in (splitBlock hA_fit p.1).1).1
              ⟨i.val * outW0 + j.val, hmul_lt i.isLt j.isLt⟩)
          (fun j : Fin outW0 =>
            (QuantumState.splitPrefix hwA_in (splitBlock hA_fit q.1).1).1
              ⟨i.val * outW0 + j.val, hmul_lt i.isLt j.isLt⟩) =
        (cts i).density
          (fun j : Fin q_ct => p.1 ⟨q_fin + i.val * outW0 + j.val, by
            have := hmul_lt i.isLt (by omega : j.val < outW0); omega⟩)
          (fun j : Fin q_ct => q.1 ⟨q_fin + i.val * outW0 + j.val, by
            have := hmul_lt i.isLt (by omega : j.val < outW0); omega⟩) *
        ((if segPred p.1 i then (1 : ℂ) else 0) * (if segPred q.1 i then (1 : ℂ) else 0)) := by
      dsimp only [copies]
      rw [QuantumState.tensor_density, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply, QuantumState.embedPrefix_density,
        Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, QuantumState.cast_density, QuantumState.ofBits_density,
        QuantumState.zero_density, pureState_apply, pureState_apply]
      simp_rw [ket_apply, h_star_ite]
      have harg_ct (u : Fin M → Bool) :
          (QuantumState.splitPrefix hq_le_Q0
            (QuantumState.splitAdd Q0 S0
              (fun j : Fin outW0 =>
                (QuantumState.splitPrefix hwA_in (splitBlock hA_fit u).1).1
                  ⟨i.val * outW0 + j.val, hmul_lt i.isLt j.isLt⟩)).1).1 =
          fun j : Fin q_ct => u ⟨q_fin + i.val * outW0 + j.val, by
            have := hmul_lt i.isLt (by omega : j.val < outW0); omega⟩ := by
        funext j
        simp only [QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply, splitBlock_apply]
        exact congrArg u (Fin.ext (by dsimp; omega))
      have harg_cond (u : Fin M → Bool) :
          ((QuantumState.splitPrefix hq_le_Q0
              (QuantumState.splitAdd Q0 S0
                (fun j : Fin outW0 =>
                  (QuantumState.splitPrefix hwA_in (splitBlock hA_fit u).1).1
                    ⟨i.val * outW0 + j.val, hmul_lt i.isLt j.isLt⟩)).1).2 =
              (fun _ => false) ∧
           (QuantumState.splitAdd Q0 S0
              (fun j : Fin outW0 =>
                (QuantumState.splitPrefix hwA_in (splitBlock hA_fit u).1).1
                  ⟨i.val * outW0 + j.val, hmul_lt i.isLt j.isLt⟩)).2 ∘
                Fin.cast (hsufs i) =
              fun j : Fin (sufs i).length => (sufs i)[j]) ↔
          segPred u i := by
        constructor
        · rintro ⟨hpad, hs⟩ a
          constructor
          · intro h1 h2
            have := congrFun hpad ⟨a.val - (q_fin + i.val * outW0 + q_ct), by omega⟩
            simp only [QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply,
              splitBlock_apply] at this
            convert this using 2; exact Fin.ext (by dsimp; omega)
          · intro h1 h2
            have hi_eq : (i.val + 1) * outW0 = i.val * outW0 + outW0 := by ring
            have := congrFun hs ⟨a.val - (q_fin + i.val * outW0 + Q0), by rw [hsufs]; omega⟩
            simp only [Function.comp_apply, QuantumState.splitPrefix_apply,
              QuantumState.splitAdd_apply,
              splitBlock_apply] at this
            convert this using 2; exact Fin.ext (by dsimp; omega)
        · intro ha
          refine ⟨funext fun j => ?_, funext fun j => ?_⟩
          · simp only [QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply,
            splitBlock_apply]
            have hj := j.isLt
            have hlt := hmul_lt i.isLt (by omega : q_ct + j.val < outW0)
            exact (ha ⟨q_fin + (i.val * outW0 + (q_ct + j.val)), by omega⟩).1
              (by dsimp; omega) (by dsimp; omega)
          · simp only [Function.comp_apply, QuantumState.splitPrefix_apply,
            QuantumState.splitAdd_apply,
              splitBlock_apply]
            have hj : j.val < S0 := by simpa [hsufs i] using j.isLt
            have hi_eq : (i.val + 1) * outW0 = i.val * outW0 + outW0 := by ring
            have hlt := hmul_lt i.isLt (by omega : Q0 + j.val < outW0)
            have h := (ha ⟨q_fin + (i.val * outW0 + (Q0 + j.val)), by omega⟩).2
              (by dsimp; omega) (by dsimp; omega)
            have hget : (sufs i)[(q_fin + (i.val * outW0 + (Q0 + j.val))) -
                (q_fin + i.val * outW0 + Q0)]'(by have := hsufs i; omega) = (sufs i)[j] := by
              congr 1; omega
            exact h.trans hget
      rw [harg_ct p.1, harg_ct q.1]
      rw [show ∀ a b c d e : ℂ, a * (b * c) * (d * e) = a * ((b * d) * (c * e)) by intros; ring]
      rw [h_mul_ite _ _ (segPred p.1 i) (harg_cond p.1),
        h_mul_ite _ _ (segPred q.1 i) (harg_cond q.1)]
    have hprod_copies :
        (∏ i : Fin k, (copies i).density
          (fun j : Fin outW0 =>
            (QuantumState.splitPrefix hwA_in (splitBlock hA_fit p.1).1).1
              ⟨i.val * outW0 + j.val, hmul_lt i.isLt j.isLt⟩)
          (fun j : Fin outW0 =>
            (QuantumState.splitPrefix hwA_in (splitBlock hA_fit q.1).1).1
              ⟨i.val * outW0 + j.val, hmul_lt i.isLt j.isLt⟩)) =
        (∏ i : Fin k, (cts i).density
          (fun j : Fin q_ct => p.1 ⟨q_fin + i.val * outW0 + j.val, by
            have := hmul_lt i.isLt (by omega : j.val < outW0); omega⟩)
          (fun j : Fin q_ct => q.1 ⟨q_fin + i.val * outW0 + j.val, by
            have := hmul_lt i.isLt (by omega : j.val < outW0); omega⟩)) *
        ((∏ i : Fin k, if segPred p.1 i then (1 : ℂ) else 0) *
         (∏ i : Fin k, if segPred q.1 i then (1 : ℂ) else 0)) := by
      rw [Finset.prod_congr rfl fun i _ => hcopies_term i, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib]
    rw [hprod_copies]
    have hct_star_arg (u : Fin M → Bool) :
        (splitBlock hrest_fit (splitBlock hA_fit u).2).1 =
          fun j : Fin q_ct => u ⟨k * q_ct + j.val, by have := j.isLt; omega⟩ := by
      funext j
      simp only [splitBlock_apply,
        show k * q_ct + j.val < q_fin by have := j.isLt; dsimp [q_fin]; omega, ↓reduceIte]
    have hzero_rest (u : Fin M → Bool) :
        ((QuantumState.splitPrefix hwA_in (splitBlock hA_fit u).1).2 = (fun _ => false) ∧
         (splitBlock hrest_fit (splitBlock hA_fit u).2).2 = (fun _ => false)) ↔
        (∀ a : Fin M, (a.val < k * q_ct → u a = false) ∧
          (q_fin + k * outW0 ≤ a.val → u a = false)) := by
      constructor
      · rintro ⟨h1, h2⟩ a
        constructor
        · intro ha
          have := congrFun h2 ⟨a.val, by omega⟩
          simp only [splitBlock_apply, ha,
            show a.val < q_fin by dsimp [q_fin]; omega, ↓reduceIte] at this
          exact this
        · intro ha
          by_cases haA : a.val < q_fin + wA
          · have := congrFun h1 ⟨a.val - (q_fin + k * outW0), by omega⟩
            simp only [QuantumState.splitPrefix_apply, splitBlock_apply] at this
            convert this using 2; exact Fin.ext (by dsimp; omega)
          · have := congrFun h2 ⟨a.val - wA - q_ct, by dsimp [q_fin] at *; omega⟩
            have hnot1 : ¬ (a.val - wA - q_ct < k * q_ct) := by dsimp [q_fin] at *; omega
            have hnot2 : ¬ (a.val - wA - q_ct + q_ct < q_fin) := by dsimp [q_fin] at *; omega
            simp only [splitBlock_apply, hnot1, hnot2, ↓reduceIte] at this
            convert this using 2; exact Fin.ext (by dsimp; omega)
      · intro hu
        refine ⟨funext fun j => ?_, funext fun j => ?_⟩
        · simp only [QuantumState.splitPrefix_apply, splitBlock_apply]
          exact (hu _).2 (by dsimp; omega)
        · simp only [splitBlock_apply]
          by_cases hj : j.val < k * q_ct
          · simp only [hj, show j.val < q_fin by dsimp [q_fin]; omega, ↓reduceIte]
            exact (hu _).1 hj
          · have hnot : ¬ (j.val + q_ct < q_fin) := by dsimp [q_fin]; omega
            simp only [hj, hnot, ↓reduceIte]
            exact (hu _).2 (by dsimp [q_fin] at *; omega)
    have hprod_ite (P : Fin k → Prop) [DecidablePred P] :
        (∏ i : Fin k, if P i then (1 : ℂ) else 0) = if ∀ i : Fin k, P i then 1 else 0 := by
      by_cases h : ∀ i, P i
      · simp [h]
      · rw [ite_eq_right h]
        push Not at h; obtain ⟨i, hi⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hct_star_arg p.1, hct_star_arg q.1, hprod_ite, hprod_ite]
    have hcomb (u : Fin M → Bool) :
        ((∀ i : Fin k, segPred u i) ∧
         (∀ a : Fin M, (a.val < k * q_ct → u a = false) ∧
           (q_fin + k * outW0 ≤ a.val → u a = false))) ↔
        (∀ a : Fin M,
          (a.val < k * q_ct → u a = false) ∧
          (∀ i : Fin k,
            (q_fin + i.val * outW0 + q_ct ≤ a.val → a.val < q_fin + i.val * outW0 + Q0 →
              u a = false) ∧
            (∀ (_h1 : q_fin + i.val * outW0 + Q0 ≤ a.val)
              (_h2 : a.val < q_fin + (i.val + 1) * outW0),
              u a = (sufs i)[a.val - (q_fin + i.val * outW0 + Q0)]'(by
                rw [hsufs]; have : (i.val + 1) * outW0 = i.val * outW0 + outW0 := by ring
                omega))) ∧
          (q_fin + k * outW0 ≤ a.val → u a = false)) := by
      constructor
      · rintro ⟨h1, h2⟩ a; exact ⟨(h2 a).1, fun i => h1 i a, (h2 a).2⟩
      · intro h; exact ⟨fun i a => (h a).2.1 i, fun a => ⟨(h a).1, (h a).2.2⟩⟩
    simp only [Fin.is_lt, true_implies, ↓reduceIte]
    rw [show ∀ a b c d e f g h : ℂ,
          (a * (b * c) * (d * e)) * (f * (g * h)) =
            (a * f) * ((b * (d * g)) * (c * (e * h))) by intros; ring]
    rw [h_mul_ite _ _ _ (hzero_rest p.1), h_mul_ite _ _ _ (hzero_rest q.1)]
    congr 1
    congr 1
    · exact (h_mul_ite _ _ _ (hcomb p.1)).symm
    · exact (h_mul_ite _ _ _ (hcomb q.1)).symm
  · rfl

/-- Finish stage `QuantumInputQPT` for the `QSKE → MixedOWSG` IND-CPA reduction: rearranges `k`
quantum ciphertexts `ct_0 ⊗ … ⊗ ct_{k-1}` into `tensorTuple copies`, runs `A`, swaps `ct*` into a
disjoint register, and runs `S.dec(unframe k', ct*)`. -/
theorem exists_qskeOWSGFinishQPT (S : QSKE) (B : QSKEOWSGBundle S) (A : QuantumInputQPT) :
    let n_in (lam : ℕ) : ℕ := 2 * lam + 1 + (2 * B.L_sk lam + 1)
    let encCh := encPair encUnary (encPair (encList encBits) (encPair encBits encUnary))
    ∃ fin : QuantumInputQPT,
      ∀ (lam k q_ct : ℕ) (msgs : Fin k → List Bool) (cts : Fin k → QuantumState q_ct)
        (mStar : List Bool) (ctStar : QuantumState q_ct)
        (hq : q_ct ≤ B.Q_cap (n_in lam)) (hms : ∀ i, (msgs i).length = lam),
        fin.evalBit (encCh (lam, (List.ofFn msgs, (mStar, k * q_ct))))
          ((QuantumState.tensorTuple cts).tensor ctStar) =
          (A.eval (encUnary lam)
            (QuantumState.tensorTuple fun i =>
              qskeStateOfCt B.Q_cap (n_in lam) (msgs i) hq
                (by rw [hms i]; dsimp [n_in]; omega) (cts i))).bind fun k' =>
            (S.dec.eval (unframe k') ctStar).map fun m' => decide (m' = mStar) := by
  intro n_in encCh
  let decCh := Decoder.unary.pair (Decoder.bits.list.pair (Decoder.bits.pair Decoder.unary))
  let Q_cap := B.Q_cap
  let P_len (n : ℕ) : ℕ := 2 * n + 1 + Q_cap n
  let S_len (n : ℕ) : ℕ := 2 * P_len n + 1
  let outW (n : ℕ) : ℕ := qskeOutW Q_cap n
  have hn_in_pt : ComputableInPolyTime n_in encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    exact (((ComputableInPolyTime.const 2).unary_mul' hn).unary_add' (.const 1)).unary_add'
      (((ComputableInPolyTime.const 2).unary_mul' B.polyTime_L_sk).unary_add' (.const 1))
  have hQ_cap_pt : ComputableInPolyTime Q_cap encUnary encUnary := B.polyTime_Q_cap
  have hP_len_pt : ComputableInPolyTime P_len encUnary encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul'
      (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 1)).unary_add' hQ_cap_pt
  have hS_len_pt : ComputableInPolyTime S_len encUnary encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' hP_len_pt).unary_add' (.const 1)
  have houtW_pt : ComputableInPolyTime outW encUnary encUnary := hQ_cap_pt.unary_add' hS_len_pt
  have hL_sk_mono := B.mono_L_sk
  have hQ_cap_mono := B.mono_Q_cap
  obtain ⟨cwd, dwd, hpbWd⟩ := exists_poly_bound S.dec.polyTime_width
  obtain ⟨cwa, dwa, hpbWa⟩ := exists_poly_bound A.polyTime_width
  obtain ⟨cla, dla, hlenA⟩ := A.exists_output_length_bound
  let W_A_max (n : ℕ) : ℕ := cwa * (2 * n + 1 + n * outW (n_in n) + 1) ^ dwa
  let L_A_max (n : ℕ) : ℕ := cla * (2 * n + 1 + n * outW (n_in n) + 1) ^ dla
  let W_dec_max (n q : ℕ) : ℕ := cwd * (2 * L_A_max n + 1 + q + 1) ^ dwd
  let W_fin (n q : ℕ) : ℕ := q + W_A_max n + W_dec_max n q
  have hW_A_max_pt : ComputableInPolyTime W_A_max encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    have harg := ((((ComputableInPolyTime.const 2).unary_mul' hn).unary_add'
      (.const 1)).unary_add' (hn.unary_mul' (houtW_pt.comp hn_in_pt))).unary_add' (.const 1)
    exact (ComputableInPolyTime.const cwa).unary_mul'
      ((ComputableInPolyTime.unary_pow dwa).comp harg)
  have hL_A_max_pt : ComputableInPolyTime L_A_max encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    have harg := ((((ComputableInPolyTime.const 2).unary_mul' hn).unary_add'
      (.const 1)).unary_add' (hn.unary_mul' (houtW_pt.comp hn_in_pt))).unary_add' (.const 1)
    exact (ComputableInPolyTime.const cla).unary_mul'
      ((ComputableInPolyTime.unary_pow dla).comp harg)
  have hW_fin_pt : ComputableInPolyTime (fun p : ℕ × ℕ => W_fin p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hn := ComputableInPolyTime.fst encUnary encUnary
    have hq := ComputableInPolyTime.snd encUnary encUnary
    have hargD := ((((ComputableInPolyTime.const 2).unary_mul' (hL_A_max_pt.comp hn)).unary_add'
      (.const 1)).unary_add' hq).unary_add' (.const 1)
    have hWd := (ComputableInPolyTime.const cwd).unary_mul'
      ((ComputableInPolyTime.unary_pow dwd).comp hargD)
    exact (hq.unary_add' (hW_A_max_pt.comp hn)).unary_add' hWd
  let finProg (p : List Bool × ℕ) : WordOracleComp DeviceOp (List Bool) :=
    let st := decCh.decode p.1
    let lam := st.1
    let msgs := st.2.1
    let mStar := st.2.2.1
    let q_pre := st.2.2.2
    let q_ct := p.2 - q_pre
    let n0 := n_in lam
    let Q0 := Q_cap n0
    let outW0 := outW n0
    let k_cnt := msgs.length
    if decide (lam ≤ p.1.length) && decide (k_cnt ≤ p.1.length) && decide (q_pre ≤ p.2) &&
        (q_pre == k_cnt * q_ct) && decide (q_ct ≤ Q0) then do
      _ ← OracleComp.iterate k_cnt
        (fun idx => do
          swapBlock (idx * q_ct) (p.2 + idx * outW0) q_ct
          let suf := BitString.padWord (P_len n0)
            (encPair encBits encUnary (msgs.getD idx [], q_ct))
          prepareBitsAt (p.2 + idx * outW0 + Q0) suf
          pure (idx + 1)) 0
      let wA := A.width lam (k_cnt * outW0)
      let k' ← shiftProgram p.2 wA (A.program (encUnary lam, k_cnt * outW0))
      let sk' := unframe k'
      if decide (sk'.length ≤ L_A_max p.1.length) then do
        swapBlock q_pre (p.2 + wA) q_ct
        let m' ← shiftProgram (p.2 + wA) (S.dec.width sk'.length q_ct) (S.dec.program (sk', q_ct))
        pure [decide (m' = mStar)]
      else pure [false]
    else pure [false]
  have hfin_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encBits
      finProg := by
    let e0 := encPair encBits encUnary
    have hx0 := ComputableInPolyTime.fst encBits encUnary
    have hq0 := ComputableInPolyTime.snd encBits encUnary
    have hst0 := decCh.computableInPolyTime.comp hx0
    have hlam0 := (ComputableInPolyTime.fst encUnary
      (encPair (encList encBits) (encPair encBits encUnary))).comp hst0
    have hrest0 := (ComputableInPolyTime.snd encUnary
      (encPair (encList encBits) (encPair encBits encUnary))).comp hst0
    have hmsgs0 := (ComputableInPolyTime.fst (encList encBits) (encPair encBits encUnary)).comp
      hrest0
    have hrest1 := (ComputableInPolyTime.snd (encList encBits) (encPair encBits encUnary)).comp
      hrest0
    have hmStar0 := (ComputableInPolyTime.fst encBits encUnary).comp hrest1
    have hqpre0 := (ComputableInPolyTime.snd encBits encUnary).comp hrest1
    have hqct0 := hq0.unary_sub' hqpre0
    have hn0 := hn_in_pt.comp hlam0
    have hQ0 := hQ_cap_pt.comp hn0
    have hP0 := hP_len_pt.comp hn0
    have houtW0 := houtW_pt.comp hn0
    have hk0 := (ComputableInPolyTime.length_list encBits).comp hmsgs0
    have hxlen0 := ComputableInPolyTime.length_bits.comp hx0
    have hguard : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          decide ((decCh.decode p.1).1 ≤ p.1.length) &&
          decide ((decCh.decode p.1).2.1.length ≤ p.1.length) &&
          decide ((decCh.decode p.1).2.2.2 ≤ p.2) &&
          ((decCh.decode p.1).2.2.2 == (decCh.decode p.1).2.1.length * (p.2 -
            (decCh.decode p.1).2.2.2)) &&
          decide (p.2 - (decCh.decode p.1).2.2.2 ≤ Q_cap (n_in (decCh.decode p.1).1)))
        e0 encBool := by
      have c1 := ComputableInPolyTime.unary_le.comp (hlam0.prod hxlen0)
      have c2 := ComputableInPolyTime.unary_le.comp (hk0.prod hxlen0)
      have c3 := ComputableInPolyTime.unary_le.comp (hqpre0.prod hq0)
      have c4 := ComputableInPolyTime.unary_beq hqpre0 (hk0.unary_mul' hqct0)
      have c5 := ComputableInPolyTime.unary_le.comp (hqct0.prod hQ0)
      have hand : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
          (encPair encBool encBool) encBool := by fun_prop
      exact hand.comp ((hand.comp ((hand.comp ((hand.comp (c1.prod c2)).prod c3)).prod c4)).prod c5)
    let eL := encPair e0 encUnary
    have hpL := ComputableInPolyTime.fst e0 encUnary
    have hidxL := ComputableInPolyTime.snd e0 encUnary
    have hswL : IsOraclePPTOn (Operation := DeviceOp) eL encUnit
        (fun r => swapBlock (r.2 * (r.1.2 - (decCh.decode r.1.1).2.2.2))
          (r.1.2 + r.2 * outW (n_in (decCh.decode r.1.1).1))
          (r.1.2 - (decCh.decode r.1.1).2.2.2)) :=
      isOraclePPTOn_swapBlock (hidxL.unary_mul' (hqct0.comp hpL))
        ((hq0.comp hpL).unary_add' (hidxL.unary_mul' (houtW0.comp hpL))) (hqct0.comp hpL)
    let eL1 := encPair eL encUnit
    have hgetD : ComputableInPolyTime (fun q : List (List Bool) × ℕ => q.1.getD q.2 [])
        (encPair (encList encBits) encUnary) encBits := by fun_prop
    have hrL1 := ComputableInPolyTime.fst eL encUnit
    have hprepL : IsOraclePPTOn (Operation := DeviceOp) eL1 encUnit
        (fun r => prepareBitsAt
          (r.1.1.2 + r.1.2 * outW (n_in (decCh.decode r.1.1.1).1) +
            Q_cap (n_in (decCh.decode r.1.1.1).1))
          (BitString.padWord (P_len (n_in (decCh.decode r.1.1.1).1))
            (encPair encBits encUnary
              ((decCh.decode r.1.1.1).2.1.getD r.1.2 [],
                r.1.1.2 - (decCh.decode r.1.1.1).2.2.2)))) :=
      isOraclePPTOn_prepareBitsAt
        (((hq0.comp (hpL.comp hrL1)).unary_add'
          ((hidxL.comp hrL1).unary_mul' (houtW0.comp (hpL.comp hrL1)))).unary_add'
          (hQ0.comp (hpL.comp hrL1)))
        (ComputableInPolyTime.bitsPadWord (hP0.comp (hpL.comp hrL1))
          (ComputableInPolyTime.encoding_comp
            ((hgetD.comp ((hmsgs0.comp (hpL.comp hrL1)).prod (hidxL.comp hrL1))).prod
              (hqct0.comp (hpL.comp hrL1)))))
    have hstepL : IsOraclePPTOn (Operation := DeviceOp) eL encUnary
        (fun r => do
          swapBlock (r.2 * (r.1.2 - (decCh.decode r.1.1).2.2.2))
            (r.1.2 + r.2 * outW (n_in (decCh.decode r.1.1).1))
            (r.1.2 - (decCh.decode r.1.1).2.2.2)
          prepareBitsAt
            (r.1.2 + r.2 * outW (n_in (decCh.decode r.1.1).1) + Q_cap (n_in (decCh.decode r.1.1).1))
            (BitString.padWord (P_len (n_in (decCh.decode r.1.1).1))
              (encPair encBits encUnary
                ((decCh.decode r.1.1).2.1.getD r.2 [],
                  r.1.2 - (decCh.decode r.1.1).2.2.2)))
          pure (r.2 + 1)) :=
      hswL.bind_with (hprepL.bind_with
        (((hidxL.comp (hrL1.comp (ComputableInPolyTime.fst eL1 encUnit))).unary_add'
          (.const 1)).isOraclePPTOn))
    have hiterL := IsOraclePPTOn.iterateWith_of_bounded_growth
      (Operation := DeviceOp) (input := e0) (stateEncoding := encUnary)
      (count := fun p => (decCh.decode p.1).2.1.length) (initial := fun _ => 0)
      (step := fun p idx => do
        swapBlock (idx * (p.2 - (decCh.decode p.1).2.2.2))
          (p.2 + idx * outW (n_in (decCh.decode p.1).1))
          (p.2 - (decCh.decode p.1).2.2.2)
        prepareBitsAt
          (p.2 + idx * outW (n_in (decCh.decode p.1).1) + Q_cap (n_in (decCh.decode p.1).1))
          (BitString.padWord (P_len (n_in (decCh.decode p.1).1))
            (encPair encBits encUnary
              ((decCh.decode p.1).2.1.getD idx [],
                p.2 - (decCh.decode p.1).2.2.2)))
        pure (idx + 1))
      hk0 (.const 0) hstepL (growth := fun _ => 1) (PolyBounded.const 1)
      (fun p idx next hnext => by
        obtain ⟨_, -, h1⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, h2⟩ := OracleComp.mem_supportWith_bind_iff.mp h1
        rw [OracleComp.eq_of_mem_supportWith_pure h2]; simp [encUnary_apply])
    let e1 := encPair e0 encUnary
    let e2 := encPair e1 encBits
    let e3 := encPair e2 encUnit
    let e4 := encPair e3 encBits
    have hp1 := ComputableInPolyTime.fst e0 encUnary
    have hwA0 := A.polyTime_width.comp (hlam0.prod (hk0.unary_mul' houtW0))
    have hrunA : IsOraclePPTOn (Operation := DeviceOp) e1 encBits
        (fun r => shiftProgram r.1.2
          (A.width (decCh.decode r.1.1).1
            ((decCh.decode r.1.1).2.1.length * outW (n_in (decCh.decode r.1.1).1)))
          (A.program (encUnary (decCh.decode r.1.1).1,
            (decCh.decode r.1.1).2.1.length * outW (n_in (decCh.decode r.1.1).1)))) := by
      have hargA : ComputableInPolyTime
          (fun r : (List Bool × ℕ) × ℕ =>
            (encUnary (decCh.decode r.1.1).1,
              (decCh.decode r.1.1).2.1.length * outW (n_in (decCh.decode r.1.1).1)))
          e1 (encPair encBits encUnary) :=
        (ComputableInPolyTime.encoding_comp (hlam0.comp hp1)).prod
          ((hk0.comp hp1).unary_mul' (houtW0.comp hp1))
      exact isOraclePPTOn_shiftProgram A.oraclePPT hargA (hq0.comp hp1) (hwA0.comp hp1)
    have hp2 := hp1.comp (ComputableInPolyTime.fst e1 encBits)
    have hsk2 := ComputableInPolyTime.unframe.comp (ComputableInPolyTime.snd e1 encBits)
    have hguard2 := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.length_bits.comp hsk2).prod (hL_A_max_pt.comp (hxlen0.comp hp2)))
    have hswStar : IsOraclePPTOn (Operation := DeviceOp) e2 encUnit
        (fun u => swapBlock (decCh.decode u.1.1.1).2.2.2
          (u.1.1.2 + A.width (decCh.decode u.1.1.1).1
            ((decCh.decode u.1.1.1).2.1.length * outW (n_in (decCh.decode u.1.1.1).1)))
          (u.1.1.2 - (decCh.decode u.1.1.1).2.2.2)) :=
      isOraclePPTOn_swapBlock (hqpre0.comp hp2)
        ((hq0.comp hp2).unary_add' (hwA0.comp hp2)) (hqct0.comp hp2)
    have hu3 := ComputableInPolyTime.fst e2 encUnit
    have hp3 := hp2.comp hu3
    have hsk3 := hsk2.comp hu3
    have hrunDec : IsOraclePPTOn (Operation := DeviceOp) e3 encBits
        (fun v => shiftProgram
          (v.1.1.1.2 + A.width (decCh.decode v.1.1.1.1).1
            ((decCh.decode v.1.1.1.1).2.1.length * outW (n_in (decCh.decode v.1.1.1.1).1)))
          (S.dec.width (unframe v.1.2).length (v.1.1.1.2 - (decCh.decode v.1.1.1.1).2.2.2))
          (S.dec.program (unframe v.1.2, v.1.1.1.2 - (decCh.decode v.1.1.1.1).2.2.2))) :=
      isOraclePPTOn_shiftProgram S.dec.oraclePPT (hsk3.prod (hqct0.comp hp3))
        ((hq0.comp hp3).unary_add' (hwA0.comp hp3))
        (S.dec.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hsk3).prod
          (hqct0.comp hp3)))
    have hfinal : IsOraclePPTOn (Operation := DeviceOp) e4 encBits
        (fun w => pure [decide (w.2 = (decCh.decode w.1.1.1.1.1).2.2.1)]) := by
      have hm' := ComputableInPolyTime.snd e3 encBits
      have hms := hmStar0.comp (hp3.comp (ComputableInPolyTime.fst e3 encBits))
      have hbeq : ComputableInPolyTime
          (fun w : ((((List Bool × ℕ) × ℕ) × List Bool) × Unit) × List Bool =>
            decide (w.2 = (decCh.decode w.1.1.1.1.1).2.2.1)) e4 encBool :=
        (ComputableInPolyTime.beq hm' hms).of_enc_eq fun _ => by
          apply congrArg encBool; apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq]; exact decide_eq_true_iff
      have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
      exact (hsing.comp hbeq).isOraclePPTOn
    let decStep (u : ((List Bool × ℕ) × ℕ) × List Bool) (_ : Unit) :
        WordOracleComp DeviceOp (List Bool) :=
      (shiftProgram
        (u.1.1.2 + A.width (decCh.decode u.1.1.1).1
          ((decCh.decode u.1.1.1).2.1.length * outW (n_in (decCh.decode u.1.1.1).1)))
        (S.dec.width (unframe u.2).length (u.1.1.2 - (decCh.decode u.1.1.1).2.2.2))
        (S.dec.program (unframe u.2, u.1.1.2 - (decCh.decode u.1.1.1).2.2.2))).bind
        fun m' => pure [decide (m' = (decCh.decode u.1.1.1).2.2.1)]
    have hdecStep : IsOraclePPTOn (Operation := DeviceOp) e3 encBits (fun v => decStep v.1 v.2) :=
      hrunDec.bind_with hfinal
    let postA (r : (List Bool × ℕ) × ℕ) (k' : List Bool) : WordOracleComp DeviceOp (List Bool) :=
      if decide ((unframe k').length ≤ L_A_max r.1.1.length) = true then
        (swapBlock (decCh.decode r.1.1).2.2.2
          (r.1.2 + A.width (decCh.decode r.1.1).1
            ((decCh.decode r.1.1).2.1.length * outW (n_in (decCh.decode r.1.1).1)))
          (r.1.2 - (decCh.decode r.1.1).2.2.2)).bind (decStep (r, k'))
      else pure [false]
    have hpostA : IsOraclePPTOn (Operation := DeviceOp) e2 encBits (fun u => postA u.1 u.2) :=
      IsOraclePPTOn.cond hguard2
        (hswStar.bind_with (second := decStep) hdecStep)
        (ComputableInPolyTime.const [false]).isOraclePPTOn
    let afterIter (p : List Bool × ℕ) (idx : ℕ) : WordOracleComp DeviceOp (List Bool) :=
      (shiftProgram p.2
        (A.width (decCh.decode p.1).1
          ((decCh.decode p.1).2.1.length * outW (n_in (decCh.decode p.1).1)))
        (A.program (encUnary (decCh.decode p.1).1,
          (decCh.decode p.1).2.1.length * outW (n_in (decCh.decode p.1).1)))).bind
        (postA (p, idx))
    have hafterIter :
        IsOraclePPTOn (Operation := DeviceOp) e1 encBits (fun r => afterIter r.1 r.2) :=
      hrunA.bind_with (second := postA) hpostA
    exact (IsOraclePPTOn.cond hguard
      (hiterL.bind_with (second := afterIter) hafterIter)
      (ComputableInPolyTime.const [false]).isOraclePPTOn).congr fun p => by
      dsimp only [finProg, afterIter, postA, decStep, Function.comp_apply]
      intro _ _ _; rfl
  let fin : QuantumInputQPT :=
    { width := W_fin
      program := finProg
      polyTime_width := hW_fin_pt
      inWidth_le := fun n q => by dsimp [W_fin]; omega
      oraclePPT := hfin_pt }
  refine ⟨fin, ?_⟩
  · intro lam k q_ct msgs cts mStar ctStar hq hms
    rw [QuantumInputQPT.evalBit_eq, QuantumInputQPT.eval_eq]
    dsimp only [fin, finProg]
    set cls := encCh (lam, (List.ofFn msgs, (mStar, k * q_ct)))
    set q_fin := k * q_ct + q_ct
    set n0 := n_in lam
    set Q0 := Q_cap n0
    set S0 := S_len n0
    set outW0 := outW n0
    set M := W_fin cls.length q_fin
    have hdec : decCh.decode cls = (lam, (List.ofFn msgs, (mStar, k * q_ct))) :=
      decCh.decode_enc _
    have hlam_cls : lam ≤ cls.length := by
      dsimp only [cls, encCh]; rw [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hk_cls : k ≤ cls.length := by
      have hlen_list (l : List (List Bool)) : l.length ≤ (encList encBits l).length := by
        induction l with
        | nil => simp
        | cons a tl ih => simp [length_frame]; omega
      have h1 := hlen_list (List.ofFn msgs)
      rw [List.length_ofFn] at h1
      dsimp only [cls, encCh]
      rw [length_encPair, length_encPair]; dsimp only; omega
    have hsub : q_fin - k * q_ct = q_ct := Nat.add_sub_cancel_left (k * q_ct) q_ct
    have hq_le_Q0 : q_ct ≤ Q0 := hq
    have hguard_true :
        (decide (lam ≤ cls.length) && decide ((List.ofFn msgs).length ≤ cls.length) &&
          decide (k * q_ct ≤ q_fin) && (k * q_ct == (List.ofFn msgs).length * (q_fin - k * q_ct)) &&
          decide (q_fin - k * q_ct ≤ Q0)) = true := by
      rw [List.length_ofFn, hsub]
      simp only [hlam_cls, hk_cls, hq_le_Q0, decide_true, Bool.true_and, beq_self_eq_true,
        show k * q_ct ≤ q_fin by dsimp [q_fin]; omega]
    simp only [hdec, List.length_ofFn]
    have hguard_true' :
        (decide (lam ≤ cls.length) && decide (k ≤ cls.length) &&
          decide (k * q_ct ≤ q_fin) && (k * q_ct == k * q_ct) &&
          decide (q_ct ≤ Q0)) = true := by
      simpa only [List.length_ofFn, hsub] using hguard_true
    rw [show (if (decide (lam ≤ cls.length) && decide (k ≤ cls.length) &&
          decide (k * q_ct ≤ k * q_ct + q_ct) && (k * q_ct == k * (k * q_ct + q_ct - k * q_ct)) &&
          decide (k * q_ct + q_ct - k * q_ct ≤ Q_cap (n_in lam))) = true then _ else _) = _ from
      ite_eq_left (by simpa only [q_fin, Q0, n0, hsub] using hguard_true')]
    have hsub' : k * q_ct + q_ct - k * q_ct = q_ct := hsub
    simp only [hsub']
    let sufs : Fin k → List Bool := fun i =>
      BitString.padWord (P_len n0) (encPair encBits encUnary (msgs i, q_ct))
    have hsufs (i : Fin k) : (sufs i).length = S0 :=
      BitString.length_padWord (by
        rw [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
        dsimp only [P_len]; rw [hms i]
        have hlam_n0 : lam ≤ n0 := by dsimp [n0, n_in]; omega
        have hq_n0 : q_ct ≤ Q_cap n0 := hq_le_Q0
        omega)
    have hwA_le : A.width lam (k * outW0) ≤ W_A_max cls.length := by
      have h1 := hpbWa (lam, k * outW0)
      rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
        List.length_replicate] at h1
      dsimp only at h1
      have hout_le : outW0 ≤ outW (n_in cls.length) := by
        have h1' : n_in lam ≤ n_in cls.length := by
          have := hL_sk_mono hlam_cls; dsimp [n_in]; omega
        have h2' : Q_cap (n_in lam) ≤ Q_cap (n_in cls.length) := hQ_cap_mono h1'
        dsimp [outW0, outW, qskeOutW_eq, n0]; omega
      have harg : 2 * lam + 1 + k * outW0 + 1 ≤
          2 * cls.length + 1 + cls.length * outW (n_in cls.length) + 1 := by
        have := Nat.mul_le_mul hk_cls hout_le; omega
      exact le_trans h1 (Nat.mul_le_mul_left cwa (Nat.pow_le_pow_left harg dwa))
    have hM_ge : q_fin + k * outW0 ≤ M := by
      have h1 : k * outW0 ≤ A.width lam (k * outW0) := A.inWidth_le lam (k * outW0)
      dsimp [M, W_fin] at *; omega
    obtain ⟨s_k, hloop_eq, hdens_k⟩ :=
      rearrange_loop_density (outW0 := outW0) (q_fin := q_fin)
        rfl rfl hq_le_Q0 hM_ge cts ctStar sufs hsufs
        (fun idx => BitString.padWord (P_len n0)
          (encPair encBits encUnary ((List.ofFn msgs).getD idx [], q_ct)))
        (fun i => by
          dsimp only [sufs]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt)]
          simp)
        k le_rfl
    let copies : Fin k → QuantumState outW0 := fun i =>
      qskeStateOfCt Q_cap n0 (msgs i) hq_le_Q0 (by rw [hms i]; dsimp [n0, n_in]; omega) (cts i)
    set wA := A.width lam (k * outW0)
    have hA_fit : q_fin + wA ≤ M := by dsimp [M, W_fin]; omega
    have hrest_fit : k * q_ct + q_ct ≤ M - wA := by dsimp [q_fin] at hA_fit; omega
    let ρ_star : QuantumState (M - wA) := embedBlockState hrest_fit ctStar
    have hs_k_eq :
        s_k = productDevice (off := q_fin) hA_fit
          ((QuantumState.tensorTuple copies).toDevice (A.inWidth_le lam (k * outW0))) ρ_star :=
      qskeOWSG_finish_sk_eq hq_le_Q0 (A.inWidth_le lam (k * outW0)) hA_fit hrest_fit
        cts ctStar sufs hsufs s_k hdens_k
    rw [ProbOracleComp.runWith_bind, hloop_eq, PMF.pure_bind, hs_k_eq,
      ProbOracleComp.runWith_bind, runWith_shiftProgram_product hA_fit, PMF.bind_map, PMF.map_bind,
      PMF.map_bind, QuantumInputQPT.eval_eq]
    have hA_bind :
        ((ProbOracleComp.runWith (qHandler wA) (A.program (encUnary lam, k * outW0))
          ((QuantumState.tensorTuple copies).toDevice (A.inWidth_le lam (k * outW0)))).bind
          fun p =>
            let sk' := unframe p.1
            ((ProbOracleComp.runWith (qHandler M)
              (if decide (sk'.length ≤ L_A_max cls.length) then do
                swapBlock (k * q_ct) (q_fin + wA) q_ct
                let m' ← shiftProgram (q_fin + wA) (S.dec.width sk'.length q_ct)
                  (S.dec.program (sk', q_ct))
                pure [decide (m' = mStar)]
              else pure [false])
              (productDevice (off := q_fin) hA_fit p.2 ρ_star)).map Prod.fst).map
              (fun w => w.headD false)) =
        (ProbOracleComp.runWith (qHandler wA) (A.program (encUnary lam, k * outW0))
          ((QuantumState.tensorTuple copies).toDevice (A.inWidth_le lam (k * outW0)))).bind
          fun p => (S.dec.eval (unframe p.1) ctStar).map fun m' => decide (m' = mStar) := by
      refine pmf_bind_congr_support _ _ _ fun p hp_supp => ?_
      have hk'_supp : p.1 ∈ (A.eval (encUnary lam) (QuantumState.tensorTuple copies)).support := by
        rw [QuantumInputQPT.eval_eq, PMF.mem_support_map_iff]
        have hlen_u : (encUnary lam).length = lam := by simp [encUnary_apply]
        refine ⟨⟨p.1, hlen_u.symm ▸ p.2⟩, ?_, rfl⟩
        generalize_proofs hpf he
        revert hpf he
        rw [hlen_u]
        intro _ _
        exact hp_supp
      have hsk'_le : (unframe p.1).length ≤ L_A_max cls.length := by
        have h1 := hlenA (encUnary lam) (QuantumState.tensorTuple copies) p.1 hk'_supp
        rw [length_encPair, encBits_apply, encUnary_apply, encUnary_apply, List.length_replicate,
          List.length_replicate] at h1
        have hout_le : outW0 ≤ outW (n_in cls.length) := by
          have h1' : n_in lam ≤ n_in cls.length := by
            have := hL_sk_mono hlam_cls; dsimp [n_in]; omega
          have h2' : Q_cap (n_in lam) ≤ Q_cap (n_in cls.length) := hQ_cap_mono h1'
          dsimp [outW0, outW, qskeOutW_eq, n0]; omega
        have harg : 2 * lam + 1 + k * outW0 + 1 ≤
            2 * cls.length + 1 + cls.length * outW (n_in cls.length) + 1 := by
          have := Nat.mul_le_mul hk_cls hout_le; omega
        exact le_trans (length_unframe_le p.1)
          (le_trans h1 (Nat.mul_le_mul_left cla (Nat.pow_le_pow_left harg dla)))
      dsimp only
      rw [ite_eq_left (decide_eq_true hsk'_le)]
      set sk' := unframe p.1
      set wD := S.dec.width sk'.length q_ct
      have hdec_le : wD ≤ W_dec_max cls.length q_fin := by
        have h1 := hpbWd (sk'.length, q_ct)
        rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
          List.length_replicate] at h1
        have harg : 2 * sk'.length + 1 + q_ct + 1 ≤ 2 * L_A_max cls.length + 1 + q_fin + 1 := by
          dsimp [q_fin]; omega
        exact le_trans h1 (Nat.mul_le_mul_left cwd (Nat.pow_le_pow_left harg dwd))
      have hdec_fit : (q_fin + wA) + wD ≤ M := by dsimp [M, W_fin]; omega
      have hsw1 : k * q_ct + q_ct ≤ M := by dsimp [q_fin] at hA_fit; omega
      have hsw2 : (q_fin + wA) + q_ct ≤ M := by
        have := S.dec.inWidth_le sk'.length q_ct; omega
      have hdisj : k * q_ct + q_ct ≤ q_fin + wA ∨ (q_fin + wA) + q_ct ≤ k * q_ct :=
        Or.inl (by dsimp [q_fin]; omega)
      rw [ProbOracleComp.runWith_bind, runWith_swapBlock _ _ _ hsw1 hsw2 hdisj, PMF.pure_bind]
      have hrem_A : q_fin + wA ≤ M - wD := by omega
      let ρ_A : QuantumState (M - wD) :=
        deviceToQuantumState (productDevice (off := q_fin) hrem_A p.2
          (QuantumState.zero (M - wD - wA)))
      have hswap_eq :
          permDevice (blockSwapEquiv (k * q_ct) (q_fin + wA) q_ct hsw1 hsw2 hdisj)
            (productDevice (off := q_fin) hA_fit p.2 ρ_star) =
          productDevice (off := q_fin + wA) hdec_fit
            (ctStar.toDevice (S.dec.inWidth_le sk'.length q_ct)) ρ_A :=
        qskeOWSG_finish_swap_eq rfl (S.dec.inWidth_le sk'.length q_ct) hA_fit hrest_fit hdec_fit
          hrem_A hsw1 hsw2 hdisj p.2 ctStar
      rw [hswap_eq, ProbOracleComp.runWith_bind, runWith_shiftProgram_product hdec_fit,
        PMF.bind_map, PMF.map_bind, PMF.map_bind, QuantumInputQPT.eval_eq]
      simp only [ProbOracleComp.runWith_pure, Function.comp_apply, pmf_map_pure, List.headD_cons]
      change (ProbOracleComp.runWith _ _ _).bind
        ((fun m' => PMF.pure (decide (m' = mStar))) ∘ Prod.fst) = _
      rw [← PMF.bind_map]; rfl
    dsimp only [Function.comp_apply]
    have hA_len : (encUnary lam).length = lam := by simp [encUnary_apply]
    have hA_rhs :
        (PMF.map Prod.fst (ProbOracleComp.runWith
          (qHandler (A.width (encUnary lam).length (k * outW0)))
          (A.program (encUnary lam, k * outW0))
          ((QuantumState.tensorTuple copies).toDevice
            (A.inWidth_le (encUnary lam).length (k * outW0))))).bind
          (fun k' => (S.dec.eval (unframe k') ctStar).map fun m' => decide (m' = mStar)) =
        (ProbOracleComp.runWith (qHandler wA) (A.program (encUnary lam, k * outW0))
          ((QuantumState.tensorTuple copies).toDevice (A.inWidth_le lam (k * outW0)))).bind
          fun p => (S.dec.eval (unframe p.1) ctStar).map fun m' => decide (m' = mStar) := by
      rw [PMF.bind_map]
      generalize_proofs h1 h2
      revert h1 h2
      rw [hA_len]
      intro _ _; rfl
    rw [hA_rhs]
    exact hA_bind

end Papers.arxiv_2506_19542
