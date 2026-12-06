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

public import Papers.arxiv_2506_19542.Primitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Probability.PMF.Bind

/-!
# Direct Cryptographic Primitive Reductions and Encoding Utilities

This module establishes foundational output-length bounds, computational-basis state preparation
for fixed-length padded strings, finite-length bit-string counting bounds, and direct implications
among cryptographic primitives used in Section 5 of `arXiv:2506.19542`:

## Main definitions

* `prepareBits`: strict oracle PPT circuit preparing `|x 0^{m - |x|}⟩` from `|0^m⟩`.
* `bitStringsLe`: finite set of all bit strings of length `≤ L`.

## Main results

* `ClassicalQPT.exists_output_length_bound`: every `ClassicalQPT` has a polynomial output-length
  bound on all supported outputs.
* `runWith_prepareBits_zeroDevice`: exact basis-state preparation semantics of `prepareBits`.
* `runWith_shiftProgram_zero_classical_eval`, `runWith_shiftProgram_zero_quantumInput_eval`:
  zero-offset shifted execution laws for `ClassicalQPT` and `QuantumInputQPT`.
* `EVOWPuzz.toOWPuzz`: every efficiently verifiable one-way puzzle is a one-way puzzle.
* `QEFIDPair.exists_efiPair`: every QEFID pair yields an EFI pair via `BitString.padWord` basis
  encoding.
* `QuantumPRG.toEFIDPair`: every quantumly-secure PRG yields an EFID pair.
* `exists_max_error_msg`: extracts a polynomial-length message family maximizing a per-length error
  functional over `{0, 1}^λ`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

/-! ### Output-Length Bounds and Shifted Execution Helpers -/

/-- Every uniform `ClassicalQPT` algorithm has a polynomial upper bound on the bit-length of every
supported output string. -/
theorem ClassicalQPT.exists_output_length_bound (Q : ClassicalQPT) :
    ∃ c d : ℕ, ∀ x y : List Bool, y ∈ (Q.eval x).support → y.length ≤ c * (x.length + 1) ^ d := by
  obtain ⟨c, d, hlen⟩ := Q.oraclePPT.length_le
  refine ⟨c, d, fun x y hy => ?_⟩
  rw [ClassicalQPT.eval_eq, PMF.mem_support_map_iff] at hy
  obtain ⟨⟨y', s'⟩, hmem, rfl⟩ := hy
  exact hlen x (DeviceState (Q.width x.length) Unit Unit) (qHandler (Q.width x.length))
    (zeroDevice (Q.width x.length)) s' y' hmem

/-- Embedding a prefix state `ρ` on `[0, q)` inside `M` qubits factors through any intermediate
width `w` (`q ≤ w ≤ M`) via `productDevice` at offset `0`. -/
theorem toDevice_eq_productDevice_zero_aux {q w M : ℕ} (hqw : q ≤ w) (hwM : w ≤ M)
    (ρ : QuantumState q) :
    ρ.toDevice (le_trans hqw hwM) =
      productDevice (off := 0) (by simpa using hwM) (ρ.toDevice hqw)
        (QuantumState.zero (M - w)) := by
  apply DeviceState.ext
  · ext p r
    rw [productDevice_density, QuantumState.toDevice_density, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
    have hp1 : (QuantumState.splitPrefix hqw (splitBlock (off := 0) (by simpa using hwM) p.1).1).1 =
        (QuantumState.splitPrefix (le_trans hqw hwM) p.1).1 := by
      funext i; simp only [QuantumState.splitPrefix_apply,
        splitBlock_apply]
      exact congrArg p.1 (Fin.ext (by simp))
    have hr1 : (QuantumState.splitPrefix hqw (splitBlock (off := 0) (by simpa using hwM) r.1).1).1 =
        (QuantumState.splitPrefix (le_trans hqw hwM) r.1).1 := by
      funext i; simp only [QuantumState.splitPrefix_apply, splitBlock_apply]
      exact congrArg r.1 (Fin.ext (by simp))
    have hzero_iff (y : Fin M → Bool) :
        (QuantumState.splitPrefix (le_trans hqw hwM) y).2 = (fun _ => false) ↔
        (QuantumState.splitPrefix hqw (splitBlock (off := 0) (by simpa using hwM) y).1).2 =
            (fun _ => false) ∧
          (splitBlock (off := 0) (by simpa using hwM) y).2 = (fun _ => false) := by
      constructor
      · intro hy
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · have := congrFun hy ⟨i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using this
        · have := congrFun hy ⟨w - q + i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
            show q + (w - q + i.val) = i.val + w by
            omega] using this
      · rintro ⟨h1, h2⟩
        funext i
        by_cases hi : q + i.val < w
        · have := congrFun h1 ⟨i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using this
        · have := congrFun h2 ⟨q + i.val - w, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
            show q + i.val - w + w = q + i.val by
            omega] using this
    rw [hp1, hr1]
    by_cases hp : (QuantumState.splitPrefix (le_trans hqw hwM) p.1).2 = fun _ => false <;>
      by_cases hr : (QuantumState.splitPrefix (le_trans hqw hwM) r.1).2 = fun _ => false
    · have hp' := (hzero_iff p.1).mp hp; have hr' := (hzero_iff r.1).mp hr
      simp [hp, hr, hp'.1, hp'.2, hr'.1, hr'.2]
    · have hr' := mt (hzero_iff r.1).mpr hr
      by_cases h1 : (QuantumState.splitPrefix hqw
          (splitBlock (off := 0) (by simpa using hwM) r.1).1).2 = fun _ => false
      · have h2 : (splitBlock (off := 0) (by simpa using hwM) r.1).2 ≠ fun _ => false :=
          fun h2 => hr' ⟨h1, h2⟩
        simp [hr, h2]
      · simp [hr, h1]
    · have hp' := mt (hzero_iff p.1).mpr hp
      by_cases h1 : (QuantumState.splitPrefix hqw
          (splitBlock (off := 0) (by simpa using hwM) p.1).1).2 = fun _ => false
      · have h2 : (splitBlock (off := 0) (by simpa using hwM) p.1).2 ≠ fun _ => false :=
          fun h2 => hp' ⟨h1, h2⟩
        simp [hp, h2]
      · simp [hp, h1]
    · have hp' := mt (hzero_iff p.1).mpr hp
      by_cases h1 : (QuantumState.splitPrefix hqw
          (splitBlock (off := 0) (by simpa using hwM) p.1).1).2 = fun _ => false
      · have h2 : (splitBlock (off := 0) (by simpa using hwM) p.1).2 ≠ fun _ => false :=
          fun h2 => hp' ⟨h1, h2⟩
        simp [hp, h2]
      · simp [hp, h1]
  · rfl

/-- Running `shiftProgram 0 (Q.width x.length) (Q.program x)` on `zeroDevice M` recovers
`Q.eval x`. -/
theorem runWith_shiftProgram_zero_classical_eval (Q : ClassicalQPT) (x : List Bool) {M : ℕ}
    (hM : Q.width x.length ≤ M) :
    (ProbOracleComp.runWith (qHandler M)
      (shiftProgram 0 (Q.width x.length) (Q.program x)) (zeroDevice M)).map Prod.fst =
      Q.eval x := by
  rw [← productDevice_zero (off := 0) (w := Q.width x.length) (m := M) (by simpa using hM),
    runWith_shiftProgram_product (off := 0) (by simpa using hM), PMF.map_comp,
    ClassicalQPT.eval_eq]
  rfl

/-- Running `shiftProgram 0 (Q.width x.length q) (Q.program (x, q))` on `ρ.toDevice hqM` recovers
`Q.eval x ρ`. -/
theorem runWith_shiftProgram_zero_quantumInput_eval (Q : QuantumInputQPT) (x : List Bool)
    {q M : ℕ} (hqM : q ≤ M) (hwM : Q.width x.length q ≤ M) (ρ : QuantumState q) :
    (ProbOracleComp.runWith (qHandler M)
      (shiftProgram 0 (Q.width x.length q) (Q.program (x, q))) (ρ.toDevice hqM)).map Prod.fst =
      Q.eval x ρ := by
  rw [toDevice_eq_productDevice_zero_aux (Q.inWidth_le x.length q) hwM ρ,
    runWith_shiftProgram_product (off := 0) (by simpa using hwM), PMF.map_comp,
    QuantumInputQPT.eval_eq]
  rfl

/-! ### Computational-Basis State Preparation (`prepareBits`) -/

/-- Prepare `|x 0^{m - |x|}⟩` from `|0^m⟩` by applying Pauli `X` on each `i < x.length` with
`x[i] = true`. -/
def prepareBits (x : List Bool) : WordOracleComp DeviceOp Unit :=
  (fun _ => ()) <$> OracleComp.iterate x.length
    (fun idx => (fun _ => idx + 1) <$>
      (if x.getD idx false then DeviceProgram.gate (false, false, idx, []) else pure ())) 0

/-- `prepareBits` is strict oracle PPT. -/
theorem isOraclePPTOn_prepareBits :
    IsOraclePPTOn (Operation := DeviceOp) encBits encUnit prepareBits := by
  unfold prepareBits
  have hstep_base : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encUnit
      (fun p : List Bool × ℕ =>
        if p.1.getD p.2 false then DeviceProgram.gate (Operation := Empty) (false, false, p.2, [])
        else pure ()) := by
    refine IsOraclePPTOn.cond (Operation := DeviceOp) (by fun_prop) ?_
      (ComputableInPolyTime.const ()).isOraclePPTOn
    refine isOraclePPTOn_gate_with ?_
    have hidx : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
        (encPair encBits encUnary) encUnary :=
      ComputableInPolyTime.snd encBits encUnary
    exact (ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.const false).prod (hidx.prod (ComputableInPolyTime.const [])))
  have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encUnary
      (fun p : List Bool × ℕ => (fun _ => p.2 + 1) <$>
        (if p.1.getD p.2 false then DeviceProgram.gate (Operation := Empty) (false, false, p.2, [])
        else pure ())) :=
    hstep_base.map_with (middle := encUnit) (f := fun p _ => p.2 + 1)
      (((ComputableInPolyTime.snd encBits encUnary).comp
        (ComputableInPolyTime.fst (encPair encBits encUnary) encUnit)).unary_add' (.const 1))
  have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
    (Operation := DeviceOp) (input := encBits) (stateEncoding := encUnary)
    (count := List.length) (initial := fun _ => 0)
    (step := fun x idx => (fun _ => idx + 1) <$>
      (if x.getD idx false then DeviceProgram.gate (Operation := Empty) (false, false, idx, [])
      else pure ()))
    (by fun_prop) (ComputableInPolyTime.const 0) hstep
    (growth := fun _ => 1) (PolyBounded.const 1)
    (fun x state next hnext => by
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      simp [encUnary_apply])
  exact hiter.map (ComputableInPolyTime.const ())

/-- Executing `prepareBits x` on `zeroDevice m` (`x.length ≤ m`) deterministically prepares the
computational-basis state `(QuantumState.ofBits x).toDevice hx`. -/
theorem runWith_prepareBits_zeroDevice {m : ℕ} (x : List Bool) (hx : x.length ≤ m) :
    ProbOracleComp.runWith (qHandler m) (prepareBits x) (zeroDevice m) =
      PMF.pure ((), (QuantumState.ofBits x).toDevice hx) := by
  have hloop : ∀ k (hk : k ≤ x.length),
      ProbOracleComp.runWith (qHandler m)
        (OracleComp.iterate k
          (fun idx => (fun _ => idx + 1) <$>
            (if x.getD idx false then DeviceProgram.gate (false, false, idx, []) else pure ())) 0)
        (zeroDevice m) =
      PMF.pure (k, (QuantumState.basis
        (fun i : Fin m => if i.val < k then x.getD i.val false else false)).toDevice le_rfl) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
      congr 1; refine Prod.ext rfl (DeviceState.ext ?_ rfl)
      ext p q
      rw [zeroDevice_density, QuantumState.toDevice_density, QuantumState.embedPrefix_density,
        QuantumState.basis_density, QuantumState.zero_density, QuantumState.zero_density]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, pureState_apply, ket_apply, Nat.not_lt_zero, ↓reduceIte]
      have hzero : ∀ z : Fin (m - m) → Bool, z = fun _ => false :=
        fun z => funext fun i => Fin.elim0 (Nat.sub_self m ▸ i)
      simp [hzero, QuantumState.splitPrefix_apply]
    | succ k ih =>
      intro hk
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.pure_bind,
        ProbOracleComp.runWith_map]
      have hbasis_toDevice (f : Fin m → Bool) (p q : (Fin m → Bool) × Unit) :
          ((QuantumState.basis f).toDevice le_rfl).density p q = pureState (ket f) p.1 q.1 := by
        rw [QuantumState.toDevice_density, QuantumState.embedPrefix_density,
          QuantumState.basis_density, QuantumState.zero_density]
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.kroneckerMap_apply, pureState_apply, ket_apply]
        have hzero : ∀ z : Fin (m - m) → Bool, z = fun _ => false :=
          fun z => funext fun i => Fin.elim0 (Nat.sub_self m ▸ i)
        have h1 (y : Fin m → Bool) : (QuantumState.splitPrefix (le_rfl : m ≤ m) y).1 = y := rfl
        simp [hzero, h1]
      by_cases hb : x.getD k false = true
      · rw [ite_eq_left hb, qHandler_eq, DeviceProgram.runWith_gate emptyOracle emptyService,
          pmf_map_pure]
        congr 1; dsimp only [Prod.map, id_eq]
        refine Prod.ext rfl (DeviceState.ext ?_ rfl)
        ext p q
        have hlt : k < m := by omega
        rw [density_instruction_not ⟨k, hlt⟩, hbasis_toDevice, hbasis_toDevice,
          pureState_apply, pureState_apply, ket_apply, ket_apply, ket_apply, ket_apply]
        have hupd (z : Fin m → Bool) :
            Function.update z ⟨k, hlt⟩ (!z ⟨k, hlt⟩) =
              (fun i : Fin m => if i.val < k then x.getD i.val false else false) ↔
            z = (fun i : Fin m => if i.val < k + 1 then x.getD i.val false else false) := by
          constructor
          · intro h
            funext i
            by_cases hik : i.val = k
            · have hi : i = ⟨k, hlt⟩ := Fin.ext hik
              have h0 := congrFun h ⟨k, hlt⟩
              simp only [Function.update_self, lt_irrefl, ↓reduceIte, Bool.not_eq_false'] at h0
              rw [hi, h0]
              simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, hb]
            · have hne : i ≠ ⟨k, hlt⟩ := fun he => hik (congrArg Fin.val he)
              have h0 := congrFun h i
              simp only [Function.update_of_ne hne] at h0
              rw [h0]
              by_cases hlt' : i.val < k
              · have hlt'' : i.val < k + 1 := by omega
                simp [hlt', hlt'']
              · have hlt'' : ¬ (i.val < k + 1) := by omega
                simp [hlt', hlt'']
          · intro h
            subst h
            funext i
            by_cases hik : i.val = k
            · have hi : i = ⟨k, hlt⟩ := Fin.ext hik
              rw [hi]
              simp only [Function.update_self, lt_irrefl, lt_add_iff_pos_right, zero_lt_one,
                ↓reduceIte, hb, Bool.not_true]
            · have hne : i ≠ ⟨k, hlt⟩ := fun he => hik (congrArg Fin.val he)
              rw [Function.update_of_ne hne]
              by_cases hlt' : i.val < k
              · have hlt'' : i.val < k + 1 := by omega
                simp [hlt', hlt'']
              · have hlt'' : ¬ (i.val < k + 1) := by omega
                simp [hlt', hlt'']
        simp only [hupd]
      · have hbf : x.getD k false = false := Bool.eq_false_iff.mpr hb
        rw [ite_eq_right hb, ProbOracleComp.runWith_pure, pmf_map_pure]
        congr 1; dsimp only [Prod.map, id_eq]
        refine Prod.ext rfl ?_
        have hfun : (fun i : Fin m => if i.val < k then x.getD i.val false else false) =
            (fun i : Fin m => if i.val < k + 1 then x.getD i.val false else false) := by
          funext i
          by_cases hik : i.val = k
          · simp only [hik, lt_irrefl, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, hbf]
          · by_cases hlt' : i.val < k
            · have hlt'' : i.val < k + 1 := by omega
              simp [hlt', hlt'']
            · have hlt'' : ¬ (i.val < k + 1) := by omega
              simp [hlt', hlt'']
        rw [hfun]
  rw [prepareBits, ProbOracleComp.runWith_map, hloop x.length le_rfl, pmf_map_pure]
  congr 1; dsimp only [Prod.map, id_eq]
  refine Prod.ext rfl (DeviceState.ext ?_ rfl)
  ext p q
  rw [QuantumState.toDevice_density, QuantumState.toDevice_density,
    QuantumState.embedPrefix_density, QuantumState.embedPrefix_density,
    QuantumState.basis_density, QuantumState.ofBits_density, QuantumState.zero_density,
    QuantumState.zero_density]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, pureState_apply, ket_apply]
  have hzero : ∀ z : Fin (m - m) → Bool, z = fun _ => false :=
    fun z => funext fun i => Fin.elim0 (Nat.sub_self m ▸ i)
  have h1 (y : Fin m → Bool) : (QuantumState.splitPrefix (le_rfl : m ≤ m) y).1 = y := rfl
  have hiff (y : Fin m → Bool) :
      (y = fun i : Fin m => if i.val < x.length then x.getD i.val false else false) ↔
      ((QuantumState.splitPrefix hx y).1 = (fun i : Fin x.length => x[i]) ∧
       (QuantumState.splitPrefix hx y).2 = fun _ => false) := by
    constructor
    · intro hy; subst hy
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · simp [QuantumState.splitPrefix_apply, List.getD_eq_getElem?_getD]
      · simp only [QuantumState.splitPrefix_apply]
        rw [ite_eq_right (by omega)]
    · rintro ⟨h1', h2'⟩
      funext i
      by_cases hi : i.val < x.length
      · have := congrFun h1' ⟨i.val, hi⟩
        simpa [QuantumState.splitPrefix_apply, hi, List.getD_eq_getElem?_getD] using this
      · have := congrFun h2' ⟨i.val - x.length, by omega⟩
        simp only [QuantumState.splitPrefix_apply,
          show x.length + (i.val - x.length) = i.val by omega] at this
        simpa [hi] using this
  simp only [hzero, h1, ↓reduceIte, star_one, mul_one]
  by_cases hp : p.1 = fun i : Fin m => if i.val < x.length then x.getD i.val false else false <;>
    by_cases hq : q.1 = fun i : Fin m => if i.val < x.length then x.getD i.val false else false
  · have hp' := (hiff p.1).mp hp; have hq' := (hiff q.1).mp hq
    rw [hp'.1, hp'.2, hq'.1, hq'.2, hp, hq]
    simp only [↓reduceIte, mul_one, star_one]
  · have hq' := mt (hiff q.1).mpr hq
    by_cases h1' : (QuantumState.splitPrefix hx q.1).1 = fun i : Fin x.length => x[i]
    · have h2' : (QuantumState.splitPrefix hx q.1).2 ≠ fun _ => false := fun h => hq' ⟨h1', h⟩
      rw [ite_eq_right (fun h => absurd h hq), ite_eq_right (fun h => absurd h h2')]
      simp only [mul_zero, star_zero]
    · rw [ite_eq_right (fun h => absurd h hq), ite_eq_right (fun h => absurd h h1')]
      simp only [mul_zero, star_zero, zero_mul]
  · have hp' := mt (hiff p.1).mpr hp
    by_cases h1' : (QuantumState.splitPrefix hx p.1).1 = fun i : Fin x.length => x[i]
    · have h2' : (QuantumState.splitPrefix hx p.1).2 ≠ fun _ => false := fun h => hp' ⟨h1', h⟩
      rw [ite_eq_right (fun h => absurd h hp), ite_eq_right (fun h => absurd h h2')]
      simp only [mul_zero, zero_mul]
    · rw [ite_eq_right (fun h => absurd h hp), ite_eq_right (fun h => absurd h h1')]
      simp only [zero_mul]
  · have hp' := mt (hiff p.1).mpr hp
    by_cases h1' : (QuantumState.splitPrefix hx p.1).1 = fun i : Fin x.length => x[i]
    · have h2' : (QuantumState.splitPrefix hx p.1).2 ≠ fun _ => false := fun h => hp' ⟨h1', h⟩
      rw [ite_eq_right (fun h => absurd h hp), ite_eq_right (fun h => absurd h h2')]
      simp only [mul_zero, zero_mul]
    · rw [ite_eq_right (fun h => absurd h hp), ite_eq_right (fun h => absurd h h1')]
      simp only [zero_mul]

/-- `QuantumState.ofBits (BitString.padWord L w)` cast along `BitString.length_padWord hw` equals
the computational-basis state for `fun i => (BitString.padWord L w).getD i.val false`. -/
theorem ofBits_padWord_cast_eq_basis {L : ℕ} {w : List Bool} (hw : w.length ≤ L) :
    (QuantumState.ofBits (BitString.padWord L w)).cast (BitString.length_padWord hw) =
      QuantumState.basis (fun i : Fin (2 * L + 1) => (BitString.padWord L w).getD i.val false) := by
  ext p q
  rw [QuantumState.cast_density, QuantumState.ofBits_density, QuantumState.basis_density,
    pureState_apply, pureState_apply, ket_apply, ket_apply, ket_apply, ket_apply]
  have hiff (z : Fin (2 * L + 1) → Bool) :
      (z ∘ Fin.cast (BitString.length_padWord hw)) =
        (fun i : Fin (BitString.padWord L w).length => (BitString.padWord L w)[i]) ↔
      z = (fun i : Fin (2 * L + 1) => (BitString.padWord L w).getD i.val false) := by
    constructor
    · intro h
      funext i
      have h0 := congrFun h (Fin.cast (BitString.length_padWord hw).symm i)
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq] at h0
      rw [h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        rw [BitString.length_padWord hw]; exact i.isLt), Option.getD_some]
      rfl
    · intro h; subst h
      funext i
      simp only [Function.comp_apply, Fin.val_cast, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem i.isLt, Option.getD_some]
      rfl
  simp only [hiff]

/-! ### Finite Bit-String Counting and Error-Maximizing Helpers -/

/-- Finite set of all bit strings of length at most `L`. -/
def bitStringsLe : ℕ → Finset (List Bool)
  | 0 => {[]}
  | L + 1 => bitStringsLe L ∪
      (Finset.univ : Finset (BitString (L + 1))).image List.ofFn

/-- Every bit string of length at most `L` belongs to `bitStringsLe L`. -/
theorem mem_bitStringsLe_of_length_le {L : ℕ} {w : List Bool} (hw : w.length ≤ L) :
    w ∈ bitStringsLe L := by
  induction L with
  | zero =>
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    simp [bitStringsLe, hnil]
  | succ L ih =>
    rcases Nat.lt_or_eq_of_le hw with hlt | heq
    · exact Finset.mem_union_left _ (ih (Nat.lt_succ_iff.mp hlt))
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨fun i : Fin (L + 1) => w[i.val]'(by omega), Finset.mem_univ _, ?_⟩)
      refine List.ext_getElem (by simp [heq]) fun j hj1 hj2 => ?_
      simp only [List.getElem_ofFn]

/-- Every bit string in `bitStringsLe L` has length at most `L`. -/
theorem length_le_of_mem_bitStringsLe {L : ℕ} {w : List Bool} (hw : w ∈ bitStringsLe L) :
    w.length ≤ L := by
  induction L with
  | zero => simp [bitStringsLe] at hw; simp [hw]
  | succ L ih =>
    simp only [bitStringsLe, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
    rcases hw with h | ⟨v, rfl⟩
    · exact Nat.le_succ_of_le (ih h)
    · simp

/-- Cardinality of `bitStringsLe L` is strictly less than `2 ^ (L + 1)`. -/
theorem card_bitStringsLe_lt (L : ℕ) : (bitStringsLe L).card < 2 ^ (L + 1) := by
  induction L with
  | zero => simp [bitStringsLe]
  | succ L ih =>
    have hle : (bitStringsLe (L + 1)).card ≤ (bitStringsLe L).card +
        ((Finset.univ : Finset (BitString (L + 1))).image List.ofFn).card :=
      Finset.card_union_le _ _
    have himg : ((Finset.univ : Finset (BitString (L + 1))).image List.ofFn).card ≤
        2 ^ (L + 1) := by
      calc _ ≤ (Finset.univ : Finset (BitString (L + 1))).card := Finset.card_image_le
        _ = 2 ^ (L + 1) := by simp [Fintype.card_bool, Fintype.card_fin]
    have hpow : 2 ^ (L + 2) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
    omega

/-- For any distribution `μ : PMF (List Bool)`, the probabilities of `[false]` and `[true]` sum to
at most `1`. -/
theorem pmf_eq_false_add_eq_true_le_one (μ : PMF (List Bool)) :
    ((μ.map fun w => decide (w = [false])) true).toReal +
      ((μ.map fun w => decide (w = [true])) true).toReal ≤ 1 := by
  have h1 : (μ.map fun w => decide (w = [false])) true = μ [false] := by
    rw [PMF.map_apply, tsum_eq_single ([false] : List Bool)]
    · simp
    · intro w hw; simp [hw]
  have h2 : (μ.map fun w => decide (w = [true])) true = μ [true] := by
    rw [PMF.map_apply, tsum_eq_single ([true] : List Bool)]
    · simp
    · intro w hw; simp [hw]
  rw [h1, h2]
  have hne : ([false] : List Bool) ≠ [true] := by decide
  have hsum : μ [false] + μ [true] ≤ 1 := by
    have hle : ∑ w ∈ ({[false], [true]} : Finset (List Bool)), μ w ≤ ∑' w : List Bool, μ w :=
      CompleteLattice.summable.sum_le_tsum _ (fun _ _ => zero_le)
    rw [Finset.sum_pair hne, μ.tsum_coe] at hle
    exact hle
  have hleR := ENNReal.toReal_mono ENNReal.one_ne_top hsum
  rwa [ENNReal.toReal_add (μ.apply_ne_top _) (μ.apply_ne_top _), ENNReal.toReal_one] at hleR

/-- Given any real-valued error functional `err : ℕ → List Bool → ℝ`, there exists a message family
`msg : ℕ → List Bool` of length `λ` maximizing `err lam` over all `λ`-bit strings. -/
theorem exists_max_error_msg (err : ℕ → List Bool → ℝ) :
    ∃ msg : ℕ → List Bool,
      (∀ lam, (msg lam).length = lam) ∧
      (∀ lam (m : BitString lam), err lam (List.ofFn m) ≤ err lam (msg lam)) := by
  classical
  have hex (lam : ℕ) : ∃ m : BitString lam,
      ∀ m' : BitString lam, err lam (List.ofFn m') ≤ err lam (List.ofFn m) := by
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (BitString lam))
      (fun m => err lam (List.ofFn m)) Finset.univ_nonempty
    exact ⟨m, fun m' => hm m' (Finset.mem_univ m')⟩
  refine ⟨fun lam => List.ofFn (Classical.choose (hex lam)),
    fun lam => List.length_ofFn,
    fun lam m' => Classical.choose_spec (hex lam) m'⟩

/-! ### Direct Primitive Reductions (`EVOWPuzz → OWPuzz`, `QEFID → EFI`, `PRG → EFID`) -/

/-- Every efficiently verifiable one-way puzzle (`EVOWPuzz`) is immediately a one-way puzzle
(`OWPuzz`). -/
noncomputable def EVOWPuzz.toOWPuzz (E : EVOWPuzz) : OWPuzz where
  samp := E.samp
  ver lam k' s := E.ver.evalBit (encPair encUnary (encPair encBits encBits) (lam, (k', s)))
  correct := E.correct
  oneWay := E.oneWay

/-- `QuantumState.basis` is injective. -/
private theorem quantumState_basis_injective {q : ℕ} :
    Function.Injective (QuantumState.basis (q := q)) := by
  intro x y h
  have hent := congrArg (fun ρ : QuantumState q => ρ.density x x) h
  rw [QuantumState.basis_density, QuantumState.basis_density, pureState_apply, pureState_apply,
    ket_apply, ket_apply] at hent
  simp only [↓reduceIte, star_one, mul_one] at hent
  by_contra hne
  have hne' : x ≠ y := hne
  simp [hne'] at hent

/-- Computational-basis measurement of a mixed basis-state ensemble recovers the exact classical
distribution. -/
private theorem densityProb_basis_mixDensity_map_basis {q : ℕ} (ν : PMF (Fin q → Bool))
    (z : Fin q → Bool) :
    POVM.basis.densityProb (QuantumState.mixDensity (ν.map QuantumState.basis)) z =
      (ν z).toReal := by
  rw [POVM.densityProb, trace_mul_mixDensity]
  rw [tsum_eq_single (QuantumState.basis z)]
  · have htr : (POVM.basis.effect z * (QuantumState.basis z).density).trace = 1 := by
      rw [POVM.basis_effect, Matrix.trace_single_mul, one_smul, QuantumState.basis_density,
        pureState_apply, ket_apply]
      simp
    have hmap : (ν.map QuantumState.basis) (QuantumState.basis z) = ν z := by
      rw [PMF.map_apply, tsum_eq_single z]
      · simp
      · intro x hx; rw [ite_eq_right]; intro heq; exact hx (quantumState_basis_injective heq).symm
    rw [htr, mul_one, hmap, Complex.ofReal_re]
  · intro ρ hρ
    by_cases hmem : ρ ∈ (ν.map QuantumState.basis).support
    · rw [PMF.mem_support_map_iff] at hmem
      obtain ⟨x, -, rfl⟩ := hmem
      have hxz : x ≠ z := fun h => hρ (congrArg QuantumState.basis h)
      have htr : (POVM.basis.effect z * (QuantumState.basis x).density).trace = 0 := by
        rw [POVM.basis_effect, Matrix.trace_single_mul, one_smul, QuantumState.basis_density,
          pureState_apply, ket_apply]
        simp [Ne.symm hxz]
      rw [htr, mul_zero]
    · have h0 : (ν.map QuantumState.basis) ρ = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
      rw [h0, ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul]

/-- Every `QEFIDPair` yields an `EFIPair` (`C:ChuGolGra24`): encode classical samples `w` into the
fixed-length computational-basis state `|BitString.padWord (L λ) w⟩`. -/
theorem QEFIDPair.exists_efiPair (Q : QEFIDPair) : Nonempty EFIPair := by
  obtain ⟨c₀, d₀, hlen₀⟩ := Q.d₀.exists_output_length_bound
  obtain ⟨c₁, d₁, hlen₁⟩ := Q.d₁.exists_output_length_bound
  let L (lam : ℕ) : ℕ := c₀ * (lam + 1) ^ d₀ + c₁ * (lam + 1) ^ d₁
  have hL0 (lam : ℕ) : c₀ * (lam + 1) ^ d₀ ≤ L lam := Nat.le_add_right _ _
  have hL1 (lam : ℕ) : c₁ * (lam + 1) ^ d₁ ≤ L lam := Nat.le_add_left _ _
  have hL_pt : ComputableInPolyTime L encUnary encUnary := by
    have hid := ComputableInPolyTime.id' (encIn := encUnary)
    have h0 := (ComputableInPolyTime.const c₀).unary_mul'
      ((ComputableInPolyTime.unary_pow d₀).comp (hid.unary_add' (.const 1)))
    have h1 := (ComputableInPolyTime.const c₁).unary_mul'
      ((ComputableInPolyTime.unary_pow d₁).comp (hid.unary_add' (.const 1)))
    exact h0.unary_add' h1
  let outW (lam : ℕ) : ℕ := 2 * L lam + 1
  have houtW_pt : ComputableInPolyTime outW encUnary encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' hL_pt).unary_add' (.const 1)
  have hpadWord_pt : ComputableInPolyTime (fun p : ℕ × List Bool => BitString.padWord p.1 p.2)
      (encPair encUnary encBits) encBits := by fun_prop
  have hmkG (d : ClassicalQPT) (hd_len : ∀ lam w, w ∈ (d.eval (encUnary lam)).support →
      w.length ≤ L lam) :
      ∃ (g : QuantumOutputQPT) (hgw : ∀ lam, g.outWidth (encUnary lam).length = outW lam),
        ∀ lam, (g.eval (encUnary lam)).map (QuantumState.cast (hgw lam)) =
          ((d.eval (encUnary lam)).map
            (fun w (i : Fin (outW lam)) => (BitString.padWord (L lam) w).getD i.val false)).map
            QuantumState.basis := by
    let W (n : ℕ) : ℕ := max (d.width n) (outW n)
    have hW_pt : ComputableInPolyTime W encUnary encUnary :=
      ComputableInPolyTime.unary_max.comp (d.polyTime_width.prod houtW_pt)
    let prog (x : List Bool) : WordOracleComp DeviceOp Unit := do
      let w ← shiftProgram 0 (d.width x.length) (d.program x)
      resetRange 0 (W x.length)
      prepareBits (BitString.padWord (L x.length) w)
    have hprog : IsOraclePPTOn (Operation := DeviceOp) encBits encUnit prog := by
      have hlen := ComputableInPolyTime.length_bits
      have h1 : IsOraclePPTOn (Operation := DeviceOp) encBits encBits
          (fun x => shiftProgram 0 (d.width x.length) (d.program x)) :=
        isOraclePPTOn_shiftProgram d.oraclePPT (ComputableInPolyTime.id' (encIn := encBits))
          (.const 0) (d.polyTime_width.comp hlen)
      have h2 : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encBits) encUnit
          (fun p : List Bool × List Bool => resetRange 0 (W p.1.length)) :=
        isOraclePPTOn_resetRange (.const 0)
          (hW_pt.comp (hlen.comp (ComputableInPolyTime.fst encBits encBits)))
      have h3 : IsOraclePPTOn (Operation := DeviceOp) (encPair (encPair encBits encBits) encUnit)
          encUnit (fun q : (List Bool × List Bool) × Unit =>
            prepareBits (BitString.padWord (L q.1.1.length) q.1.2)) := by
        have hp := ComputableInPolyTime.fst (encPair encBits encBits) encUnit
        have hx := (ComputableInPolyTime.fst encBits encBits).comp hp
        have hw := (ComputableInPolyTime.snd encBits encBits).comp hp
        exact isOraclePPTOn_prepareBits.preprocess
          (hpadWord_pt.comp ((hL_pt.comp (hlen.comp hx)).prod hw))
      exact h1.bind_with (h2.bind_with h3)
    obtain ⟨g, hgw, hgeval⟩ :=
      exists_quantumOutputQPT_ofOraclePPTOn W outW hW_pt houtW_pt (fun _ => le_max_right _ _)
        prog hprog
    have hgw_lam (lam : ℕ) : g.outWidth (encUnary lam).length = outW lam := by
      rw [hgw, encUnary_apply, List.length_replicate]
    refine ⟨g, hgw_lam, fun lam => ?_⟩
    have hge := hgeval (encUnary lam)
    have hlen_u : (encUnary lam).length = lam := by simp [encUnary_apply]
    have hge' : (g.eval (encUnary lam)).map (QuantumState.cast (hgw_lam lam)) =
        ((ProbOracleComp.runWith (qHandler (W lam)) (prog (encUnary lam))
          (zeroDevice (W lam))).map
          (fun p => (deviceToQuantumState p.2).traceSuffix
            (le_max_right (d.width lam) (outW lam)))) := by
      have hgen : ∀ {n : ℕ} (hn : (encUnary lam).length = n)
          (h1 : g.outWidth (encUnary lam).length = outW (encUnary lam).length)
          (h2 : g.outWidth (encUnary lam).length = outW n),
          (g.eval (encUnary lam)).map (QuantumState.cast h2) =
            ((ProbOracleComp.runWith (qHandler (W n)) (prog (encUnary lam))
              (zeroDevice (W n))).map
              (fun p => (deviceToQuantumState p.2).traceSuffix
                (le_max_right (d.width n) (outW n)))) := by
        intro n hn h1 h2; subst hn; exact hge
      exact hgen hlen_u (congrFun hgw (encUnary lam).length) (hgw_lam lam)
    rw [hge']
    dsimp only [prog]
    have hdw : 0 + d.width lam ≤ W lam := by dsimp [W]; omega
    rw [hlen_u, ProbOracleComp.runWith_bind,
      ← productDevice_zero (off := 0) (w := d.width lam) (m := W lam) hdw,
      runWith_shiftProgram_product (off := 0) hdw,
      PMF.bind_map, PMF.map_bind, ClassicalQPT.eval_eq, PMF.map_comp, PMF.map_comp]
    rw [hlen_u]
    have hbind_eq :
        (ProbOracleComp.runWith (qHandler (d.width lam)) (d.program (encUnary lam))
          (zeroDevice (d.width lam))).bind (fun p =>
            (ProbOracleComp.runWith (qHandler (W lam))
              (resetRange 0 (W lam) >>= fun _ => prepareBits (BitString.padWord (L lam) p.1))
              (productDevice (off := 0) hdw
                p.2 (QuantumState.zero (W lam - d.width lam)))).map
              (fun r => (deviceToQuantumState r.2).traceSuffix (le_max_right (d.width lam)
                (outW lam)))) =
        (ProbOracleComp.runWith (qHandler (d.width lam)) (d.program (encUnary lam))
          (zeroDevice (d.width lam))).bind (fun p =>
            PMF.pure (QuantumState.basis
              (fun i : Fin (outW lam) => (BitString.padWord (L lam) p.1).getD i.val false))) := by
      refine pmf_bind_congr_support _ _ _ fun p hp => ?_
      have hw_mem : p.1 ∈ (d.eval (encUnary lam)).support := by
        have heval : d.eval (encUnary lam) =
            (ProbOracleComp.runWith (qHandler (d.width lam)) (d.program (encUnary lam))
              (zeroDevice (d.width lam))).map Prod.fst := by
          rw [ClassicalQPT.eval_eq, hlen_u]
        rw [heval, PMF.mem_support_map_iff]
        exact ⟨p, hp, rfl⟩
      have hw_le : p.1.length ≤ L lam := hd_len lam p.1 hw_mem
      have hpad_len : (BitString.padWord (L lam) p.1).length = outW lam :=
        BitString.length_padWord hw_le
      have hpad_le : (BitString.padWord (L lam) p.1).length ≤ W lam :=
        hpad_len ▸ le_max_right (d.width lam) (outW lam)
      rw [ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind,
        runWith_prepareBits_zeroDevice _ hpad_le, pmf_map_pure]
      congr 1
      have hdev : (deviceToQuantumState
          ((QuantumState.ofBits (BitString.padWord (L lam) p.1)).toDevice hpad_le)).traceSuffix
          (le_max_right (d.width lam) (outW lam)) =
          (QuantumState.ofBits (BitString.padWord (L lam) p.1)).cast hpad_len := by
        have hgen : ∀ {a b m : ℕ} (hab : a = b) (hb : b ≤ m) (ρ : QuantumState a),
            (deviceToQuantumState (ρ.toDevice (hab ▸ hb))).traceSuffix hb = ρ.cast hab := by
          intro a b m hab hb ρ
          subst hab
          rw [deviceToQuantumState_toDevice, QuantumState.traceSuffix_embedPrefix,
            QuantumState.cast_rfl]
        exact hgen hpad_len (le_max_right (d.width lam) (outW lam)) _
      rw [hdev, ofBits_padWord_cast_eq_basis hw_le]
    simpa only [← PMF.bind_pure_comp, Function.comp_def] using hbind_eq
  have hd0_len (lam : ℕ) (w : List Bool) (hw : w ∈ (Q.d₀.eval (encUnary lam)).support) :
      w.length ≤ L lam := by
    have h1 := hlen₀ (encUnary lam) w hw
    simp only [encUnary_apply, List.length_replicate] at h1
    exact le_trans h1 (hL0 lam)
  have hd1_len (lam : ℕ) (w : List Bool) (hw : w ∈ (Q.d₁.eval (encUnary lam)).support) :
      w.length ≤ L lam := by
    have h1 := hlen₁ (encUnary lam) w hw
    simp only [encUnary_apply, List.length_replicate] at h1
    exact le_trans h1 (hL1 lam)
  obtain ⟨g₀, hgw₀, hg₀⟩ := hmkG Q.d₀ hd0_len
  obtain ⟨g₁, hgw₁, hg₁⟩ := hmkG Q.d₁ hd1_len
  refine ⟨{
    outWidth := outW
    polyTime_outWidth := houtW_pt
    g₀ := g₀
    g₁ := g₁
    outWidth_g₀ := hgw₀
    outWidth_g₁ := hgw₁
    statFar := by
      obtain ⟨p, N, hp⟩ := Q.statFar
      refine ⟨p, N, fun lam hlam => le_trans (hp lam hlam) ?_⟩
      let enc (w : List Bool) : Fin (outW lam) → Bool :=
        fun i => (BitString.padWord (L lam) w).getD i.val false
      let ν₀ := (Q.d₀.eval (encUnary lam)).map enc
      let ν₁ := (Q.d₁.eval (encUnary lam)).map enc
      have hρ₀ : QuantumState.mixDensity
          ((g₀.eval (encUnary lam)).map (QuantumState.cast (hgw₀ lam))) =
          QuantumState.mixDensity (ν₀.map QuantumState.basis) := by
        rw [hg₀ lam]
      have hρ₁ : QuantumState.mixDensity
          ((g₁.eval (encUnary lam)).map (QuantumState.cast (hgw₁ lam))) =
          QuantumState.mixDensity (ν₁.map QuantumState.basis) := by
        rw [hg₁ lam]
      rw [hρ₀, hρ₁]
      have hinj_le {w₁ w₂ : List Bool} (hl1 : w₁.length ≤ L lam) (hl2 : w₂.length ≤ L lam)
          (heq : enc w₁ = enc w₂) : w₁ = w₂ := by
        have hpad_eq : BitString.padWord (L lam) w₁ = BitString.padWord (L lam) w₂ := by
          refine List.ext_getElem
            ((BitString.length_padWord hl1).trans (BitString.length_padWord hl2).symm)
            fun j hj1 hj2 => ?_
          have hlt : j < outW lam := by
            change j < 2 * L lam + 1
            rw [← BitString.length_padWord hl1]
            exact hj1
          have h0 := congrFun heq ⟨j, hlt⟩
          simpa [enc, List.getD_eq_getElem?_getD, hj1, hj2] using h0
        exact BitString.word_eq_of_padWord_eq hpad_eq
      have hstat_eq : statDist (Q.d₀.eval (encUnary lam)) (Q.d₁.eval (encUnary lam)) =
          (1 / 2 : ℝ) * ∑ z : Fin (outW lam) → Bool, |(ν₀ z).toReal - (ν₁ z).toReal| := by
        let S : Finset (List Bool) := bitStringsLe (L lam)
        have hν0_at (w : List Bool) (hw : w ∈ S) :
            ν₀ (enc w) = Q.d₀.eval (encUnary lam) w := by
          rw [PMF.map_apply, tsum_eq_single w]
          · simp
          · intro w' hw'
            by_cases hmem' : w' ∈ (Q.d₀.eval (encUnary lam)).support
            · rw [ite_eq_right]; intro heq
              exact hw' (hinj_le (length_le_of_mem_bitStringsLe hw) (hd0_len lam w' hmem') heq).symm
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem']; simp
        have hν1_at (w : List Bool) (hw : w ∈ S) :
            ν₁ (enc w) = Q.d₁.eval (encUnary lam) w := by
          rw [PMF.map_apply, tsum_eq_single w]
          · simp
          · intro w' hw'
            by_cases hmem' : w' ∈ (Q.d₁.eval (encUnary lam)).support
            · rw [ite_eq_right]; intro heq
              exact hw' (hinj_le (length_le_of_mem_bitStringsLe hw) (hd1_len lam w' hmem') heq).symm
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem']; simp
        rw [statDist_eq_half_tsum]
        congr 1
        have hsupp (w : List Bool) (hw : w ∉ S) :
            |(Q.d₀.eval (encUnary lam) w).toReal - (Q.d₁.eval (encUnary lam) w).toReal| = 0 := by
          have hnot0 : w ∉ (Q.d₀.eval (encUnary lam)).support := fun h =>
            hw (mem_bitStringsLe_of_length_le (hd0_len lam w h))
          have hnot1 : w ∉ (Q.d₁.eval (encUnary lam)).support := fun h =>
            hw (mem_bitStringsLe_of_length_le (hd1_len lam w h))
          rw [(PMF.apply_eq_zero_iff _ _).mpr hnot0, (PMF.apply_eq_zero_iff _ _).mpr hnot1]
          simp
        rw [tsum_eq_sum (s := S) hsupp]
        have hzero_outside (z : Fin (outW lam) → Bool) (hz : z ∉ S.image enc) :
            |(ν₀ z).toReal - (ν₁ z).toReal| = 0 := by
          have hz0 : ν₀ z = 0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff]; intro w
            by_cases hmem : w ∈ (Q.d₀.eval (encUnary lam)).support
            · rw [ite_eq_right]; intro heq
              exact hz (Finset.mem_image.mpr
                ⟨w, mem_bitStringsLe_of_length_le (hd0_len lam w hmem), heq.symm⟩)
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem]; simp
          have hz1 : ν₁ z = 0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff]; intro w
            by_cases hmem : w ∈ (Q.d₁.eval (encUnary lam)).support
            · rw [ite_eq_right]; intro heq
              exact hz (Finset.mem_image.mpr
                ⟨w, mem_bitStringsLe_of_length_le (hd1_len lam w hmem), heq.symm⟩)
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem]; simp
          simp [hz0, hz1]
        rw [← Finset.sum_subset (Finset.subset_univ (S.image enc))
          (fun z _ hz => hzero_outside z hz)]
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun w hw => ?_
          rw [hν0_at w hw, hν1_at w hw]
        · intro w₁ hw₁ w₂ hw₂ heq
          exact hinj_le (length_le_of_mem_bitStringsLe hw₁)
            (length_le_of_mem_bitStringsLe hw₂) heq
      rw [hstat_eq]
      have hdp := POVM.basis.half_sum_abs_densityProb_sub_le_traceDistance
        (QuantumState.mixDensity (ν₀.map QuantumState.basis))
        (QuantumState.mixDensity (ν₁.map QuantumState.basis))
      simpa only [densityProb_basis_mixDensity_map_basis] using hdp
    compInd := fun A => by
      obtain ⟨cA, dA, hpbA⟩ := exists_poly_bound A.polyTime_width
      obtain ⟨cO, dO, hpbO⟩ := exists_poly_bound houtW_pt
      let WA (n : ℕ) : ℕ :=
        max (cO * (n + 1) ^ dO) (cA * (2 * n + 1 + cO * (n + 1) ^ dO + 1) ^ dA)
      have hWA_pt : ComputableInPolyTime WA encUnary encUnary := by
        have hn := ComputableInPolyTime.id' (encIn := encUnary)
        have hO := (ComputableInPolyTime.const cO).unary_mul'
          ((ComputableInPolyTime.unary_pow dO).comp (hn.unary_add' (.const 1)))
        have harg :=
          ((((ComputableInPolyTime.const 2).unary_mul' hn).unary_add' (.const 1)).unary_add'
            hO).unary_add' (.const 1)
        exact ComputableInPolyTime.unary_max.comp
          (hO.prod ((ComputableInPolyTime.const cA).unary_mul'
            ((ComputableInPolyTime.unary_pow dA).comp harg)))
      let progA (p : ℕ × List Bool) : WordOracleComp DeviceOp (List Bool) := do
        prepareBits (BitString.padWord (L p.1) p.2)
        shiftProgram 0 (A.width (encUnary p.1).length (outW p.1))
          (A.program (encUnary p.1, outW p.1))
      have hprogA : IsOraclePPTOn (Operation := DeviceOp) (encPair encUnary encBits) encBits
          progA := by
        have hlam := ComputableInPolyTime.fst encUnary encBits
        have hw := ComputableInPolyTime.snd encUnary encBits
        have h1 : IsOraclePPTOn (Operation := DeviceOp) (encPair encUnary encBits) encUnit
            (fun p : ℕ × List Bool => prepareBits (BitString.padWord (L p.1) p.2)) :=
          isOraclePPTOn_prepareBits.preprocess (hpadWord_pt.comp ((hL_pt.comp hlam).prod hw))
        have h2 : IsOraclePPTOn (Operation := DeviceOp)
            (encPair (encPair encUnary encBits) encUnit) encBits
            (fun q : (ℕ × List Bool) × Unit =>
              shiftProgram 0 (A.width (encUnary q.1.1).length (outW q.1.1))
                (A.program (encUnary q.1.1, outW q.1.1))) := by
          have hl := hlam.comp (ComputableInPolyTime.fst (encPair encUnary encBits) encUnit)
          have hinp : ComputableInPolyTime
              (fun q : (ℕ × List Bool) × Unit => (encUnary q.1.1, outW q.1.1))
              (encPair (encPair encUnary encBits) encUnit) (encPair encBits encUnary) :=
            (ComputableInPolyTime.encoding_comp hl).prod (houtW_pt.comp hl)
          have hwid : ComputableInPolyTime
              (fun q : (ℕ × List Bool) × Unit => A.width (encUnary q.1.1).length (outW q.1.1))
              (encPair (encPair encUnary encBits) encUnit) encUnary :=
            A.polyTime_width.comp
              ((ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.encoding_comp hl)).prod
                (houtW_pt.comp hl))
          exact isOraclePPTOn_shiftProgram A.oraclePPT hinp (.const 0) hwid
        exact h1.bind_with h2
      obtain ⟨A', hA'⟩ := exists_classicalQPT_ofOraclePPTOn WA hWA_pt progA hprogA
      have hA'_eq (lam : ℕ) (w : List Bool) (hw : w.length ≤ L lam) :
          A'.evalBit (encPair encUnary encBits (lam, w)) =
          A.evalBit (encUnary lam)
            (QuantumState.basis
              (fun i : Fin (outW lam) => (BitString.padWord (L lam) w).getD i.val false)) := by
        have hlam_le : lam ≤ (encPair encUnary encBits (lam, w)).length := by
          simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
        have hout_le : outW lam ≤ cO * ((encPair encUnary encBits (lam, w)).length + 1) ^ dO := by
          have h1 := hpbO lam; simp only [encUnary_apply, List.length_replicate] at h1
          exact le_trans h1 (Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (by omega) dO))
        have hout_WA : outW lam ≤ WA (encPair encUnary encBits (lam, w)).length :=
          le_trans hout_le (le_max_left _ _)
        have hAw_le : A.width (encUnary lam).length (outW lam) ≤
            WA (encPair encUnary encBits (lam, w)).length := by
          have h1 := hpbA (lam, outW lam)
          simp only [length_encPair, encUnary_apply, List.length_replicate] at h1
          have hlen_u : (encUnary lam).length = lam := by simp [encUnary_apply]
          rw [hlen_u]
          exact le_trans (le_trans h1 (Nat.mul_le_mul_left cA
            (Nat.pow_le_pow_left (by omega) dA))) (le_max_right _ _)
        have hpad_len : (BitString.padWord (L lam) w).length = outW lam :=
          BitString.length_padWord hw
        have hpad_le : (BitString.padWord (L lam) w).length ≤
            WA (encPair encUnary encBits (lam, w)).length :=
          hpad_len ▸ hout_WA
        rw [ClassicalQPT.evalBit_eq, QuantumInputQPT.evalBit_eq, hA' (lam, w)]
        dsimp only [progA]
        rw [ProbOracleComp.runWith_bind, runWith_prepareBits_zeroDevice _ hpad_le, PMF.pure_bind]
        have hdev_eq : (QuantumState.ofBits (BitString.padWord (L lam) w)).toDevice hpad_le =
            (QuantumState.basis (fun i : Fin (outW lam) =>
              (BitString.padWord (L lam) w).getD i.val false)).toDevice hout_WA := by
          have hgen : ∀ {a b m : ℕ} (hab : a = b) (hb : b ≤ m) (ρ : QuantumState a),
              ρ.toDevice (hab ▸ hb) = (ρ.cast hab).toDevice hb := by
            intro a b m hab hb ρ; subst hab; rw [QuantumState.cast_rfl]
          rw [hgen hpad_len hout_WA _, ofBits_padWord_cast_eq_basis hw]
        rw [hdev_eq,
          runWith_shiftProgram_zero_quantumInput_eval A (encUnary lam) hout_WA hAw_le]
      have hbind0 (lam : ℕ) :
          ((g₀.eval (encUnary lam)).bind fun ρ => A.evalBit (encUnary lam) ρ) =
          (Q.d₀.eval (encUnary lam)).bind fun w => A'.evalBit (encPair encUnary encBits (lam,
            w)) := by
        have hcast :
            ((g₀.eval (encUnary lam)).bind fun ρ => A.evalBit (encUnary lam) ρ) =
            (((g₀.eval (encUnary lam)).map (QuantumState.cast (hgw₀ lam))).bind fun ρ =>
              A.evalBit (encUnary lam) ρ) := by
          rw [PMF.bind_map]
          congr 1; funext ρ
          have : ∀ {a b : ℕ} (hab : a = b) (σ : QuantumState a),
              A.evalBit (encUnary lam) (σ.cast hab) = A.evalBit (encUnary lam) σ := by
            intro a b hab σ; subst hab; rw [QuantumState.cast_rfl]
          exact (this (hgw₀ lam) ρ).symm
        rw [hcast, hg₀ lam, PMF.bind_map, PMF.bind_map]
        refine pmf_bind_congr_support _ _ _ fun w hw =>
          (hA'_eq lam w (hd0_len lam w hw)).symm
      have hbind1 (lam : ℕ) :
          ((g₁.eval (encUnary lam)).bind fun ρ => A.evalBit (encUnary lam) ρ) =
          (Q.d₁.eval (encUnary lam)).bind fun w => A'.evalBit (encPair encUnary encBits (lam,
            w)) := by
        have hcast :
            ((g₁.eval (encUnary lam)).bind fun ρ => A.evalBit (encUnary lam) ρ) =
            (((g₁.eval (encUnary lam)).map (QuantumState.cast (hgw₁ lam))).bind fun ρ =>
              A.evalBit (encUnary lam) ρ) := by
          rw [PMF.bind_map]
          congr 1; funext ρ
          have : ∀ {a b : ℕ} (hab : a = b) (σ : QuantumState a),
              A.evalBit (encUnary lam) (σ.cast hab) = A.evalBit (encUnary lam) σ := by
            intro a b hab σ; subst hab; rw [QuantumState.cast_rfl]
          exact (this (hgw₁ lam) ρ).symm
        rw [hcast, hg₁ lam, PMF.bind_map, PMF.bind_map]
        refine pmf_bind_congr_support _ _ _ fun w hw =>
          (hA'_eq lam w (hd1_len lam w hw)).symm
      simpa only [hbind0, hbind1] using Q.compInd A'
  }⟩

/-- Every quantumly-secure PRG (`QuantumPRG`) yields an `EFIDPair`. -/
noncomputable def QuantumPRG.toEFIDPair {outLen : ℕ → ℕ} (G : QuantumPRG outLen) : EFIDPair where
  d₀ lam := (fun s => G.G s) <$> BitString.sampleList lam
  d₁ lam := BitString.sampleList (outLen lam)
  ppt_d₀ := (ComputableInPolyTime.id' (encIn := encUnary)).sampleList.map G.polyTime_G
  ppt_d₁ := by
    have hout_pt : ComputableInPolyTime outLen encUnary encUnary := by
      have h0 : ComputableInPolyTime (fun lam => (G.G (List.replicate lam false)).length)
          encUnary encUnary :=
        ComputableInPolyTime.length_bits.comp
          (G.polyTime_G.comp (ComputableInPolyTime.bitsReplicate false))
      exact ComputableInPolyTime.of_enc_eq h0 fun lam => by
        rw [G.length_G, List.length_replicate]
    exact hout_pt.sampleList
  statFar := by
    classical
    refine ⟨Polynomial.C 1, 0, fun lam _ => ?_⟩
    let S : Finset (List Bool) :=
      (Finset.univ : Finset (BitString lam)).image (fun s => G.G (List.ofFn s))
    let D : List Bool → Bool := fun y => decide (y ∈ S)
    have h0 : (((ProbComp.eval ((fun s => G.G s) <$> BitString.sampleList lam)).map D)
        true).toReal = 1 := by
      rw [ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList, PMF.map_comp,
        PMF.map_comp]
      have hconst : ((D ∘ fun s => G.G s) ∘ List.ofFn) =
          Function.const (BitString lam) true := by
        funext s; simp only [Function.comp_apply, Function.const_apply, D, decide_eq_true_eq]
        exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
      rw [hconst, PMF.map_const, PMF.pure_apply_self, ENNReal.toReal_one]
    have h1 : (((ProbComp.eval (BitString.sampleList (outLen lam))).map D) true).toReal ≤
      1 / 2 := by
      rw [BitString.eval_sampleList, BitString.uniformList, PMF.map_comp, PMF.map_apply,
        tsum_fintype]
      have hsum : (∑ y : BitString (outLen lam),
          if true = D (List.ofFn y) then PMF.uniformOfFintype (BitString (outLen lam)) y else 0) =
          (((Finset.univ.filter fun y : BitString (outLen lam) =>
              List.ofFn y ∈ S).card : ℕ) : ENNReal) *
            ((2 ^ outLen lam : ℕ) : ENNReal)⁻¹ := by
        simp only [D, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, eq_comm (a := true), decide_eq_true_eq]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have heq_sum :
          (∑ b : Fin (outLen lam) → Bool,
            @ite ENNReal (true = (D ∘ List.ofFn) b) (Classical.propDecidable _)
              (PMF.uniformOfFintype (Fin (outLen lam) → Bool) b) 0) =
          (((Finset.univ.filter fun y : BitString (outLen lam) =>
              List.ofFn y ∈ S).card : ℕ) : ENNReal) *
            ((2 ^ outLen lam : ℕ) : ENNReal)⁻¹ := by
        refine (Finset.sum_congr rfl fun b _ => ?_).trans hsum
        by_cases hb : true = D (List.ofFn b) <;> simp [hb]
      rw [heq_sum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      have hcard_le : (Finset.univ.filter fun y : BitString (outLen lam) =>
          List.ofFn y ∈ S).card ≤ 2 ^ lam := by
        have hinj : Set.InjOn (List.ofFn (α := Bool) (n := outLen lam))
            (Finset.univ.filter fun y : BitString (outLen lam) => List.ofFn y ∈ S) := by
          intro a _ b _ h
          funext i
          have hget := congrArg (fun l => l[i.val]?) h
          simpa [List.getElem?_ofFn, i.isLt] using hget
        have hle1 : (Finset.univ.filter fun y : BitString (outLen lam) =>
            List.ofFn y ∈ S).card ≤ S.card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card fun w hw => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
            exact (Finset.mem_filter.mp hy).2
        have hle2 : S.card ≤ 2 ^ lam := by
          calc S.card ≤ (Finset.univ : Finset (BitString lam)).card := Finset.card_image_le
            _ = 2 ^ lam := by simp [Fintype.card_bool, Fintype.card_fin]
        exact le_trans hle1 hle2
      have hpow : 2 * (2 ^ lam : ℝ) ≤ (2 ^ outLen lam : ℝ) := by
        have hlt : lam + 1 ≤ outLen lam := G.stretch lam
        have hle : 2 ^ (lam + 1) ≤ 2 ^ outLen lam := Nat.pow_le_pow_right (by omega) hlt
        have : 2 * 2 ^ lam ≤ 2 ^ outLen lam := by simpa [pow_succ'] using hle
        exact_mod_cast this
      have hcardR : ((Finset.univ.filter fun y : BitString (outLen lam) =>
          List.ofFn y ∈ S).card : ℝ) ≤ (2 ^ lam : ℝ) := by exact_mod_cast hcard_le
      have hpos : (0 : ℝ) < (2 ^ outLen lam : ℝ) := by positivity
      rw [← div_eq_mul_inv]
      push_cast
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have habs := abs_sub_map_bool_le_statDist
      (ProbComp.eval ((fun s => G.G s) <$> BitString.sampleList lam))
      (ProbComp.eval (BitString.sampleList (outLen lam))) D
    have hpoly_val : 1 / ((((Polynomial.C 1).eval lam : ℕ) : ℝ) + 1) = 1 / 2 := by
      simp; norm_num
    rw [hpoly_val]
    linarith [(le_abs_self _).trans habs]
  compInd := fun A => by
    have h0 (lam : ℕ) :
        ((ProbComp.eval ((fun s => G.G s) <$> BitString.sampleList lam)).bind fun x =>
          A.evalBit (encPair encUnary encBits (lam, x))) =
        (BitString.uniformList lam).bind fun s =>
          A.evalBit (encPair encUnary encBits (lam, G.G s)) := by
      rw [ProbComp.eval_map, BitString.eval_sampleList, PMF.bind_map]
      rfl
    have h1 (lam : ℕ) :
        ((ProbComp.eval (BitString.sampleList (outLen lam))).bind fun x =>
          A.evalBit (encPair encUnary encBits (lam, x))) =
        (BitString.uniformList (outLen lam)).bind fun y =>
          A.evalBit (encPair encUnary encBits (lam, y)) := by
      rw [BitString.eval_sampleList]
    simpa only [h0, h1] using G.indistinguishable A

/-- `dropFrame` never increases bit-string length. -/
theorem length_dropFrame_le (w : List Bool) : (dropFrame w).length ≤ w.length := by
  suffices ∀ n (u : List Bool), u.length ≤ n → (dropFrame u).length ≤ u.length from
    this w.length w le_rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu)
    subst hu0; simp [dropFrame]
  | succ n ih =>
    intro u hu
    match u with
    | [] => simp [dropFrame]
    | false :: us => simp [dropFrame]
    | [true] => simp [dropFrame]
    | true :: _ :: us =>
      simp only [dropFrame, List.length_cons]
      have h := ih us (by simp only [List.length_cons] at hu; omega)
      omega

/-- Convenience builder for `QSKEIndCpaAdversary.HasPolyResource` when `A.q₂ = fun _ => 0`:
post-challenge bounds follow automatically from the pre-challenge bounds and the polynomial
resource bounds of `A.chooseChallenge`. -/
theorem QSKEIndCpaAdversary.hasPolyResource_of_q₂_zero {A : QSKEIndCpaAdversary} {isCls : Bool}
    (hq₂ : ∀ lam, A.q₂ lam = 0)
    (pMsg pCls pQ : Polynomial ℕ)
    (hpre : ∀ lam Lc Wq t, t ≤ A.q₁ lam → ∀ cls q,
      IndCpaReachPre isCls A.queryStep lam Lc Wq t cls q →
        cls.length ≤ pCls.eval (lam + Lc + Wq) ∧ q ≤ pQ.eval (lam + Lc + Wq) ∧
        (t < A.q₁ lam → ∀ (ρ : QuantumState q) out ρ',
          (out, ρ') ∈ (A.queryStep.eval cls ρ).support →
            (unframe out).length ≤ pMsg.eval lam))
    (hch : ∀ lam Lc Wq cls q, IndCpaReachPre isCls A.queryStep lam Lc Wq (A.q₁ lam) cls q →
      ∀ (ρ : QuantumState q) chOut ρc,
        (chOut, ρc) ∈ (A.chooseChallenge.eval cls ρ).support →
        (unframe chOut).length = (unframe (dropFrame chOut)).length →
        (unframe chOut).length ≤ pMsg.eval lam) :
    A.HasPolyResource isCls := by
  obtain ⟨cL, dL, hL⟩ := A.chooseChallenge.oraclePPT.length_le
  obtain ⟨cW, dW, hW⟩ := exists_poly_bound A.chooseChallenge.polyTime_outWidth
  let pBig : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 1 +
      Polynomial.C cL * (Polynomial.C 2 * pCls + Polynomial.C 1 + pQ + Polynomial.C 1) ^ dL
  let pQBig : Polynomial ℕ :=
    Polynomial.X + Polynomial.C cW *
      (Polynomial.C 2 * pCls + Polynomial.C 1 + pQ + Polynomial.C 1) ^ dW
  refine ⟨pMsg, pCls + pBig, pQ + pQBig, fun lam Lc Wq => ?_⟩
  have hpre' (t : ℕ) (ht : t ≤ A.q₁ lam) (cls : List Bool) (q : ℕ)
      (hr : IndCpaReachPre isCls A.queryStep lam Lc Wq t cls q) :
      cls.length ≤ (pCls + pBig).eval (lam + Lc + Wq) ∧
        q ≤ (pQ + pQBig).eval (lam + Lc + Wq) ∧
        (t < A.q₁ lam → ∀ (ρ : QuantumState q) out ρ',
          (out, ρ') ∈ (A.queryStep.eval cls ρ).support → (unframe out).length ≤ pMsg.eval lam) := by
    obtain ⟨hc, hq, hm⟩ := hpre lam Lc Wq t ht cls q hr
    exact ⟨by simp only [Polynomial.eval_add]; omega,
      by simp only [Polynomial.eval_add]; omega, hm⟩
  refine ⟨hpre', hch lam Lc Wq, fun t ht cls q hr => ?_⟩
  rw [hq₂ lam] at ht
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  cases hr with
  | @challenge cls0 q0 chOut ρ ρc hpre0 hch_mem heq ct wct hct =>
    obtain ⟨hc0, hq0, _⟩ := hpre lam Lc Wq (A.q₁ lam) le_rfl cls0 q0 hpre0
    have hchOut_len : chOut.length ≤
        cL * ((encPair encBits encUnary (cls0, q0)).length + 1) ^ dL := by
      rw [QuantumChannelQPT.eval_eq, PMF.mem_support_map_iff] at hch_mem
      obtain ⟨⟨out', dev'⟩, hmem', heq'⟩ := hch_mem
      have hout_eq : out' = chOut := congrArg Prod.fst heq'
      subst hout_eq
      exact hL (cls0, q0) _ (qHandler (A.chooseChallenge.width cls0.length q0))
        (ρ.toDevice (A.chooseChallenge.inWidth_le cls0.length q0)) dev' out' hmem'
    have hpair_le : (encPair encBits encUnary (cls0, q0)).length ≤
        2 * pCls.eval (lam + Lc + Wq) + 1 + pQ.eval (lam + Lc + Wq) := by
      rw [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
      dsimp only
      omega
    have hch_bound : chOut.length ≤
        cL * (2 * pCls.eval (lam + Lc + Wq) + 1 + pQ.eval (lam + Lc + Wq) + 1) ^ dL :=
      hchOut_len.trans (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (by omega) dL))
    have hdrop_le : (dropFrame (dropFrame chOut)).length ≤ chOut.length :=
      (length_dropFrame_le _).trans (length_dropFrame_le _)
    have hw_bound : A.chooseChallenge.outWidth cls0.length q0 ≤
        cW * (2 * pCls.eval (lam + Lc + Wq) + 1 + pQ.eval (lam + Lc + Wq) + 1) ^ dW := by
      have hw0 := hW (cls0.length, q0)
      simp only [length_encPair, encUnary_apply, List.length_replicate] at hw0
      exact hw0.trans (Nat.mul_le_mul_left cW (Nat.pow_le_pow_left (by omega) dW))
    refine ⟨?_, ?_, fun hlt => absurd hlt (by rw [hq₂ lam]; exact Nat.not_lt_zero 0)⟩
    · cases isCls
      · simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, pBig]
        omega
      · simp only [↓reduceIte, length_encPair, encBits_apply, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, pBig]
        simp only [↓reduceIte] at hct
        omega
    · cases isCls
      · simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, pQBig]
        simp only [Bool.false_eq_true, ↓reduceIte] at hct
        omega
      · simp only [↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, pQBig]
        omega

end Papers.arxiv_2506_19542
