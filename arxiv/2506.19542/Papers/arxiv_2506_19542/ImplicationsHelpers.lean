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

public import Papers.arxiv_2506_19542.MainTheorem
public import Papers.arxiv_2506_19542.PrimitiveReductions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind

/-!
# Shared Quantum-Scratch, `iidList`, and Bit-Encryption Helpers for Section 5

This module provides reusable quantum-register ancilla-scratch execution laws, stateful
`QuantumChannelQPT` reset laws, `iidList` list-product distribution lemmas, bit-by-bit obfuscation
encryption/decryption error union bounds, and single-input correctness bounds shared across
`ImplicationsQCCCSKE`, `ImplicationsQSKE`, and `ImplicationsPKE`.

## Main definitions

* `iidList`: `n`-element i.i.d. list distribution matching `(PMF.iid μ n).map List.ofFn`.
* `encObfBitList`, `decObfBitList`: bit-by-bit classical obfuscation encryption and decryption
  Markov kernels.

## Main results

* `runWith_shiftProgram_right_reset_bind`: disjoint ancilla-scratch execution law for shifted
  programs followed by suffix reset.
* `runWith_channel_reset_bind`: stateful `QuantumChannelQPT` execution law with suffix reset.
* `map_ofFn_iid_eq_iidList`, `iidList_add`, `mem_support_iidList_iff`: `iidList` API.
* `decObfBitList_err_le`, `single_eval_err_le_of_isCorrect`,
  `single_eval_err_le_of_isCorrect_quantum`: union and single-input correctness error bounds.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Quantum Cslib.Probability Cslib.Crypto
open Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

/-! ### Disjoint Ancilla-Scratch and Stateful-Channel Reset Laws -/

/-- Embedding `ρ : QuantumState q` on `[0, q)` inside `M` qubits (`q ≤ off`, `off + w ≤ M`)
factors as `productDevice` placing `zeroDevice w` at `[off, off + w)` and `ρ.embedPrefix` on the
remaining `M - w` wires. -/
theorem toDevice_eq_productDevice_right {q w off M : ℕ} (hq : q ≤ off) (h : off + w ≤ M)
    (ρ : QuantumState q) :
    ρ.toDevice (by omega : q ≤ M) =
      productDevice h (zeroDevice w) (ρ.embedPrefix (by omega : q ≤ M - w)) := by
  apply DeviceState.ext
  · ext p r
    rw [productDevice_density, QuantumState.toDevice_density, zeroDevice_density,
      QuantumState.embedPrefix_density, QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
    have hpre (x : Fin M → Bool) :
        (QuantumState.splitPrefix (by omega : q ≤ M - w) (splitBlock h x).2).1 =
          (QuantumState.splitPrefix (by omega : q ≤ M) x).1 := by
      funext i
      simp only [QuantumState.splitPrefix_apply,
        splitBlock_apply]
      have hlt : i.val < off := lt_of_lt_of_le i.isLt hq
      simp only [Fin.val_castLE, hlt, ↓reduceIte]
      exact congrArg x (Fin.ext rfl)
    have hziff (x : Fin M → Bool) :
        (QuantumState.splitPrefix (by omega : q ≤ M) x).2 = (fun _ => false) ↔
          (splitBlock h x).1 = (fun _ => false) ∧
            (QuantumState.splitPrefix (by omega : q ≤ M - w) (splitBlock h x).2).2 =
              (fun _ => false) := by
      constructor
      · intro hx
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · have := congrFun hx ⟨off + i.val - q, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
            show q + (off + i.val - q) = off + i.val by omega] using this
        · simp only [QuantumState.splitPrefix_apply, splitBlock_apply]
          by_cases hlt : q + i.val < off
          · simp only [hlt, ↓reduceIte]
            exact congrFun hx ⟨i.val, by omega⟩
          · simp only [hlt, ↓reduceIte]
            have := congrFun hx ⟨i.val + w, by omega⟩
            simpa [QuantumState.splitPrefix_apply,
              show q + (i.val + w) = q + i.val + w by omega] using this
      · rintro ⟨h1, h2⟩
        funext i
        by_cases hlt1 : q + i.val < off
        · have := congrFun h2 ⟨i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply, hlt1] using this
        · by_cases hlt2 : q + i.val < off + w
          · have := congrFun h1 ⟨q + i.val - off, by omega⟩
            simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
              show off + (q + i.val - off) = q + i.val by omega] using this
          · have := congrFun h2 ⟨i.val - w, by omega⟩
            have hn : ¬ (q + (i.val - w) < off) := by omega
            simpa [QuantumState.splitPrefix_apply, splitBlock_apply, hn,
              show q + (i.val - w) + w = q + i.val by omega] using this
    rw [hpre p.1, hpre r.1]
    by_cases hp : (QuantumState.splitPrefix (by omega : q ≤ M) p.1).2 = fun _ => false <;>
      by_cases hr : (QuantumState.splitPrefix (by omega : q ≤ M) r.1).2 = fun _ => false
    · have hp' := (hziff p.1).mp hp; have hr' := (hziff r.1).mp hr
      simp [hp, hr, hp'.1, hp'.2, hr'.1, hr'.2]
    · have hr' := mt (hziff r.1).mpr hr
      by_cases h1 : (splitBlock h r.1).1 = fun _ => false
      · have h2 : (QuantumState.splitPrefix (by omega : q ≤ M - w) (splitBlock h r.1).2).2 ≠
            fun _ => false := fun h2 => hr' ⟨h1, h2⟩
        simp [hp, hr, h2]
      · simp [hp, hr, h1]
    · have hp' := mt (hziff p.1).mpr hp
      by_cases h1 : (splitBlock h p.1).1 = fun _ => false
      · have h2 : (QuantumState.splitPrefix (by omega : q ≤ M - w) (splitBlock h p.1).2).2 ≠
            fun _ => false := fun h2 => hp' ⟨h1, h2⟩
        simp [hp, hr, h2]
      · simp [hp, hr, h1]
    · have hp' := mt (hziff p.1).mpr hp
      by_cases h1 : (splitBlock h p.1).1 = fun _ => false
      · have h2 : (QuantumState.splitPrefix (by omega : q ≤ M - w) (splitBlock h p.1).2).2 ≠
            fun _ => false := fun h2 => hp' ⟨h1, h2⟩
        simp [hp, hr, h2]
      · simp [hp, hr, h1]
  · exact Subsingleton.elim _ _

/-- Tracing out `[off, M)` after placing any `DeviceState w` at `[off, off + w)` alongside
`ρ.embedPrefix` (with `q ≤ off` and `off + w ≤ M`) recovers `ρ.embedPrefix (q ≤ off)`. -/
theorem traceSuffix_productDevice_right {q w off M : ℕ} (hq : q ≤ off) (h : off + w ≤ M)
    (s : DeviceState w Unit Unit) (ρ : QuantumState q) :
    (deviceToQuantumState (productDevice h s (ρ.embedPrefix (by omega : q ≤ M - w)))).traceSuffix
      (by omega : off ≤ M) = ρ.embedPrefix hq := by
  ext u v
  rw [QuantumState.traceSuffix_density, QuantumState.embedPrefix_density, partialTraceRight_apply]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, deviceToQuantumState_density, productDevice_density,
    QuantumState.embedPrefix_density, QuantumState.zero_density, pureState_apply, ket_apply]
  let eZ : (Fin (M - off) → Bool) ≃ (Fin w → Bool) × (Fin (M - off - w) → Bool) :=
    { toFun := fun z => (fun a => z ⟨a.val, by omega⟩, fun b => z ⟨w + b.val, by omega⟩)
      invFun := fun ab i =>
        if hi : i.val < w then ab.1 ⟨i.val, hi⟩ else ab.2 ⟨i.val - w, by omega⟩
      left_inv := fun z => by
        funext i
        by_cases hi : i.val < w
        · simp [hi]
        · simp only [hi, ↓reduceDIte]; exact congrArg z (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => by simp [i.isLt]) (funext fun i => ?_)
        have hnot : ¬ (w + i.val < w) := by omega
        simp only [hnot, ↓reduceDIte]; exact congrArg b (Fin.ext (by dsimp; omega)) }
  rw [← Equiv.sum_comp eZ.symm, Fintype.sum_prod_type]
  have h1 (x : Fin off → Bool) (a : Fin w → Bool) (b : Fin (M - off - w) → Bool) :
      (splitBlock h ((QuantumState.splitPrefix (by omega : off ≤ M)).symm (x, eZ.symm (a, b)))).1 =
        a := by
    funext i
    simp only [splitBlock_apply,
      QuantumState.splitPrefix_symm_apply, Equiv.coe_fn_symm_mk, eZ]
    have hn : ¬ (off + i.val < off) := by omega
    simp [hn, i.isLt]
  have h2_1 (x : Fin off → Bool) (a : Fin w → Bool) (b : Fin (M - off - w) → Bool) :
      (QuantumState.splitPrefix (by omega : q ≤ M - w)
        (splitBlock h ((QuantumState.splitPrefix (by omega : off ≤ M)).symm
          (x, eZ.symm (a, b)))).2).1 = (QuantumState.splitPrefix hq x).1 := by
    funext i
    simp only [splitBlock_apply, QuantumState.splitPrefix_apply,
      QuantumState.splitPrefix_symm_apply]
    have hlt : i.val < off := lt_of_lt_of_le i.isLt hq
    simp only [Fin.val_castLE, hlt, ↓reduceIte, ↓reduceDIte]
    exact congrArg x (Fin.ext rfl)
  have h2_2 (x : Fin off → Bool) (a : Fin w → Bool) (b : Fin (M - off - w) → Bool) :
      (QuantumState.splitPrefix (by omega : q ≤ M - w)
        (splitBlock h ((QuantumState.splitPrefix (by omega : off ≤ M)).symm
          (x, eZ.symm (a, b)))).2).2 = (fun _ => false) ↔
      (QuantumState.splitPrefix hq x).2 = (fun _ => false) ∧ b = (fun _ => false) := by
    constructor
    · intro hx
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · have := congrFun hx ⟨i.val, by omega⟩
        have hlt : q + i.val < off := by omega
        simpa [splitBlock_apply, splitBlock_symm_apply, QuantumState.splitPrefix_apply,
          QuantumState.splitPrefix_symm_apply, hlt] using this
      · have := congrFun hx ⟨off - q + i.val, by omega⟩
        have hn1 : ¬ (q + (off - q + i.val) < off) := by omega
        have hn2 : ¬ (q + (off - q + i.val) + w < off) := by omega
        have hn3 : ¬ (q + (off - q + i.val) + w - off < w) := by omega
        simp only [splitBlock_apply, QuantumState.splitPrefix_apply,
          QuantumState.splitPrefix_symm_apply, Equiv.coe_fn_symm_mk,
          hn1, hn2, hn3, ↓reduceIte, ↓reduceDIte, eZ] at this
        simpa [show q + (off - q + i.val) + w - off - w = i.val by omega] using this
    · rintro ⟨hx, hb⟩
      funext i
      simp only [splitBlock_apply, QuantumState.splitPrefix_apply,
        QuantumState.splitPrefix_symm_apply, Equiv.coe_fn_symm_mk, eZ]
      by_cases hlt : q + i.val < off
      · simp only [hlt, ↓reduceIte, ↓reduceDIte]
        exact congrFun hx ⟨i.val, by omega⟩
      · have hn2 : ¬ (q + i.val + w < off) := by omega
        have hn3 : ¬ (q + i.val + w - off < w) := by omega
        simp only [hlt, hn2, hn3, ↓reduceIte, ↓reduceDIte]
        exact congrFun hb ⟨q + i.val + w - off - w, by omega⟩
  have htr_s : (∑ a : Fin w → Bool, s.density (a, ()) (a, ())) = 1 := by
    simpa [Matrix.trace, Matrix.diag, deviceToQuantumState_density] using
      (deviceToQuantumState s).isDensityMatrix.trace_eq_one
  have hsum_b (a : Fin w → Bool) :
      (∑ b : Fin (M - off - w) → Bool,
        s.density (a, ()) (a, ()) *
          (ρ.density (QuantumState.splitPrefix hq u).1 (QuantumState.splitPrefix hq v).1 *
            ((if (QuantumState.splitPrefix hq u).2 = (fun _ => false) ∧ b = (fun _ => false)
              then (1 : ℂ) else 0) *
             star (if (QuantumState.splitPrefix hq v).2 = (fun _ => false) ∧ b = (fun _ => false)
              then (1 : ℂ) else 0)))) =
      s.density (a, ()) (a, ()) *
        (ρ.density (QuantumState.splitPrefix hq u).1 (QuantumState.splitPrefix hq v).1 *
          ((if (QuantumState.splitPrefix hq u).2 = (fun _ => false) then (1 : ℂ) else 0) *
           star (if (QuantumState.splitPrefix hq v).2 =
             (fun _ => false) then (1 : ℂ) else 0))) := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro b _ hb; simp [hb]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp only [h1, h2_1, h2_2]
  simp_rw [hsum_b, ← Finset.sum_mul, htr_s, one_mul]

/-- Executing a shifted program `P` on disjoint scratch wires `[off, off + w)` followed by
`resetRange off (M - off)` and continuation `cont` leaves the prefix state `ρ` on `[0, q)`
(`q ≤ off`) untouched and samples `a` independently from `P` on `zeroDevice w`. -/
theorem runWith_shiftProgram_right_reset_bind {β γ : Type} {q w off M : ℕ}
    (hq : q ≤ off) (h : off + w ≤ M)
    (P : WordOracleComp DeviceOp β) (cont : β → WordOracleComp DeviceOp γ)
    (ρ : QuantumState q) :
    (ProbOracleComp.runWith (qHandler M)
      (do let a ← shiftProgram off w P; resetRange off (M - off); cont a)
      (ρ.toDevice (by omega))).map Prod.fst =
    ((ProbOracleComp.runWith (qHandler w) P (zeroDevice w)).map Prod.fst).bind fun a =>
      (ProbOracleComp.runWith (qHandler M) (cont a) (ρ.toDevice (by omega))).map Prod.fst := by
  conv_lhs => rw [toDevice_eq_productDevice_right hq h]
  rw [ProbOracleComp.runWith_bind, runWith_shiftProgram_product h, PMF.map_bind, PMF.bind_map,
    PMF.bind_map]
  congr 1; funext ⟨a, s⟩
  dsimp only [Function.comp_apply]
  rw [runWith_resetRange_suffix_bind (by omega : off ≤ M) (cont a),
    traceSuffix_productDevice_right hq h s ρ]
  have hdev : (ρ.embedPrefix hq).toDevice (by omega : off ≤ M) = ρ.toDevice (by omega : q ≤ M) := by
    apply DeviceState.ext
    · ext p r
      rw [QuantumState.toDevice_density, QuantumState.toDevice_density,
        QuantumState.embedPrefix_density, QuantumState.embedPrefix_density,
        QuantumState.embedPrefix_density]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
      have h1 (x : Fin M → Bool) :
          (QuantumState.splitPrefix hq (QuantumState.splitPrefix (by omega : off ≤ M) x).1).1 =
            (QuantumState.splitPrefix (by omega : q ≤ M) x).1 := by
        funext i; simp [QuantumState.splitPrefix_apply]
      have h2 (x : Fin M → Bool) :
          (QuantumState.splitPrefix (by omega : q ≤ M) x).2 = (fun _ => false) ↔
            (QuantumState.splitPrefix hq (QuantumState.splitPrefix (by omega : off ≤ M) x).1).2 =
              (fun _ => false) ∧
            (QuantumState.splitPrefix (by omega : off ≤ M) x).2 = (fun _ => false) := by
        constructor
        · intro hx
          refine ⟨funext fun i => ?_, funext fun i => ?_⟩
          · exact congrFun hx ⟨i.val, by omega⟩
          · have := congrFun hx ⟨off - q + i.val, by omega⟩
            simpa [QuantumState.splitPrefix_apply,
              show q + (off - q + i.val) = off + i.val by omega]
              using this
        · rintro ⟨ha, hb⟩
          funext i
          by_cases hlt : q + i.val < off
          · exact congrFun ha ⟨i.val, by omega⟩
          · have := congrFun hb ⟨q + i.val - off, by omega⟩
            simpa [QuantumState.splitPrefix_apply,
              show off + (q + i.val - off) = q + i.val by omega]
              using this
      rw [h1 p.1, h1 r.1]
      by_cases hp : (QuantumState.splitPrefix (by omega : q ≤ M) p.1).2 = fun _ => false <;>
        by_cases hr : (QuantumState.splitPrefix (by omega : q ≤ M) r.1).2 = fun _ => false
      · have hp' := (h2 p.1).mp hp; have hr' := (h2 r.1).mp hr
        simp [hp, hr, hp'.1, hp'.2, hr'.1, hr'.2]
      · have hr' := mt (h2 r.1).mpr hr
        by_cases ha : (QuantumState.splitPrefix hq
            (QuantumState.splitPrefix (by omega : off ≤ M) r.1).1).2 = fun _ => false
        · have hb : (QuantumState.splitPrefix (by omega : off ≤ M) r.1).2 ≠ fun _ => false :=
            fun hb => hr' ⟨ha, hb⟩
          simp [hp, hr, hb]
        · simp [hp, hr, ha]
      · have hp' := mt (h2 p.1).mpr hp
        by_cases ha : (QuantumState.splitPrefix hq
            (QuantumState.splitPrefix (by omega : off ≤ M) p.1).1).2 = fun _ => false
        · have hb : (QuantumState.splitPrefix (by omega : off ≤ M) p.1).2 ≠ fun _ => false :=
            fun hb => hp' ⟨ha, hb⟩
          simp [hp, hr, hb]
        · simp [hp, hr, ha]
      · have hp' := mt (h2 p.1).mpr hp
        by_cases ha : (QuantumState.splitPrefix hq
            (QuantumState.splitPrefix (by omega : off ≤ M) p.1).1).2 = fun _ => false
        · have hb : (QuantumState.splitPrefix (by omega : off ≤ M) p.1).2 ≠ fun _ => false :=
            fun hb => hp' ⟨ha, hb⟩
          simp [hp, hr, hb]
        · simp [hp, hr, ha]
    · exact Subsingleton.elim _ _
  rw [hdev]

/-- Executing a `QuantumChannelQPT` `C` at offset `0` inside `M` qubits (`C.width |cls| q ≤ M`)
followed by suffix reset `resetRange (C.outWidth |cls| q) (M - C.outWidth |cls| q)` and
continuation `cont` matches `C.eval cls ρ` followed by `cont` on `ρ'.toDevice`. -/
theorem runWith_channel_reset_bind {γ : Type} {q M : ℕ}
    (C : QuantumChannelQPT) (cls : List Bool) (hw : C.width cls.length q ≤ M)
    (cont : List Bool → WordOracleComp DeviceOp γ) (ρ : QuantumState q) :
    (ProbOracleComp.runWith (qHandler M)
      (do let out ← shiftProgram 0 (C.width cls.length q) (C.program (cls, q))
          resetRange (C.outWidth cls.length q) (M - C.outWidth cls.length q)
          cont out)
      (ρ.toDevice (le_trans (C.inWidth_le cls.length q) hw))).map Prod.fst =
    (C.eval cls ρ).bind fun ⟨out, ρ'⟩ =>
      (ProbOracleComp.runWith (qHandler M) (cont out)
        (ρ'.toDevice (le_trans (C.outWidth_le cls.length q) hw))).map Prod.fst := by
  have h0w : 0 + C.width cls.length q ≤ M := by simpa using hw
  rw [toDevice_eq_productDevice_zero_aux (C.inWidth_le cls.length q) hw,
    ProbOracleComp.runWith_bind, runWith_shiftProgram_product (off := 0) h0w,
    PMF.map_bind, PMF.bind_map, QuantumChannelQPT.eval_eq, PMF.bind_map]
  congr 1; funext ⟨out, s⟩
  dsimp only [Function.comp_apply]
  rw [runWith_resetRange_suffix_bind (le_trans (C.outWidth_le cls.length q) hw) (cont out),
    traceSuffix_productDevice_zero (C.outWidth_le cls.length q) hw s]

/-! ### `iidList` and Framing Utilities -/

/-- `n`-element i.i.d. list distribution sampled from `μ : PMF α`. -/
@[expose] noncomputable def iidList {α : Type*} (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n + 1 => μ.bind fun a => (iidList μ n).map (a :: ·)

/-- Base equation for `iidList` at length `0`. -/
theorem iidList_zero {α : Type*} (μ : PMF α) : iidList μ 0 = PMF.pure [] := rfl

/-- Recursive step equation for `iidList` at length `n + 1`. -/
theorem iidList_succ {α : Type*} (μ : PMF α) (n : ℕ) :
    iidList μ (n + 1) = μ.bind fun a => (iidList μ n).map (a :: ·) := rfl

/-- `(PMF.iid μ n).map List.ofFn` equals `iidList μ n`. -/
theorem map_ofFn_iid_eq_iidList {α : Type*} (μ : PMF α) (n : ℕ) :
    (PMF.iid μ n).map List.ofFn = iidList μ n := by
  induction n with
  | zero =>
    change (PMF.pure Fin.elim0).map List.ofFn = PMF.pure []
    rw [pmf_map_pure]; simp
  | succ n ih =>
    change ((μ.bind fun a => (PMF.iid μ n).map (Fin.cons a)).map List.ofFn) = iidList μ (n + 1)
    rw [PMF.map_bind, iidList]
    congr 1; funext a
    rw [← ih, PMF.map_comp, PMF.map_comp]
    congr 1; funext v
    simp [List.ofFn_succ]

/-- `iidList μ (a + b)` factors into independent `iidList μ a` and `iidList μ b` joined by `++`. -/
theorem iidList_add {α : Type*} (μ : PMF α) (a b : ℕ) :
    iidList μ (a + b) = (iidList μ a).bind fun l₁ => (iidList μ b).map fun l₂ => l₁ ++ l₂ := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, iidList, PMF.pure_bind, List.nil_append]
    exact (PMF.map_id _).symm
  | succ a ih =>
    rw [Nat.succ_add, iidList, ih]
    simp only [iidList, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
      List.cons_append]

/-- Every list in the support of `iidList μ n` has length `n` and all elements in `μ.support`. -/
theorem mem_support_iidList_iff {α : Type*} (μ : PMF α) (n : ℕ) (l : List α) :
    l ∈ (iidList μ n).support ↔ l.length = n ∧ ∀ a ∈ l, a ∈ μ.support := by
  induction n generalizing l with
  | zero =>
    simp only [iidList, PMF.mem_support_pure_iff, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩
    · rintro ⟨h, _⟩; exact h
  | succ n ih =>
    simp only [iidList, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    constructor
    · rintro ⟨a, ha, l', hl', rfl⟩
      obtain ⟨hlen, hall⟩ := (ih l').mp hl'
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hall x hx'
    · rintro ⟨hlen, hall⟩
      cases l with
      | nil => simp at hlen
      | cons a l' =>
        refine ⟨a, hall a (by simp), l', ?_, rfl⟩
        exact (ih l').mpr ⟨by simpa using hlen, fun x hx => hall x (by simp [hx])⟩

/-- `unframe` of `encList encBits (w :: ws)` recovers `w`. -/
theorem unframe_encList_cons (w : List Bool) (ws : List (List Bool)) :
    unframe (encList encBits (w :: ws)) = w := by
  rw [encList_cons]
  exact unframe_encPair_encBits encBits w (encList encBits ws)

/-- `dropFrame` of `encList encBits (w :: ws)` recovers `encList encBits ws`. -/
theorem dropFrame_encList_cons (w : List Bool) (ws : List (List Bool)) :
    dropFrame (encList encBits (w :: ws)) = encList encBits ws := by
  rw [encList_cons]
  exact dropFrame_encPair encBits encBits w (encList encBits ws)

/-- `Polynomial.eval` on `ℕ` is monotone. -/
theorem natPoly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-! ### Bit-by-Bit Obfuscation Encryption, Decryption, and Error Bounds -/

/-- Bit-by-bit obfuscation encryption distribution using `μ₁` for `true` and `μ₀` for `false`. -/
@[expose] noncomputable def encObfBitList (μ₁ μ₀ : PMF (List Bool)) :
    List Bool → PMF (List (List Bool))
  | [] => PMF.pure []
  | b :: bs =>
    (if b then μ₁ else μ₀).bind fun obf =>
      (encObfBitList μ₁ μ₀ bs).map fun rest => obf :: rest

/-- Base equation for `encObfBitList` on the empty list. -/
theorem encObfBitList_nil (μ₁ μ₀ : PMF (List Bool)) :
    encObfBitList μ₁ μ₀ [] = PMF.pure [] := rfl

/-- Recursive step equation for `encObfBitList` on `b :: bs`. -/
theorem encObfBitList_cons (μ₁ μ₀ : PMF (List Bool)) (b : Bool) (bs : List Bool) :
    encObfBitList μ₁ μ₀ (b :: bs) =
      (if b then μ₁ else μ₀).bind fun obf =>
        (encObfBitList μ₁ μ₀ bs).map fun rest => obf :: rest := rfl

/-- `encObfBitList` distributes over list concatenation. -/
theorem encObfBitList_append (μ₁ μ₀ : PMF (List Bool)) (l₁ l₂ : List Bool) :
    encObfBitList μ₁ μ₀ (l₁ ++ l₂) =
      (encObfBitList μ₁ μ₀ l₁).bind fun c₁ =>
        (encObfBitList μ₁ μ₀ l₂).map fun c₂ => c₁ ++ c₂ := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, encObfBitList, PMF.pure_bind]
    exact (PMF.map_id _).symm
  | cons b bs ih =>
    simp only [List.cons_append, encObfBitList, ih, PMF.map_bind, PMF.bind_bind, PMF.bind_map]
    congr 1; funext obf
    simp only [PMF.map_comp, Function.comp_def, List.cons_append]

/-- When `μ₁ = μ₀`, `encObfBitList μ₀ μ₀ msg` equals `iidList μ₀ msg.length`. -/
theorem encObfBitList_same (μ₀ : PMF (List Bool)) (msg : List Bool) :
    encObfBitList μ₀ μ₀ msg = iidList μ₀ msg.length := by
  induction msg with
  | nil => rfl
  | cons b bs ih =>
    simp only [encObfBitList, ite_self, List.length_cons, iidList, ih]

/-- Every list in the support of `encObfBitList μ₁ μ₀ msg` has length `msg.length` and every
entry lies in `μ₁.support ∪ μ₀.support`. -/
theorem mem_support_encObfBitList {μ₁ μ₀ : PMF (List Bool)} {msg : List Bool}
    {obfs : List (List Bool)} (h : obfs ∈ (encObfBitList μ₁ μ₀ msg).support) :
    obfs.length = msg.length ∧ ∀ o ∈ obfs, o ∈ μ₁.support ∨ o ∈ μ₀.support := by
  induction msg generalizing obfs with
  | nil =>
    rw [encObfBitList, PMF.mem_support_pure_iff] at h
    subst h
    exact ⟨rfl, fun _ hm => by cases hm⟩
  | cons b bs ih =>
    rw [encObfBitList, PMF.mem_support_bind_iff] at h
    obtain ⟨o, ho, hrest⟩ := h
    rw [PMF.mem_support_map_iff] at hrest
    obtain ⟨rest, hrest, rfl⟩ := hrest
    obtain ⟨hlen, hall⟩ := ih hrest
    refine ⟨by simp [hlen], fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at ho; exact Or.inr ho
      · simp only [↓reduceIte] at ho; exact Or.inl ho
    · exact hall u hu'

/-- Bit-by-bit obfuscation decryption distribution evaluating each obfuscated circuit on `k`. -/
@[expose] noncomputable def decObfBitList {X Y : Mode} (O : ClassicalEncObf X Y)
    (k : List Bool) : List (List Bool) → PMF (List Bool)
  | [] => PMF.pure []
  | obf :: rest =>
    (O.evalBit obf k).bind fun b =>
      (decObfBitList O k rest).map fun bs => b :: bs

/-- Base equation for `decObfBitList` on the empty list. -/
theorem decObfBitList_nil {X Y : Mode} (O : ClassicalEncObf X Y) (k : List Bool) :
    decObfBitList O k [] = PMF.pure [] := rfl

/-- Recursive step equation for `decObfBitList` on `obf :: rest`. -/
theorem decObfBitList_cons {X Y : Mode} (O : ClassicalEncObf X Y) (k obf : List Bool)
    (rest : List (List Bool)) :
    decObfBitList O k (obf :: rest) =
      (O.evalBit obf k).bind fun b => (decObfBitList O k rest).map fun bs => b :: bs := rfl

/-- Union bound on decryption error across bit-by-bit obfuscation encryption/decryption. -/
theorem decObfBitList_err_le {X Y : Mode} (O : ClassicalEncObf X Y)
    (μ₁ μ₀ : PMF (List Bool)) (k : List Bool) (msg : List Bool) :
    (((encObfBitList μ₁ μ₀ msg).bind fun obfs =>
      (decObfBitList O k obfs).map fun msg' => decide (msg' ≠ msg)) true).toReal ≤
      ∑ i : Fin msg.length,
        ((((if msg[i] then μ₁ else μ₀).bind fun obf =>
          (O.evalBit obf k).map fun b' => decide (b' ≠ msg[i])) true).toReal) := by
  induction msg with
  | nil =>
    simp [encObfBitList, decObfBitList, PMF.pure_bind]
  | cons b bs ih =>
    have hsum_cons :
        (∑ i : Fin (b :: bs).length,
          (((if (b :: bs)[i] then μ₁ else μ₀).bind fun obf =>
            (O.evalBit obf k).map fun b' => decide (b' ≠ (b :: bs)[i])) true).toReal) =
        (((if b then μ₁ else μ₀).bind fun obf =>
          (O.evalBit obf k).map fun b' => decide (b' ≠ b)) true).toReal +
        ∑ i : Fin bs.length,
          (((if bs[i] then μ₁ else μ₀).bind fun obf =>
            (O.evalBit obf k).map fun b' => decide (b' ≠ bs[i])) true).toReal :=
      Fin.sum_univ_succ (n := bs.length) _
    rw [hsum_cons]
    simp only [encObfBitList, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hsplit (o : List Bool) (os : List (List Bool)) :
        (((decObfBitList O k (o :: os)).map fun msg' => decide (msg' ≠ b :: bs)) true).toReal ≤
          (((O.evalBit o k).map fun b' => decide (b' ≠ b)) true).toReal +
          (((decObfBitList O k os).map fun bs' => decide (bs' ≠ bs)) true).toReal := by
      simp only [decObfBitList, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [PMF.bind_apply, tsum_bool]
      have h1 : ∀ b' : Bool,
          (O.evalBit o k b' * ((decObfBitList O k os).map
            (fun bs' => decide (b' :: bs' ≠ b :: bs))) true) ≤
          (if b' ≠ b then O.evalBit o k b' else
            ((decObfBitList O k os).map fun bs' => decide (bs' ≠ bs)) true) := by
        intro b'
        by_cases hbb : b' = b
        · subst hbb
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.cons.injEq, true_and]
          exact mul_le_of_le_one_left zero_le (PMF.coe_le_one _ _)
        · simp only [ne_eq, hbb, not_false_eq_true, ↓reduceIte]
          exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
      have htrue_eq : (((O.evalBit o k).map fun b' => decide (b' ≠ b)) true) =
          O.evalBit o k (!b) := by
        rw [PMF.map_apply, tsum_bool]; cases b <;> simp
      have hle_enn :
          O.evalBit o k false * ((decObfBitList O k os).map
              (fun bs' => decide (false :: bs' ≠ b :: bs))) true +
            O.evalBit o k true * ((decObfBitList O k os).map
              (fun bs' => decide (true :: bs' ≠ b :: bs))) true ≤
          (((O.evalBit o k).map fun b' => decide (b' ≠ b)) true) +
            (((decObfBitList O k os).map fun bs' => decide (bs' ≠ bs)) true) := by
        rw [htrue_eq]
        have hf := h1 false; have ht := h1 true
        cases b
        · simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.not_false] at hf ht ⊢
          exact (add_le_add hf ht).trans_eq (add_comm _ _)
        · simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, not_true_eq_false,
            Bool.not_true] at hf ht ⊢
          exact add_le_add hf ht
      have hne1 : (((O.evalBit o k).map fun b' => decide (b' ≠ b)) true) ≠ ⊤ :=
        PMF.apply_ne_top _ _
      have hne2 : (((decObfBitList O k os).map fun bs' => decide (bs' ≠ bs)) true) ≠ ⊤ :=
        PMF.apply_ne_top _ _
      calc _ ≤ ((((O.evalBit o k).map fun b' => decide (b' ≠ b)) true) +
                (((decObfBitList O k os).map fun bs' => decide (bs' ≠ bs)) true)).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hle_enn
        _ = _ := ENNReal.toReal_add hne1 hne2
    set μb := if b then μ₁ else μ₀
    have hstep_enn :
        ((μb.bind fun o => (encObfBitList μ₁ μ₀ bs).bind fun os =>
          (decObfBitList O k (o :: os)).map fun msg' => decide (msg' ≠ b :: bs)) true) ≤
        ((μb.bind fun o => (O.evalBit o k).map fun b' => decide (b' ≠ b)) true) +
        (((encObfBitList μ₁ μ₀ bs).bind fun os =>
          (decObfBitList O k os).map fun bs' => decide (bs' ≠ bs)) true) := by
      have hinner (o : List Bool) :
          (((encObfBitList μ₁ μ₀ bs).bind fun os =>
            (decObfBitList O k (o :: os)).map fun msg' => decide (msg' ≠ b :: bs)) true) ≤
          (((O.evalBit o k).map fun b' => decide (b' ≠ b)) true) +
          (((encObfBitList μ₁ μ₀ bs).bind fun os =>
            (decObfBitList O k os).map fun bs' => decide (bs' ≠ bs)) true) := by
        rw [PMF.bind_apply, PMF.bind_apply]
        have hconst : (((O.evalBit o k).map fun b' => decide (b' ≠ b)) true) =
            ∑' os, encObfBitList μ₁ μ₀ bs os *
              (((O.evalBit o k).map fun b' => decide (b' ≠ b)) true) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [hconst, ← tsum_add]
        refine tsum_le_tsum fun os => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hne_l : (((decObfBitList O k (o :: os)).map
            fun msg' => decide (msg' ≠ b :: bs)) true) ≠ ⊤ := PMF.apply_ne_top _ _
        have hne_r : (((O.evalBit o k).map fun b' => decide (b' ≠ b)) true) +
            (((decObfBitList O k os).map fun bs' => decide (bs' ≠ bs)) true) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩
        rw [← ENNReal.toReal_le_toReal hne_l hne_r,
          ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
        exact hsplit o os
      rw [PMF.bind_apply, PMF.bind_apply]
      have hconst : (((encObfBitList μ₁ μ₀ bs).bind fun os =>
            (decObfBitList O k os).map fun bs' => decide (bs' ≠ bs)) true) =
          ∑' o, μb o * (((encObfBitList μ₁ μ₀ bs).bind fun os =>
            (decObfBitList O k os).map fun bs' => decide (bs' ≠ bs)) true) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [hconst, ← tsum_add]
      refine tsum_le_tsum fun o => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hinner o) zero_le
    have hne1 : ((μb.bind fun o => (O.evalBit o k).map fun b' => decide (b' ≠ b)) true) ≠ ⊤ :=
      PMF.apply_ne_top _ _
    have hne2 : (((encObfBitList μ₁ μ₀ bs).bind fun os =>
        (decObfBitList O k os).map fun bs' => decide (bs' ≠ bs)) true) ≠ ⊤ :=
      PMF.apply_ne_top _ _
    have hstep_r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hstep_enn
    rw [ENNReal.toReal_add hne1 hne2] at hstep_r
    linarith

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((μ.toOuterMeasure.mono (Set.subset_univ S)).trans_eq (by
      change μ.toOuterMeasure Set.univ = 1
      rw [PMF.toOuterMeasure_apply]; simp [PMF.tsum_coe]))

/-- Generic Markov/complement bound: if `μ` puts mass `≥ 1 - ε` on `Good` and every `a ∈ Good`
produces `target` with probability `≥ 1 - ε`, then the overall error probability is `≤ 2 * ε`. -/
theorem eval_err_le_two_mul_of_good {α : Type*} (μ : PMF α) (evalF : α → PMF Bool)
    (target : Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hgood : 1 - ε ≤ (μ.toOuterMeasure { a | 1 - ε ≤ (evalF a target).toReal }).toReal) :
    ((μ.bind fun a => (evalF a).map fun b' => decide (b' ≠ target)) true).toReal ≤ 2 * ε := by
  set G : Set α := { a | 1 - ε ≤ (evalF a target).toReal }
  have herr_a (a : α) (ha : a ∈ G) :
      ((evalF a).map fun b' => decide (b' ≠ target)) true ≤ ENNReal.ofReal ε := by
    have h1 : 1 - ε ≤ (evalF a target).toReal := ha
    have hsum := (evalF a).tsum_coe
    rw [tsum_bool] at hsum
    have hmap : ((evalF a).map fun b' => decide (b' ≠ target)) true = evalF a (!target) := by
      rw [PMF.map_apply, tsum_bool]; cases target <;> simp
    rw [hmap, ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hε]
    have hr := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ENNReal.toReal_one] at hr
    cases target <;> simp at h1 hr ⊢ <;> linarith
  have hcomp_le : (μ.toOuterMeasure Gᶜ).toReal ≤ ε := by
    have htot : μ.toOuterMeasure G + μ.toOuterMeasure Gᶜ = 1 := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
      have hpt : ∀ a, G.indicator (⇑μ) a + Gᶜ.indicator (⇑μ) a = μ a := fun a => by
        by_cases ha : a ∈ G <;> simp [Set.indicator, ha]
      simp_rw [hpt, PMF.tsum_coe]
    have hr := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_add (pmf_toOuterMeasure_ne_top μ G) (pmf_toOuterMeasure_ne_top μ Gᶜ),
      ENNReal.toReal_one] at hr
    linarith
  have hbound_enn :
      ((μ.bind fun a => (evalF a).map fun b' => decide (b' ≠ target)) true) ≤
        ENNReal.ofReal ε + μ.toOuterMeasure Gᶜ := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    have hconst : ENNReal.ofReal ε = ∑' a, μ a * ENNReal.ofReal ε := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hconst, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ G
    · simp only [Set.indicator, Set.mem_compl_iff, ha, not_true_eq_false, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left (herr_a a ha) zero_le
    · simp only [Set.indicator, Set.mem_compl_iff, ha, not_false_eq_true, ↓reduceIte]
      calc μ a * ((evalF a).map fun b' => decide (b' ≠ target)) true
          ≤ μ a * 1 := mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
        _ = μ a := mul_one _
        _ ≤ μ a * ENNReal.ofReal ε + μ a := le_add_self
  have hne : ENNReal.ofReal ε + μ.toOuterMeasure Gᶜ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, pmf_toOuterMeasure_ne_top μ Gᶜ⟩
  calc _ ≤ (ENNReal.ofReal ε + μ.toOuterMeasure Gᶜ).toReal := ENNReal.toReal_mono hne hbound_enn
    _ = ε + (μ.toOuterMeasure Gᶜ).toReal := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (pmf_toOuterMeasure_ne_top μ Gᶜ),
          ENNReal.toReal_ofReal hε]
    _ ≤ 2 * ε := by linarith

/-- From simultaneous all-inputs correctness `O.IsCorrect` for `ClassicalEncObf`, the worst-case
single-input decryption error over `x : BitString (n lam)` is at most `2 / (p(lam) + 1)`
eventually. -/
theorem single_eval_err_le_of_isCorrect {X Y : Mode} {O : ClassicalEncObf X Y}
    (hcorr : O.IsCorrect) (n : ℕ → ℕ) (C : ∀ lam, Circuit Boolean.signature (n lam) 1)
    (hn : PolynomiallyBounded n) (hs : PolynomiallyBounded (fun lam => (C lam).size))
    (p : Polynomial ℕ) :
    ∃ N : ℕ, ∀ lam ≥ N, ∀ x : BitString (n lam),
      (((O.obfEval lam ⟨n lam, C lam⟩).bind fun obf =>
        (O.evalBit obf (List.ofFn x)).map fun b' =>
          decide (b' ≠ (C lam).eval Boolean.interpretation x 0)) true).toReal ≤
        2 / (((p.eval lam : ℕ) : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := hcorr n C hn hs p
  refine ⟨N, fun lam hlam x => ?_⟩
  set ε : ℝ := 1 / (((p.eval lam : ℕ) : ℝ) + 1)
  have hsub : { obfC : List Bool | ∀ z : BitString (n lam),
      1 - ε ≤ (O.evalBit obfC (List.ofFn z) ((C lam).eval Boolean.interpretation z 0)).toReal } ⊆
      { obfC : List Bool | 1 - ε ≤ (O.evalBit obfC (List.ofFn x)
        ((C lam).eval Boolean.interpretation x 0)).toReal } := fun _ hz => hz x
  have hgood : 1 - ε ≤ ((O.obfEval lam ⟨n lam, C lam⟩).toOuterMeasure
      { obfC : List Bool | 1 - ε ≤ (O.evalBit obfC (List.ofFn x)
        ((C lam).eval Boolean.interpretation x 0)).toReal }).toReal :=
    (hN lam hlam).trans (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      ((O.obfEval lam ⟨n lam, C lam⟩).toOuterMeasure.mono hsub))
  have h := eval_err_le_two_mul_of_good (O.obfEval lam ⟨n lam, C lam⟩)
    (fun obf => O.evalBit obf (List.ofFn x)) ((C lam).eval Boolean.interpretation x 0)
    (by positivity) hgood
  simpa only [ε, mul_one_div] using h

/-- From simultaneous all-inputs correctness `O.IsCorrect` for `QuantumEncObf`, the worst-case
single-input decryption error over `x : BitString (n lam)` is at most `2 / (p(lam) + 1)`
eventually. -/
theorem single_eval_err_le_of_isCorrect_quantum {O : QuantumEncObf}
    (hcorr : O.IsCorrect) (n : ℕ → ℕ) (C : ∀ lam, Circuit Boolean.signature (n lam) 1)
    (hn : PolynomiallyBounded n) (hs : PolynomiallyBounded (fun lam => (C lam).size))
    (p : Polynomial ℕ) :
    ∃ N : ℕ, ∀ lam ≥ N, ∀ x : BitString (n lam),
      (((O.obfEval lam ⟨n lam, C lam⟩).bind fun ρ =>
        (O.evalBit (List.ofFn x) ρ).map fun b' =>
          decide (b' ≠ (C lam).eval Boolean.interpretation x 0)) true).toReal ≤
        2 / (((p.eval lam : ℕ) : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := hcorr n C hn hs p
  refine ⟨N, fun lam hlam x => ?_⟩
  set ε : ℝ := 1 / (((p.eval lam : ℕ) : ℝ) + 1)
  have hsub : { ρ : QuantumState (O.outWidth lam (n lam) (C lam).size) |
      ∀ z : BitString (n lam),
        1 - ε ≤ (O.evalBit (List.ofFn z) ρ ((C lam).eval Boolean.interpretation z 0)).toReal } ⊆
      { ρ : QuantumState (O.outWidth lam (n lam) (C lam).size) |
        1 - ε ≤ (O.evalBit (List.ofFn x) ρ
          ((C lam).eval Boolean.interpretation x 0)).toReal } := fun _ hz => hz x
  have hgood : 1 - ε ≤ ((O.obfEval lam ⟨n lam, C lam⟩).toOuterMeasure
      { ρ : QuantumState (O.outWidth lam (n lam) (C lam).size) |
        1 - ε ≤ (O.evalBit (List.ofFn x) ρ
          ((C lam).eval Boolean.interpretation x 0)).toReal }).toReal :=
    (hN lam hlam).trans (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      ((O.obfEval lam ⟨n lam, C lam⟩).toOuterMeasure.mono hsub))
  have h := eval_err_le_two_mul_of_good (O.obfEval lam ⟨n lam, C lam⟩)
    (fun ρ => O.evalBit (List.ofFn x) ρ) ((C lam).eval Boolean.interpretation x 0)
    (by positivity) hgood
  simpa only [ε, mul_one_div] using h

end Papers.arxiv_2506_19542
