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

public import Papers.arxiv_2506_19542.PrimitiveReductions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind

/-!
# Channel Lifting, Multi-Bit Encryption/Decryption Kernels, and Hybrid Telescoping

This module builds the shared QPT infrastructure for multi-bit encryption reductions on `QCCCSKE`
and `QCCCPKE`:

## Main definitions

* `QuantumChannelQPT.ofProbComp`, `QuantumChannelQPT.ofClassicalQPT`,
  `QuantumInputQPT.ofClassicalQPT`: lifting classical PPT and QPT algorithms into
  `QuantumChannelQPT` and `QuantumInputQPT`.
* `encBitList`: bit-by-bit independent encryption distribution over a list of Booleans.
* `decCheckList`: bit-by-bit independent decryption-verification distribution.

## Main results

* `all_id_encUnary`, `all_id_encPair`: prefix-free unary/pair tag predicates.
* `encBitList_nil`, `encBitList_cons`, `encBitList_append`, `encBitList_insert`:
  structural recursion, concatenation, and insertion laws.
* `exists_encBitListQPT`, `exists_decCheckListQPT`: uniform `ClassicalQPT` realizations of
  `encBitList` and `decCheckList`.
* `decCheckList_not_prob_le`: union bound on bit-by-bit decryption verification error.
* `sum_decCheckList_le_one`: uniform message-sum bound `∑_m Pr[decCheckList sk' m cts] ≤ 1`.
* `negligible_hybrid_gap`: telescoping reduction from a `sampleUniformInterval` hybrid game.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

/-! ### Channel and Quantum-Input Lifting Helpers -/

/-- Every `0`-qubit quantum state equals `QuantumState.zero 0`. -/
theorem QuantumState.eq_zero_of_zero (ρ : QuantumState 0) : ρ = QuantumState.zero 0 := by
  ext p q
  have hp : p = @default (Fin 0 → Bool) Unique.instInhabited := funext fun i => Fin.elim0 i
  have hq : q = @default (Fin 0 → Bool) Unique.instInhabited := funext fun i => Fin.elim0 i
  subst hp; subst hq
  have htr := ρ.isDensityMatrix.trace_eq_one
  have htr0 := (QuantumState.zero 0).isDensityMatrix.trace_eq_one
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_unique] at htr htr0
  exact htr.trans htr0.symm

/-- Casting a quantum state's qubit count preserves `QuantumInputQPT.evalBit`. -/
theorem QuantumInputQPT.evalBit_cast (Q : QuantumInputQPT) (x : List Bool)
    {q₁ q₂ : ℕ} (h : q₁ = q₂) (ρ : QuantumState q₁) :
    Q.evalBit x (ρ.cast h) = Q.evalBit x ρ := by
  subst h; rw [QuantumState.cast_rfl]

/-- Lift any classical PPT computation `p : List Bool → ProbComp (List Bool)` into a
`QuantumChannelQPT` that preserves any input quantum state untouched. -/
def QuantumChannelQPT.ofProbComp (p : List Bool → ProbComp (List Bool))
    (hp : IsPPTOn encBits encBits p) : QuantumChannelQPT where
  width _ q := q
  outWidth _ q := q
  program xq := ProbOracleComp.sample (p xq.1)
  polyTime_width := ComputableInPolyTime.snd encUnary encUnary
  polyTime_outWidth := ComputableInPolyTime.snd encUnary encUnary
  inWidth_le _ _ := le_rfl
  outWidth_le _ _ := le_rfl
  oraclePPT := (hp.preprocess (ComputableInPolyTime.fst encBits encUnary)).isOraclePPTOn

/-- Output width of `QuantumChannelQPT.ofProbComp` equals the input width `q`. -/
theorem QuantumChannelQPT.outWidth_ofProbComp (p : List Bool → ProbComp (List Bool))
    (hp : IsPPTOn encBits encBits p) (n q : ℕ) :
    (QuantumChannelQPT.ofProbComp p hp).outWidth n q = q := by rfl

/-- Exact evaluation semantics of `QuantumChannelQPT.ofProbComp` up to `QuantumState.cast`. -/
theorem QuantumChannelQPT.eval_ofProbComp_cast (p : List Bool → ProbComp (List Bool))
    (hp : IsPPTOn encBits encBits p) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    ((QuantumChannelQPT.ofProbComp p hp).eval x ρ).map
        (Prod.map id (QuantumState.cast (outWidth_ofProbComp p hp x.length q))) =
      (ProbComp.eval (p x)).map (fun y => (y, ρ)) := by
  rw [QuantumChannelQPT.eval_eq]
  simp only [ofProbComp, ProbOracleComp.runWith_sample, PMF.map_comp]
  congr 1; funext y
  change (y, ((deviceToQuantumState (ρ.toDevice le_rfl)).traceSuffix le_rfl).cast rfl) = (y, ρ)
  rw [deviceToQuantumState_toDevice, QuantumState.traceSuffix_embedPrefix, QuantumState.cast_rfl]

/-- Exact evaluation semantics of `QuantumChannelQPT.ofProbComp` on the sigma state type. -/
theorem QuantumChannelQPT.eval_ofProbComp_sigma (p : List Bool → ProbComp (List Bool))
    (hp : IsPPTOn encBits encBits p) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    ((QuantumChannelQPT.ofProbComp p hp).eval x ρ).map
        (fun r => (r.1, (⟨_, r.2⟩ : (n : ℕ) × QuantumState n))) =
      (ProbComp.eval (p x)).map (fun y => (y, (⟨q, ρ⟩ : (n : ℕ) × QuantumState n))) := by
  rw [QuantumChannelQPT.eval_eq]
  simp only [ofProbComp, ProbOracleComp.runWith_sample, PMF.map_comp]
  congr 1; funext y
  change (y, (⟨q, (deviceToQuantumState (ρ.toDevice le_rfl)).traceSuffix le_rfl⟩ :
    (n : ℕ) × QuantumState n)) = (y, ⟨q, ρ⟩)
  rw [deviceToQuantumState_toDevice, QuantumState.traceSuffix_embedPrefix]

/-- Classical output in the support of `QuantumChannelQPT.ofProbComp` lies in the support of `p`. -/
theorem QuantumChannelQPT.mem_support_ofProbComp {p : List Bool → ProbComp (List Bool)}
    {hp : IsPPTOn encBits encBits p} {x out : List Bool} {q : ℕ} {ρ : QuantumState q}
    {ρ' : QuantumState ((QuantumChannelQPT.ofProbComp p hp).outWidth x.length q)}
    (h : (out, ρ') ∈ ((QuantumChannelQPT.ofProbComp p hp).eval x ρ).support) :
    out ∈ (ProbComp.eval (p x)).support := by
  have h1 : (out, (⟨_, ρ'⟩ : (n : ℕ) × QuantumState n)) ∈
      (((QuantumChannelQPT.ofProbComp p hp).eval x ρ).map
        (fun r => (r.1, (⟨_, r.2⟩ : (n : ℕ) × QuantumState n)))).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨(out, ρ'), h, rfl⟩
  rw [QuantumChannelQPT.eval_ofProbComp_sigma, PMF.mem_support_map_iff] at h1
  obtain ⟨y, hy, heq⟩ := h1
  have hEq : y = out := congrArg Prod.fst heq
  rwa [← hEq]

/-- Length bound for `encList encBits` when every element has length `≤ M`. -/
theorem length_encList_bits_le_mul (L : List (List Bool)) (M : ℕ) (hM : ∀ w ∈ L, w.length ≤ M) :
    (encList encBits L).length ≤ L.length * (2 * M + 1) := by
  induction L with
  | nil => simp [encList_nil]
  | cons w ws ih =>
    rw [encList_cons, List.length_append, length_frame, encBits_apply, List.length_cons]
    have hw := hM w (by simp)
    have hws := ih fun u hu => hM u (by simp [hu])
    nlinarith

/-- Length bound for `encList (encPair encBits encBits)` when elements satisfy `(M₁, M₂)` bounds. -/
theorem length_encList_pairBits_le_mul (L : List (List Bool × List Bool)) (M₁ M₂ : ℕ)
    (hM : ∀ p ∈ L, p.1.length ≤ M₁ ∧ p.2.length ≤ M₂) :
    (encList (encPair encBits encBits) L).length ≤ L.length * (4 * M₁ + 2 * M₂ + 3) := by
  induction L with
  | nil => simp [encList_nil]
  | cons p ps ih =>
    rw [encList_cons, List.length_append, length_frame, length_encPair, encBits_apply,
      encBits_apply, List.length_cons]
    obtain ⟨h1, h2⟩ := hM p (by simp)
    have hps := ih fun q hq => hM q (by simp [hq])
    nlinarith

/-- Lift a `ClassicalQPT` algorithm into a `QuantumChannelQPT` with `0`-qubit quantum output. -/
def QuantumChannelQPT.ofClassicalQPT (Q : ClassicalQPT) : QuantumChannelQPT where
  width n q := max q (Q.width n)
  outWidth _ _ := 0
  program xq := shiftProgram 0 (Q.width xq.1.length) (Q.program xq.1)
  polyTime_width := ComputableInPolyTime.unary_max.comp
    ((ComputableInPolyTime.snd encUnary encUnary).prod
      (Q.polyTime_width.comp (ComputableInPolyTime.fst encUnary encUnary)))
  polyTime_outWidth := ComputableInPolyTime.const 0
  inWidth_le _ _ := le_max_left _ _
  outWidth_le _ _ := Nat.zero_le _
  oraclePPT := isOraclePPTOn_shiftProgram Q.oraclePPT
    (ComputableInPolyTime.fst encBits encUnary) (.const 0)
    (Q.polyTime_width.comp (ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.fst encBits encUnary)))

/-- Output width of `QuantumChannelQPT.ofClassicalQPT` is `0`. -/
theorem QuantumChannelQPT.outWidth_ofClassicalQPT (Q : ClassicalQPT) (n q : ℕ) :
    (QuantumChannelQPT.ofClassicalQPT Q).outWidth n q = 0 := by rfl

/-- On `QuantumState.zero 0`, `QuantumChannelQPT.ofClassicalQPT Q` evaluates `Q.eval x` and emits
`QuantumState.zero 0` (up to `QuantumState.cast`). -/
theorem QuantumChannelQPT.eval_ofClassicalQPT_zero_cast (Q : ClassicalQPT) (x : List Bool) :
    ((QuantumChannelQPT.ofClassicalQPT Q).eval x (QuantumState.zero 0)).map
        (Prod.map id (QuantumState.cast (outWidth_ofClassicalQPT Q x.length 0))) =
      (Q.eval x).map (fun y => (y, QuantumState.zero 0)) := by
  rw [QuantumChannelQPT.eval_eq, ClassicalQPT.eval_eq]
  dsimp only [ofClassicalQPT]
  have hz : (QuantumState.zero 0).toDevice (le_max_left 0 (Q.width x.length)) =
      zeroDevice (max 0 (Q.width x.length)) := by
    apply DeviceState.ext
    · ext p q
      rw [QuantumState.toDevice_density, zeroDevice_density, QuantumState.embedPrefix_zero]
    · rfl
  have hle : 0 + Q.width x.length ≤ max 0 (Q.width x.length) := by omega
  rw [hz, ← productDevice_zero hle, runWith_shiftProgram_product hle, PMF.map_comp, PMF.map_comp,
    PMF.map_comp]
  congr 1; funext p
  exact Prod.ext rfl (QuantumState.eq_zero_of_zero _)

/-- Lift a `ClassicalQPT` algorithm into a `QuantumInputQPT` that ignores a `0`-qubit input
state. -/
def QuantumInputQPT.ofClassicalQPT (Q : ClassicalQPT) : QuantumInputQPT where
  width n q := max q (Q.width n)
  program xq := shiftProgram 0 (Q.width xq.1.length) (Q.program xq.1)
  polyTime_width := ComputableInPolyTime.unary_max.comp
    ((ComputableInPolyTime.snd encUnary encUnary).prod
      (Q.polyTime_width.comp (ComputableInPolyTime.fst encUnary encUnary)))
  inWidth_le _ _ := le_max_left _ _
  oraclePPT := isOraclePPTOn_shiftProgram Q.oraclePPT
    (ComputableInPolyTime.fst encBits encUnary) (.const 0)
    (Q.polyTime_width.comp (ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.fst encBits encUnary)))

/-- On `QuantumState.zero 0`, `QuantumInputQPT.ofClassicalQPT Q` evaluates `Q.eval x`. -/
@[simp] theorem QuantumInputQPT.eval_ofClassicalQPT_zero (Q : ClassicalQPT) (x : List Bool) :
    (QuantumInputQPT.ofClassicalQPT Q).eval x (QuantumState.zero 0) = Q.eval x := by
  rw [QuantumInputQPT.eval_eq, ClassicalQPT.eval_eq]
  dsimp only [ofClassicalQPT]
  have hz : (QuantumState.zero 0).toDevice (le_max_left 0 (Q.width x.length)) =
      zeroDevice (max 0 (Q.width x.length)) := by
    apply DeviceState.ext
    · ext p q
      rw [QuantumState.toDevice_density, zeroDevice_density, QuantumState.embedPrefix_zero]
    · rfl
  have hle : 0 + Q.width x.length ≤ max 0 (Q.width x.length) := by omega
  rw [hz, runWith_shiftProgram_zeroDevice hle]

/-- On `QuantumState.zero 0`, `evalBit` of `QuantumInputQPT.ofClassicalQPT Q` equals `Q.evalBit`. -/
@[simp] theorem QuantumInputQPT.evalBit_ofClassicalQPT_zero (Q : ClassicalQPT) (x : List Bool) :
    (QuantumInputQPT.ofClassicalQPT Q).evalBit x (QuantumState.zero 0) = Q.evalBit x := by
  rw [QuantumInputQPT.evalBit_eq, ClassicalQPT.evalBit_eq, eval_ofClassicalQPT_zero]

/-! ### Framing Length Bounds and Multi-Bit Encryption/Decryption Kernels -/

/-- `unframe w` is no longer than `w`. -/
theorem length_unframe_le : ∀ w : List Bool, (unframe w).length ≤ w.length
  | [] => by simp [unframe]
  | [_] => by simp [unframe]
  | false :: _ :: _ => by simp [unframe]
  | true :: _ :: v => by simp [unframe]; have := length_unframe_le v; omega

/-- Every entry `l.getD i []` of a bit-string list has length at most `(encList encBits l).length`.
-/
theorem length_getD_le_length_encList (l : List (List Bool)) (i : ℕ) :
    (l.getD i []).length ≤ (encList encBits l).length := by
  by_cases hi : i < l.length
  · have hget : l.getD i [] = l[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]
    have hmem : l[i].length ∈ l.map (fun a : List Bool => (encBits a).length) :=
      List.mem_map.mpr ⟨l[i], List.getElem_mem hi, rfl⟩
    exact le_trans (List.le_sum_of_mem hmem) (sum_length_le_length_encList encBits l)
  · have hget : l.getD i [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]; rfl
    rw [hget]; simp

/-- Computing the length of an encoded list of bit strings is polynomial-time in unary. -/
theorem list_length_polyTime :
    ComputableInPolyTime (fun l : List (List Bool) => l.length) (encList encBits) encUnary := by
  have hfold : ComputableInPolyTime
      (fun l : List (List Bool) => l.foldl (fun (n : ℕ) (_ : List Bool) => n + 1) 0)
      (encList encBits) encUnary :=
    ComputableInPolyTime.foldl_of_bounded_growth
      (encA := encBits) (encB := encUnary) (encL := encList encBits)
      (ComputableInPolyTime.id' (encIn := encList encBits))
      (ComputableInPolyTime.const 0)
      ((ComputableInPolyTime.fst encUnary encBits).unary_add' (.const 1))
      (growth := 1)
      (fun _ _ => by simp [encUnary_apply])
  exact ComputableInPolyTime.of_enc_eq hfold fun l => by
    have hgen : ∀ (xs : List (List Bool)) (acc : ℕ),
        xs.foldl (fun n _ => n + 1) acc = acc + xs.length := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons _ t ih => intro acc; simp only [List.foldl_cons, ih, List.length_cons]; omega
    have h0 := hgen l 0
    simp [h0]

/-- Every bit of `encUnary lam` is `true`. -/
theorem all_id_encUnary (lam : ℕ) : (encUnary lam).all id = true := by
  simp [encUnary_apply]

/-- Every pair encoding `encPair enc₁ enc₂ (a, b)` contains the delimiter `false`. -/
theorem all_id_encPair {α β : Type} (enc₁ : α ↪ List Bool) (enc₂ : β ↪ List Bool)
    (a : α) (b : β) : (encPair enc₁ enc₂ (a, b)).all id = false := by
  simp only [encPair_apply, frame, List.all_eq_false, List.mem_append, List.mem_singleton, id_eq]
  exact ⟨false, Or.inl (Or.inr rfl), by decide⟩

/-- Independent bit-by-bit encryption of a Boolean list `m` under key `k`. -/
@[expose] noncomputable def encBitList (enc : ClassicalQPT) (k : List Bool) :
    List Bool → PMF (List (List Bool))
  | [] => PMF.pure []
  | b :: bs =>
    (enc.eval (encPair encBits encBits (k, [b]))).bind fun ct =>
      (encBitList enc k bs).map fun cts => ct :: cts

/-- Base equation for `encBitList` on the empty message list. -/
theorem encBitList_nil (enc : ClassicalQPT) (k : List Bool) :
    encBitList enc k [] = PMF.pure [] := rfl

/-- Recursive step equation for `encBitList` on `b :: bs`. -/
theorem encBitList_cons (enc : ClassicalQPT) (k : List Bool) (b : Bool) (bs : List Bool) :
    encBitList enc k (b :: bs) =
      (enc.eval (encPair encBits encBits (k, [b]))).bind fun ct =>
        (encBitList enc k bs).map fun cts => ct :: cts := rfl

/-- `encBitList` distributes over list concatenation. -/
theorem encBitList_append (enc : ClassicalQPT) (k : List Bool) (l₁ l₂ : List Bool) :
    encBitList enc k (l₁ ++ l₂) =
      (encBitList enc k l₁).bind fun c₁ =>
        (encBitList enc k l₂).map fun c₂ => c₁ ++ c₂ := by
  induction l₁ with
  | nil => simp [encBitList, PMF.map_id']
  | cons b bs ih =>
    simp only [List.cons_append, encBitList, ih, PMF.map_bind, PMF.bind_bind, PMF.bind_map]
    congr 1; funext ct
    congr 1; funext c₁
    rw [PMF.map_comp]
    rfl

/-- Every ciphertext list in the support of `encBitList enc k m` has length `m.length`. -/
theorem length_of_mem_support_encBitList (enc : ClassicalQPT) (k : List Bool)
    (m : List Bool) (cts : List (List Bool)) (h : cts ∈ (encBitList enc k m).support) :
    cts.length = m.length := by
  induction m generalizing cts with
  | nil =>
    simp only [encBitList, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | cons b bs ih =>
    simp only [encBitList, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨ct, -, cts', hmem', rfl⟩ := h
    simp [ih cts' hmem']

/-- Inserting an independent encryption of `b` at position `l₁.length` matches `encBitList` on
`l₁ ++ b :: l₂`. -/
theorem encBitList_insert (enc : ClassicalQPT) (k : List Bool)
    (l₁ l₂ : List Bool) (b : Bool) :
    encBitList enc k (l₁ ++ b :: l₂) =
      (encBitList enc k (l₁ ++ l₂)).bind fun cts =>
        (enc.eval (encPair encBits encBits (k, [b]))).map fun ct =>
          cts.take l₁.length ++ [ct] ++ cts.drop l₁.length := by
  rw [encBitList_append, encBitList_append]
  simp only [encBitList, PMF.map_bind, PMF.bind_bind, PMF.bind_map]
  refine pmf_bind_congr_support _ _ _ fun c₁ hc₁ => ?_
  have hlen : c₁.length = l₁.length := length_of_mem_support_encBitList enc k l₁ c₁ hc₁
  simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind]
  rw [PMF.bind_comm]
  congr 1; funext c₂
  congr 1; funext ct
  have htake : (c₁ ++ c₂).take l₁.length = c₁ := by rw [← hlen, List.take_left]
  have hdrop : (c₁ ++ c₂).drop l₁.length = c₂ := by rw [← hlen, List.drop_left]
  simp [htake, hdrop]

/-- `ClassicalQPT` computing `encBitList enc k m` on input `encPair encBits encBits (k, m)`. -/
theorem exists_encBitListQPT (enc : ClassicalQPT) :
    ∃ Q : ClassicalQPT, ∀ k m : List Bool,
      Q.eval (encPair encBits encBits (k, m)) =
        (encBitList enc k m).map (encList encBits) := by
  obtain ⟨cw, dw, hpbW⟩ := exists_poly_bound enc.polyTime_width
  let W (n : ℕ) : ℕ := cw * (2 * n + 3) ^ dw
  have hW_pt : ComputableInPolyTime W encUnary encUnary :=
    (ComputableInPolyTime.const cw).unary_mul'
      ((ComputableInPolyTime.unary_pow dw).comp
        (((ComputableInPolyTime.const 2).unary_mul'
          (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 3)))
  have h1_base : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encBool) encBits
      (fun kb : List Bool × Bool =>
        let inp := encPair encBits encBits (kb.1, [kb.2])
        shiftProgram 0 (enc.width inp.length) (enc.program inp)) := by
    have hk := ComputableInPolyTime.fst encBits encBool
    have hb := ComputableInPolyTime.snd encBits encBool
    have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
    have hinp : ComputableInPolyTime
        (fun kb : List Bool × Bool => encPair encBits encBits (kb.1, [kb.2]))
        (encPair encBits encBool) encBits :=
      ComputableInPolyTime.encoding_comp (hk.prod (hsing.comp hb))
    exact isOraclePPTOn_shiftProgram enc.oraclePPT hinp (.const 0)
      (enc.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
  obtain ⟨co, do_, hlenO⟩ := h1_base.length_le
  let step (x : List Bool) (cts : List (List Bool)) :
      WordOracleComp DeviceOp (List (List Bool)) := do
    let k := unframe x
    let m := dropFrame x
    let b := m.getD cts.length false
    let inp := encPair encBits encBits (k, [b])
    let ct ← shiftProgram 0 (enc.width inp.length) (enc.program inp)
    (fun _ => cts ++ [ct]) <$> resetRange 0 (W x.length)
  let prog (x : List Bool) : WordOracleComp DeviceOp (List Bool) :=
    (encList encBits) <$> OracleComp.iterate (dropFrame x).length (step x) []
  have hstep_pt : IsOraclePPTOn (Operation := DeviceOp)
      (encPair encBits (encList encBits)) (encList encBits)
      (fun p : List Bool × List (List Bool) => step p.1 p.2) := by
    have hx := ComputableInPolyTime.fst encBits (encList encBits)
    have hcts := ComputableInPolyTime.snd encBits (encList encBits)
    have hk := ComputableInPolyTime.unframe.comp hx
    have hm := ComputableInPolyTime.dropFrame.comp hx
    have hidx := list_length_polyTime.comp hcts
    have hb : ComputableInPolyTime
        (fun p : List Bool × List (List Bool) => (dropFrame p.1).getD p.2.length false)
        (encPair encBits (encList encBits)) encBool :=
      ComputableInPolyTime.bitsGetDWithInput hm hidx false
    have h1 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair encBits (encList encBits)) encBits
        (fun p =>
          let inp := encPair encBits encBits (unframe p.1, [(dropFrame p.1).getD p.2.length false])
          shiftProgram 0 (enc.width inp.length) (enc.program inp)) :=
      h1_base.preprocess (hk.prod hb)
    have h2 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair encBits (encList encBits)) encBits) encUnit
        (fun q : (List Bool × List (List Bool)) × List Bool => resetRange 0 (W q.1.1.length)) :=
      isOraclePPTOn_resetRange (.const 0)
        (hW_pt.comp (ComputableInPolyTime.length_bits.comp
          (hx.comp (ComputableInPolyTime.fst (encPair encBits (encList encBits)) encBits))))
    have happ : ComputableInPolyTime
        (fun r : ((List Bool × List (List Bool)) × List Bool) × Unit => r.1.1.2 ++ [r.1.2])
        (encPair (encPair (encPair encBits (encList encBits)) encBits) encUnit)
        (encList encBits) := by
      have hp := ComputableInPolyTime.fst (encPair (encPair encBits (encList encBits)) encBits)
        encUnit
      have hcts' := hcts.comp
        ((ComputableInPolyTime.fst (encPair encBits (encList encBits)) encBits).comp hp)
      have hct' := (ComputableInPolyTime.snd (encPair encBits (encList encBits)) encBits).comp hp
      have hsingL : ComputableInPolyTime (fun w : List Bool => [w]) encBits (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp
          ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
      exact (ComputableInPolyTime.listAppend encBits).comp (hcts'.prod (hsingL.comp hct'))
    exact h1.bind_with (h2.map_with happ)
  have hprog_pt : IsOraclePPTOn (Operation := DeviceOp) encBits encBits prog := by
    have hcnt : ComputableInPolyTime (fun x : List Bool => (dropFrame x).length) encBits encUnary :=
      ComputableInPolyTime.length_bits.comp ComputableInPolyTime.dropFrame
    have hpoly : PolyBounded (fun x : List Bool => x.length)
        (fun x : List Bool => 2 * (co * (2 * x.length + 3) ^ do_) + 1) := by
      refine ⟨fun n => 2 * (co * (2 * n + 3) ^ do_) + 1, ?_, fun _ => le_rfl⟩
      rw [polynomiallyBounded_iff_le]
      refine ⟨2 * co * 3 ^ do_ + 1, do_, fun n => ?_⟩
      have hbase : 2 * n + 3 ≤ 3 * (n + 1) := by omega
      have hpow : (2 * n + 3) ^ do_ ≤ 3 ^ do_ * (n + 1) ^ do_ := by
        calc (2 * n + 3) ^ do_ ≤ (3 * (n + 1)) ^ do_ := Nat.pow_le_pow_left hbase do_
          _ = 3 ^ do_ * (n + 1) ^ do_ := Nat.mul_pow 3 (n + 1) do_
      have h1 : 1 ≤ (n + 1) ^ do_ := one_le_pow₀ (by omega)
      nlinarith
    have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
      (Operation := DeviceOp) (input := encBits) (stateEncoding := encList encBits)
      (count := fun x => (dropFrame x).length) (initial := fun _ => [])
      (step := step) hcnt (.const []) hstep_pt hpoly (fun x cts next hnext => by
        obtain ⟨ct, hct_mem, hnext'⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext'
        obtain ⟨State, oracle, s0, s1, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hct_mem
        rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
        have hct_len := hlenO (unframe x, (dropFrame x).getD cts.length false)
          State oracle s0 s1 ct hrun
        have hkb_len : (encPair encBits encBool
            (unframe x, (dropFrame x).getD cts.length false)).length + 1 ≤ 2 * x.length + 3 := by
          rw [length_encPair]
          simp only [encBits, Function.Embedding.coe_refl, id_eq, encBool_apply,
            List.length_singleton]
          have := length_unframe_le x
          omega
        have hct_le : ct.length ≤ co * (2 * x.length + 3) ^ do_ :=
          le_trans hct_len (Nat.mul_le_mul_left co (Nat.pow_le_pow_left hkb_len do_))
        rw [encList_append, List.length_append]
        have hsing_len : (encList encBits [ct]).length = 2 * ct.length + 1 := by
          rw [length_encList]
          simp [encBits]
        rw [hsing_len]
        omega)
    exact hiter.map (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id'
      (encIn := encList encBits)))
  obtain ⟨Q, hQ⟩ := exists_classicalQPT_ofOraclePPTOn W hW_pt prog hprog_pt
  refine ⟨Q, fun k m => ?_⟩
  set x := encPair encBits encBits (k, m)
  have huf : unframe x = k := unframe_encPair_encBits encBits k m
  have hdf : dropFrame x = m := dropFrame_encPair_encBits encBits k m
  have hw_le (b : Bool) : enc.width (encPair encBits encBits (k, [b])).length ≤ W x.length := by
    have h1 := hpbW (encPair encBits encBits (k, [b])).length
    rw [encUnary_apply, List.length_replicate] at h1
    have h2 : (encPair encBits encBits (k, [b])).length + 1 ≤ 2 * x.length + 3 := by
      have hk_le : k.length ≤ x.length := by rw [← huf]; exact length_unframe_le x
      simp only [length_encPair, encBits, Function.Embedding.coe_refl, id_eq, List.length_singleton]
      omega
    exact le_trans h1 (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left h2 dw))
  have hloop : ∀ r (hr : r ≤ m.length),
      ProbOracleComp.runWith (qHandler (W x.length))
        (OracleComp.iterate r (step x) []) (zeroDevice (W x.length)) =
      (encBitList enc k (m.take r)).map (fun cts => (cts, zeroDevice (W x.length))) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, encBitList]
    | succ r ih =>
      intro hr
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.bind_map]
      have htake_succ : m.take (r + 1) = m.take r ++ [m[r]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
      rw [htake_succ, encBitList_append, PMF.map_bind]
      refine pmf_bind_congr_support _ _ _ fun cts hcts => ?_
      have hlen_cts : cts.length = r := by
        have := length_of_mem_support_encBitList enc k (m.take r) cts hcts
        simpa [List.length_take_of_le (show r ≤ m.length by omega)] using this
      dsimp only [Function.comp_apply, step]
      rw [huf, hdf, hlen_cts]
      have hget : m.getD r false = m[r] := by
        simp [List.getD_eq_getElem?_getD, show r < m.length by omega]
      rw [hget, ProbOracleComp.runWith_bind]
      have hstep_reset (p : List Bool × DeviceState (W x.length) Unit Unit) :
          ProbOracleComp.runWith (qHandler (W x.length))
            ((fun _ => cts ++ [p.1]) <$> resetRange 0 (W x.length)) p.2 =
          PMF.pure (cts ++ [p.1], zeroDevice (W x.length)) := by
        rw [ProbOracleComp.runWith_map, runWith_resetRange_eq_zeroDevice, pmf_map_pure]; rfl
      simp_rw [hstep_reset]
      rw [show (fun x_1 : List Bool × DeviceState (W x.length) Unit Unit =>
            PMF.pure (cts ++ [x_1.1], zeroDevice (W x.length))) =
          PMF.pure ∘ (fun ct : List Bool => (cts ++ [ct], zeroDevice (W x.length))) ∘ Prod.fst
          from rfl,
        PMF.bind_pure_comp, ← PMF.map_comp,
        runWith_shiftProgram_zero_classical_eval enc _ (hw_le m[r])]
      simp only [encBitList, pmf_map_pure, PMF.map_comp, Function.comp_def]
      rw [show (fun ct : List Bool => PMF.pure [ct]) = PMF.pure ∘ (fun ct => [ct]) from rfl,
        PMF.bind_pure_comp, PMF.map_comp]
      rfl
  have hQx := hQ x
  simp only [encBits, Function.Embedding.coe_refl, id_eq] at hQx
  rw [hQx]
  dsimp only [prog]
  rw [ProbOracleComp.runWith_map, hdf, hloop m.length le_rfl, List.take_length, PMF.map_comp,
    PMF.map_comp]
  rfl

/-- Independent bit-by-bit decryption verification of ciphertext list `cts` against message bits `m`
using key `sk'`. Returns `false` if lengths mismatch. -/
@[expose] noncomputable def decCheckList (dec : ClassicalQPT) (sk' : List Bool) :
    List Bool → List (List Bool) → PMF Bool
  | [], [] => PMF.pure true
  | b :: bs, ct :: cts =>
    (dec.eval (encPair encBits encBits (sk', ct))).bind fun m' =>
      if m' = [b] then decCheckList dec sk' bs cts else PMF.pure false
  | _, _ => PMF.pure false

/-- Append law for `decCheckList` on equal-length prefixes. -/
theorem decCheckList_append (dec : ClassicalQPT) (sk' : List Bool)
    (m₁ m₂ : List Bool) (c₁ c₂ : List (List Bool)) (h1 : m₁.length = c₁.length) :
    decCheckList dec sk' (m₁ ++ m₂) (c₁ ++ c₂) =
      (decCheckList dec sk' m₁ c₁).bind fun ok =>
        if ok then decCheckList dec sk' m₂ c₂ else PMF.pure false := by
  induction m₁ generalizing c₁ with
  | nil =>
    cases c₁ with
    | nil => simp [decCheckList]
    | cons _ _ => simp at h1
  | cons b bs ih =>
    cases c₁ with
    | nil => simp at h1
    | cons ct cs =>
      simp only [List.cons_append, decCheckList, PMF.bind_bind]
      congr 1; funext m'
      by_cases hm : m' = [b]
      · simp only [hm, ↓reduceIte]
        exact ih cs (by simpa using h1)
      · simp [hm]

/-- `ClassicalQPT` evaluating `decCheckList dec sk' m cts` on input
`encPair encBits (encPair encBits (encList encBits)) (sk', (m, cts))`. -/
theorem exists_decCheckListQPT (dec : ClassicalQPT) :
    ∃ Q : ClassicalQPT, ∀ (sk' m : List Bool) (cts : List (List Bool)),
      Q.evalBit (encPair encBits (encPair encBits (encList encBits)) (sk', (m, cts))) =
        decCheckList dec sk' m cts := by
  obtain ⟨cw, dw, hpbW⟩ := exists_poly_bound dec.polyTime_width
  let W (n : ℕ) : ℕ := cw * (3 * n + 2) ^ dw
  have hW_pt : ComputableInPolyTime W encUnary encUnary :=
    (ComputableInPolyTime.const cw).unary_mul'
      ((ComputableInPolyTime.unary_pow dw).comp
        (((ComputableInPolyTime.const 3).unary_mul'
          (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 2)))
  let decInput := Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.list Decoder.bits))
  let step (x : List Bool) (st : ℕ × Bool) : WordOracleComp DeviceOp (ℕ × Bool) :=
    if st.2 then
      let (sk', m, cts) := decInput.decode x
      let inp := encPair encBits encBits (sk', cts.getD st.1 [])
      do
        let m' ← shiftProgram 0 (dec.width inp.length) (dec.program inp)
        (fun _ => (st.1 + 1, decide (m' = [m.getD st.1 false]))) <$> resetRange 0 (W x.length)
    else
      pure (st.1 + 1, false)
  let prog (x : List Bool) : WordOracleComp DeviceOp (List Bool) :=
    let (_, m, cts) := decInput.decode x
    if m.length == cts.length then
      (fun st : ℕ × Bool => [st.2]) <$> OracleComp.iterate m.length (step x) (0, true)
    else
      pure [false]
  have hstep_pt : IsOraclePPTOn (Operation := DeviceOp)
      (encPair encBits (encPair encUnary encBool)) (encPair encUnary encBool)
      (fun p : List Bool × (ℕ × Bool) => step p.1 p.2) := by
    have hx := ComputableInPolyTime.fst encBits (encPair encUnary encBool)
    have hst := ComputableInPolyTime.snd encBits (encPair encUnary encBool)
    have hidx := (ComputableInPolyTime.fst encUnary encBool).comp hst
    have hok := (ComputableInPolyTime.snd encUnary encBool).comp hst
    have hdec : ComputableInPolyTime
        (fun p : List Bool × (ℕ × Bool) => decInput.decode p.1)
        (encPair encBits (encPair encUnary encBool))
        (encPair encBits (encPair encBits (encList encBits))) :=
      decInput.computableInPolyTime.comp hx
    have hsk := (ComputableInPolyTime.fst encBits (encPair encBits (encList encBits))).comp hdec
    have hmc := (ComputableInPolyTime.snd encBits (encPair encBits (encList encBits))).comp hdec
    have hm := (ComputableInPolyTime.fst encBits (encList encBits)).comp hmc
    have hcts := (ComputableInPolyTime.snd encBits (encList encBits)).comp hmc
    have hct : ComputableInPolyTime
        (fun p : List Bool × (ℕ × Bool) => (decInput.decode p.1).2.2.getD p.2.1 [])
        (encPair encBits (encPair encUnary encBool)) encBits :=
      ComputableInPolyTime.listGetDWithInput hcts hidx []
    have hinp : ComputableInPolyTime
        (fun p : List Bool × (ℕ × Bool) =>
          encPair encBits encBits ((decInput.decode p.1).1,
            (decInput.decode p.1).2.2.getD p.2.1 []))
        (encPair encBits (encPair encUnary encBool)) encBits :=
      ComputableInPolyTime.encoding_comp (hsk.prod hct)
    have h1 := isOraclePPTOn_shiftProgram dec.oraclePPT hinp (.const 0)
      (dec.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
    have h2 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair encBits (encPair encUnary encBool)) encBits) encUnit
        (fun q : (List Bool × (ℕ × Bool)) × List Bool => resetRange 0 (W q.1.1.length)) :=
      isOraclePPTOn_resetRange (.const 0)
        (hW_pt.comp (ComputableInPolyTime.length_bits.comp
          (hx.comp (ComputableInPolyTime.fst (encPair encBits (encPair encUnary encBool))
            encBits))))
    have hpost : ComputableInPolyTime
        (fun r : ((List Bool × (ℕ × Bool)) × List Bool) × Unit =>
          (r.1.1.2.1 + 1, decide (r.1.2 = [(decInput.decode r.1.1.1).2.1.getD r.1.1.2.1 false])))
        (encPair (encPair (encPair encBits (encPair encUnary encBool)) encBits) encUnit)
        (encPair encUnary encBool) := by
      have hp := ComputableInPolyTime.fst
        (encPair (encPair encBits (encPair encUnary encBool)) encBits) encUnit
      have hp1 := (ComputableInPolyTime.fst (encPair encBits (encPair encUnary encBool))
        encBits).comp hp
      have hm' := (ComputableInPolyTime.snd (encPair encBits (encPair encUnary encBool))
        encBits).comp hp
      have hidx' := hidx.comp hp1
      have hbit := ComputableInPolyTime.bitsGetDWithInput (hm.comp hp1) hidx' false
      have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
      have heq' : ComputableInPolyTime
          (fun r : ((List Bool × (ℕ × Bool)) × List Bool) × Unit =>
            decide (r.1.2 = [(decInput.decode r.1.1.1).2.1.getD r.1.1.2.1 false]))
          (encPair (encPair (encPair encBits (encPair encUnary encBool)) encBits) encUnit)
          encBool :=
        ComputableInPolyTime.decide_eq' hm' (hsing.comp hbit)
      exact (hidx'.unary_add' (.const 1)).prod heq'
    have htrue : IsOraclePPTOn (Operation := DeviceOp)
        (encPair encBits (encPair encUnary encBool)) (encPair encUnary encBool)
        (fun p : List Bool × (ℕ × Bool) =>
          let (sk', m, cts) := decInput.decode p.1
          let inp := encPair encBits encBits (sk', cts.getD p.2.1 [])
          do
            let m' ← shiftProgram 0 (dec.width inp.length) (dec.program inp)
            (fun _ => (p.2.1 + 1, decide (m' = [m.getD p.2.1 false]))) <$>
              resetRange 0 (W p.1.length)) :=
      h1.bind_with (h2.map_with hpost)
    have hfalse : IsOraclePPTOn (Operation := DeviceOp)
        (encPair encBits (encPair encUnary encBool)) (encPair encUnary encBool)
        (fun p : List Bool × (ℕ × Bool) => pure (p.2.1 + 1, false)) :=
      ((hidx.unary_add' (.const 1)).prod (.const false)).isOraclePPTOn
    exact IsOraclePPTOn.cond hok htrue hfalse
  have hprog_pt : IsOraclePPTOn (Operation := DeviceOp) encBits encBits prog := by
    have hdec := decInput.computableInPolyTime
    have hmc := (ComputableInPolyTime.snd encBits (encPair encBits (encList encBits))).comp hdec
    have hm := (ComputableInPolyTime.fst encBits (encList encBits)).comp hmc
    have hcts := (ComputableInPolyTime.snd encBits (encList encBits)).comp hmc
    have hmlen := ComputableInPolyTime.length_bits.comp hm
    have hclen := list_length_polyTime.comp hcts
    have hcond : ComputableInPolyTime
        (fun x : List Bool => (decInput.decode x).2.1.length == (decInput.decode x).2.2.length)
        encBits encBool :=
      ComputableInPolyTime.unary_beq hmlen hclen
    have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
      (Operation := DeviceOp) (input := encBits) (stateEncoding := encPair encUnary encBool)
      (count := fun x => (decInput.decode x).2.1.length) (initial := fun _ => (0, true))
      (step := step) hmlen (.const (0, true)) hstep_pt
      (growth := fun _ => 2) (PolyBounded.const 2) (fun x st next hnext => by
        dsimp only [step] at hnext
        by_cases hst : st.2
        · simp only [hst, ↓reduceIte] at hnext
          obtain ⟨m', -, hnext1⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
          obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext1
          simp only [length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
            List.length_singleton]
          omega
        · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hnext
          have heq := OracleComp.eq_of_mem_supportWith_pure hnext
          subst heq
          simp only [length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
            List.length_singleton]
          omega)
    have hsing : ComputableInPolyTime (fun st : ℕ × Bool => [st.2])
        (encPair encUnary encBool) encBits :=
      (show ComputableInPolyTime (fun b : Bool => [b]) encBool encBits by fun_prop).comp
        (ComputableInPolyTime.snd encUnary encBool)
    exact IsOraclePPTOn.cond hcond (hiter.map hsing)
      (ComputableInPolyTime.const ([false] : List Bool)).isOraclePPTOn
  obtain ⟨Q, hQ⟩ := exists_classicalQPT_ofOraclePPTOn W hW_pt prog hprog_pt
  refine ⟨Q, fun sk' m cts => ?_⟩
  set x := encPair encBits (encPair encBits (encList encBits)) (sk', (m, cts))
  have hdecx : decInput.decode x = (sk', (m, cts)) := decInput.decode_enc (sk', (m, cts))
  have hQx := hQ x
  simp only [encBits, Function.Embedding.coe_refl, id_eq] at hQx
  rw [ClassicalQPT.evalBit_eq, hQx]
  dsimp only [prog]
  change (PMF.map (fun w => w.headD false)
    (PMF.map Prod.fst (ProbOracleComp.runWith (qHandler (W x.length))
      (if ((decInput.decode x).2.1.length == (decInput.decode x).2.2.length) = true then
        (fun st => [st.2]) <$> OracleComp.iterate (decInput.decode x).2.1.length (step x) (0, true)
      else pure [false]) (zeroDevice (W x.length))))) = decCheckList dec sk' m cts
  rw [hdecx]
  by_cases hlen : m.length = cts.length
  · simp only [hlen, beq_self_eq_true, ↓reduceIte]
    have hw_le (i : ℕ) :
        dec.width (encPair encBits encBits (sk', cts.getD i [])).length ≤ W x.length := by
      have h1 := hpbW (encPair encBits encBits (sk', cts.getD i [])).length
      rw [encUnary_apply, List.length_replicate] at h1
      have hsk_le : sk'.length ≤ x.length := by
        have := unframe_encPair_encBits (encPair encBits (encList encBits)) sk' (m, cts)
        rw [← this]; exact length_unframe_le x
      have hcts_le : (cts.getD i []).length ≤ x.length := by
        have hdrop1 := dropFrame_encPair encBits (encPair encBits (encList encBits)) sk' (m, cts)
        have hdrop2 := dropFrame_encPair encBits (encList encBits) m cts
        calc (cts.getD i []).length ≤ (encList encBits cts).length :=
              length_getD_le_length_encList cts i
          _ ≤ (encPair encBits (encList encBits) (m, cts)).length := by
              rw [← hdrop2]; exact length_dropFrame_le _
          _ ≤ x.length := by rw [← hdrop1]; exact length_dropFrame_le x
      have h2 : (encPair encBits encBits (sk', cts.getD i [])).length + 1 ≤ 3 * x.length + 2 := by
        simp only [length_encPair, encBits, Function.Embedding.coe_refl, id_eq]
        omega
      exact le_trans h1 (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left h2 dw))
    have hloop : ∀ r (hr : r ≤ m.length),
        ProbOracleComp.runWith (qHandler (W x.length))
          (OracleComp.iterate r (step x) (0, true)) (zeroDevice (W x.length)) =
        (decCheckList dec sk' (m.take r) (cts.take r)).map
          (fun ok => ((r, ok), zeroDevice (W x.length))) := by
      intro r
      induction r with
      | zero =>
        intro _
        simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, decCheckList]
      | succ r ih =>
        intro hr
        rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.bind_map]
        have htm : m.take (r + 1) = m.take r ++ [m[r]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
        have htc : cts.take (r + 1) = cts.take r ++ [cts[r]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
        have hlen_t : (m.take r).length = (cts.take r).length := by
          simp [List.length_take_of_le (show r ≤ m.length by omega),
            List.length_take_of_le (show r ≤ cts.length by omega)]
        rw [htm, htc, decCheckList_append dec sk' _ _ _ _ hlen_t, PMF.map_bind]
        congr 1; funext ok
        cases ok with
        | false =>
          dsimp only [Function.comp_apply, step]
          simp [ProbOracleComp.runWith_pure]
        | true =>
          dsimp only [Function.comp_apply]
          have hstep_true : step x (r, true) =
              (do
                let inp := encPair encBits encBits (sk', cts.getD r [])
                let m' ← shiftProgram 0 (dec.width inp.length) (dec.program inp)
                (fun _ => (r + 1, decide (m' = [m.getD r false]))) <$>
                  resetRange 0 (W x.length)) := by
            change (if true then _ else _) = _
            rw [ite_eq_left rfl, hdecx]
          rw [hstep_true, ProbOracleComp.runWith_bind]
          have hgetm : m.getD r false = m[r] := by
            simp [List.getD_eq_getElem?_getD, show r < m.length by omega]
          have hgetc : cts.getD r [] = cts[r]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, show r < cts.length by omega]
          have hreset (p : List Bool × DeviceState (W x.length) Unit Unit) :
              ProbOracleComp.runWith (qHandler (W x.length))
                ((fun _ => (r + 1, decide (p.1 = [m.getD r false]))) <$>
                  resetRange 0 (W x.length)) p.2 =
              PMF.pure ((r + 1, decide (p.1 = [m[r]])), zeroDevice (W x.length)) := by
            rw [ProbOracleComp.runWith_map, runWith_resetRange_eq_zeroDevice, pmf_map_pure, hgetm]
            rfl
          simp_rw [hreset]
          rw [show (fun x_1 : List Bool × DeviceState (W x.length) Unit Unit =>
                PMF.pure ((r + 1, decide (x_1.1 = [m[r]])), zeroDevice (W x.length))) =
              PMF.pure ∘ (fun m' : List Bool =>
                ((r + 1, decide (m' = [m[r]])), zeroDevice (W x.length))) ∘ Prod.fst from rfl,
            PMF.bind_pure_comp, ← PMF.map_comp,
            runWith_shiftProgram_zero_classical_eval dec _ (hw_le r), hgetc]
          simp only [↓reduceIte, decCheckList, PMF.map_bind]
          rw [← PMF.bind_pure_comp]
          congr 1; funext m'
          by_cases hm' : m' = [m[r]] <;> simp [hm']
    rw [ProbOracleComp.runWith_map, ← hlen, hloop m.length le_rfl, List.take_length,
      show cts.take m.length = cts by rw [hlen, List.take_length], PMF.map_comp, PMF.map_comp,
      PMF.map_comp]
    simpa only [Function.comp_def, Prod.map,
      List.headD] using PMF.map_id' (decCheckList dec sk' m cts)
  · have hbeq : (m.length == cts.length) = false := beq_false_of_ne hlen
    rw [hbeq, ite_eq_right Bool.false_ne_true, ProbOracleComp.runWith_pure, pmf_map_pure,
      pmf_map_pure]
    have hdec_false : ∀ (ms : List Bool) (cs : List (List Bool)),
        ms.length ≠ cs.length → decCheckList dec sk' ms cs = PMF.pure false := by
      intro ms
      induction ms with
      | nil =>
        intro cs hne
        cases cs with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      | cons b bs ih =>
        intro cs hne
        cases cs with
        | nil => rfl
        | cons ct cs' =>
          have hne' : bs.length ≠ cs'.length := by simpa using hne
          simp only [decCheckList, ih cs' hne', ite_self]
          exact PMF.bind_const _ _
    rw [hdec_false m cts hlen]
    rfl

/-- Union bound on bit-by-bit decryption verification error for `decCheckList` on `encBitList`. -/
theorem decCheckList_not_prob_le (enc dec : ClassicalQPT) (ek dk : List Bool) (m : List Bool) :
    (((encBitList enc ek m).bind fun cts => (decCheckList dec dk m cts).map not) true).toReal ≤
      ∑ i : Fin m.length,
        (((enc.eval (encPair encBits encBits (ek, [m[i]]))).bind fun ct =>
          (dec.eval (encPair encBits encBits (dk, ct))).map fun m' =>
            decide (m' ≠ [m[i]])) true).toReal := by
  induction m with
  | nil =>
    simp [encBitList, decCheckList]
  | cons b bs ih =>
    have hstep :
        (((encBitList enc ek (b :: bs)).bind fun cts =>
          (decCheckList dec dk (b :: bs) cts).map not) true).toReal ≤
        (((enc.eval (encPair encBits encBits (ek, [b]))).bind fun ct =>
          (dec.eval (encPair encBits encBits (dk, ct))).map fun m' =>
            decide (m' ≠ [b])) true).toReal +
        (((encBitList enc ek bs).bind fun cts =>
          (decCheckList dec dk bs cts).map not) true).toReal := by
      set μ1 := enc.eval (encPair encBits encBits (ek, [b]))
      set μ2 := encBitList enc ek bs
      set q2 : ENNReal := (μ2.bind fun cts => (decCheckList dec dk bs cts).map not) true
      have hcalc :
          ((encBitList enc ek (b :: bs)).bind fun cts =>
            (decCheckList dec dk (b :: bs) cts).map not) true =
          (μ1.bind fun ct => (dec.eval (encPair encBits encBits (dk, ct))).map
            fun m' => decide (m' ≠ [b])) true +
          (μ1.bind fun ct => (dec.eval (encPair encBits encBits (dk, ct))).map
            fun m' => decide (m' = [b])) true * q2 := by
        simp only [encBitList, PMF.bind_bind, PMF.bind_map, PMF.bind_apply]
        rw [← ENNReal.tsum_mul_right, ← tsum_add]
        refine tsum_congr fun ct => ?_
        rw [mul_assoc, ← mul_add]
        congr 1
        have hinner :
            (μ2.bind fun cts => (decCheckList dec dk (b :: bs) (ct :: cts)).map not) true =
            ((dec.eval (encPair encBits encBits (dk, ct))).map fun m' => decide (m' ≠ [b])) true +
            ((dec.eval (encPair encBits encBits (dk, ct))).map fun m' => decide (m' = [b])) true *
              q2 := by
          simp only [decCheckList, PMF.map_bind]
          rw [PMF.bind_comm, PMF.bind_apply, PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right,
            ← tsum_add]
          refine tsum_congr fun m' => ?_
          by_cases hm' : m' = [b]
          · simp only [hm', ↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false,
              zero_add, decide_true, q2]
          · simp only [hm', ↓reduceIte, pmf_map_pure, Bool.not_false, PMF.bind_const,
              PMF.pure_apply_self, mul_one, ne_eq, not_false_eq_true, decide_true, decide_false,
              Bool.true_eq_false, zero_mul, add_zero]
        simpa only [PMF.bind_apply, Function.comp_apply] using hinner
      have hle_enn :
          ((encBitList enc ek (b :: bs)).bind fun cts =>
            (decCheckList dec dk (b :: bs) cts).map not) true ≤
          (μ1.bind fun ct => (dec.eval (encPair encBits encBits (dk, ct))).map
            fun m' => decide (m' ≠ [b])) true + q2 := by
        rw [hcalc]
        gcongr
        calc _ ≤ 1 * q2 := mul_le_mul_of_nonneg_right (PMF.coe_le_one _ true) (zero_le)
          _ = q2 := one_mul q2
      have h1 : (μ1.bind fun ct => (dec.eval (encPair encBits encBits (dk, ct))).map
            fun m' => decide (m' ≠ [b])) true ≠ ⊤ := PMF.apply_ne_top _ _
      have h2 : q2 ≠ ⊤ := PMF.apply_ne_top _ _
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hle_enn).trans
        (le_of_eq (ENNReal.toReal_add h1 h2))
    have hsum :
        ∑ i : Fin (b :: bs).length,
          (((enc.eval (encPair encBits encBits (ek, [(b :: bs)[i]]))).bind fun ct =>
            (dec.eval (encPair encBits encBits (dk, ct))).map fun m' =>
              decide (m' ≠ [(b :: bs)[i]])) true).toReal =
        (((enc.eval (encPair encBits encBits (ek, [b]))).bind fun ct =>
          (dec.eval (encPair encBits encBits (dk, ct))).map fun m' =>
            decide (m' ≠ [b])) true).toReal +
        ∑ i : Fin bs.length,
          (((enc.eval (encPair encBits encBits (ek, [bs[i]]))).bind fun ct =>
            (dec.eval (encPair encBits encBits (dk, ct))).map fun m' =>
              decide (m' ≠ [bs[i]])) true).toReal :=
      Fin.sum_univ_succ (fun i : Fin (bs.length + 1) =>
        (((enc.eval (encPair encBits encBits (ek, [(b :: bs)[i]]))).bind fun ct =>
          (dec.eval (encPair encBits encBits (dk, ct))).map fun m' =>
            decide (m' ≠ [(b :: bs)[i]])) true).toReal)
    rw [hsum]
    linarith

/-- Product formula for `decCheckList`: summing `(decCheckList dec sk' (List.ofFn m) cts true)`
over all `m : BitString k` yields at most `1` for any fixed key `sk'` and ciphertext list `cts`. -/
theorem sum_decCheckList_le_one (dec : ClassicalQPT) (sk' : List Bool)
    (k : ℕ) (cts : List (List Bool)) :
    ∑ m : BitString k, (decCheckList dec sk' (List.ofFn m) cts true).toReal ≤ 1 := by
  by_cases hlen : k = cts.length
  · have hprod (m : BitString k) :
        (decCheckList dec sk' (List.ofFn m) cts true).toReal =
        ∏ i : Fin k, ((dec.eval (encPair encBits encBits (sk', cts[i.val]'(by omega))))
          [m i]).toReal := by
      have hgen : ∀ (n : ℕ) (f : Fin n → Bool) (cs : List (List Bool)) (hn : n = cs.length),
          (decCheckList dec sk' (List.ofFn f) cs true).toReal =
          ∏ i : Fin n, ((dec.eval (encPair encBits encBits (sk', cs[i.val]'(by omega))))
            [f i]).toReal := by
        intro n
        induction n with
        | zero =>
          intro f cs hn
          cases cs with
          | nil => simp [decCheckList]
          | cons _ _ => simp at hn
        | succ n ih =>
          intro f cs hn
          cases cs with
          | nil => simp at hn
          | cons c cs' =>
            rw [List.ofFn_succ, decCheckList, PMF.bind_apply, tsum_eq_single [f 0]]
            · simp only [↓reduceIte, ENNReal.toReal_mul, Fin.prod_univ_succ]
              congr 1
              exact ih (fun i => f i.succ) cs' (by simpa using hn)
            · intro m' hm'
              simp [hm']
      exact hgen k m cts hlen
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
      ((dec.eval (encPair encBits encBits (sk', cts[i.val]'(by omega)))) [b]).toReal)]
    have hle1 : ∀ i : Fin k,
        (∑ b : Bool, ((dec.eval (encPair encBits encBits (sk', cts[i.val]'(by omega))))
          [b]).toReal) ≤ 1 := fun i => by
      simpa [Fintype.sum_bool, add_comm] using
        pmf_eq_false_add_eq_true_le_one
          (dec.eval (encPair encBits encBits (sk', cts[i.val]'(by omega))))
    have hprod_le : ∀ s : Finset (Fin k),
        ∏ i ∈ s, ∑ b : Bool,
          ((dec.eval (encPair encBits encBits (sk', cts[i.val]'(by omega)))) [b]).toReal ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        calc _ ≤ 1 * 1 := mul_le_mul (hle1 a) ih
                (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
                (by norm_num)
          _ = 1 := one_mul 1
    exact hprod_le Finset.univ
  · have hzero (m : BitString k) : (decCheckList dec sk' (List.ofFn m) cts true).toReal = 0 := by
      have hlen' : (List.ofFn m).length ≠ cts.length := by simpa using hlen
      have hfalse : ∀ (ms : List Bool) (cs : List (List Bool)),
          ms.length ≠ cs.length → decCheckList dec sk' ms cs = PMF.pure false := by
        intro ms; induction ms with
        | nil => intro cs h; cases cs with | nil => exact absurd rfl h | cons _ _ => rfl
        | cons b bs ih =>
          intro cs h; cases cs with
          | nil => rfl
          | cons c cs' =>
            simp only [decCheckList, ih cs' (by simpa using h), ite_self]
            exact PMF.bind_const _ _
      rw [hfalse _ _ hlen']
      simp
    simp [hzero]

/-! ### Telescoping Hybrid Reduction Helper -/

/-- Helper: telescoping sum over `Fin K` of `f (i + 1) - f i` equals `f K - f 0`. -/
private theorem sum_fin_succ_sub (K : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin K, (f (i.val + 1) - f i.val) = f K - f 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- Helper: uniform expectation of a bounded real-valued Boolean kernel over `Fin K`. -/
private theorem uniform_fin_bind_toReal {K : ℕ} [NeZero K] (g : Fin K → PMF Bool) :
    (((PMF.uniformOfFintype (Fin K)).bind g) true).toReal =
      (1 / (K : ℝ)) * ∑ i : Fin K, (g i true).toReal := by
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ _), one_div]

/-- Telescoping reduction from a hybrid game sampling `j? ← sampleUniformInterval (K lam) (lam + 2)`
to negligibility of `|H lam 0 - H lam (K lam)|`. -/
theorem negligible_hybrid_gap {K : ℕ → ℕ}
    (hK_pt : ComputableInPolyTime K encUnary encUnary) (hK_ge : ∀ lam, 2 ≤ K lam)
    {H : ℕ → ℕ → ℝ} {F : ℕ → Bool → ℕ → PMF Bool} {game : ℕ → Bool → PMF Bool}
    (hgame : ∀ lam b, game lam b =
      (ProbComp.eval (ProbComp.sampleUniformInterval (K lam) (lam + 2))).bind fun j? =>
        F lam b (j?.getD 0))
    (hF_false : ∀ lam (i : Fin (K lam)), (F lam false i.val true).toReal = H lam i.val)
    (hF_true : ∀ lam (i : Fin (K lam)), (F lam true i.val true).toReal = H lam (i.val + 1))
    (hsec : Negligible fun lam =>
      Real.toNNReal |(game lam true true).toReal - (game lam false true).toReal|) :
    Negligible fun lam => Real.toNNReal |H lam 0 - H lam (K lam)| := by
  have hnegl_half : Negligible (fun lam => (1 / 2 : ℝ≥0) ^ lam) :=
    negligible_geometric (by norm_num)
  have hnegl_sum : Negligible (fun lam =>
      Real.toNNReal |(game lam true true).toReal - (game lam false true).toReal| +
      (1 / 2 : ℝ≥0) ^ lam) := hsec.add hnegl_half
  have hnegl_mul := hnegl_sum.mul_polynomiallyBounded hK_pt.polynomiallyBounded
  have hle : ∀ lam,
      Real.toNNReal |H lam 0 - H lam (K lam)| ≤
        (Real.toNNReal |(game lam true true).toReal - (game lam false true).toReal| +
          (1 / 2 : ℝ≥0) ^ lam) * (K lam : ℝ≥0) := fun lam => by
    have hKpos : 0 < K lam := by have := hK_ge lam; omega
    have : NeZero (K lam) := ⟨Nat.ne_of_gt hKpos⟩
    have herr_t := sampleUniformInterval_bind_error_le (K lam) (lam + 2)
      (fun o => F lam true (o.getD 0))
    have herr_f := sampleUniformInterval_bind_error_le (K lam) (lam + 2)
      (fun o => F lam false (o.getD 0))
    rw [← hgame lam true] at herr_t
    rw [← hgame lam false] at herr_f
    simp only [Option.getD_some] at herr_t herr_f
    have hut :
        (((PMF.uniformOfFintype (Fin (K lam))).bind fun i => F lam true i.val) true).toReal =
          (1 / (K lam : ℝ)) * ∑ i : Fin (K lam), H lam (i.val + 1) := by
      rw [uniform_fin_bind_toReal]; congr 1; exact Finset.sum_congr rfl fun i _ => hF_true lam i
    have huf :
        (((PMF.uniformOfFintype (Fin (K lam))).bind fun i => F lam false i.val) true).toReal =
          (1 / (K lam : ℝ)) * ∑ i : Fin (K lam), H lam i.val := by
      rw [uniform_fin_bind_toReal]; congr 1; exact Finset.sum_congr rfl fun i _ => hF_false lam i
    have htele :
        (((PMF.uniformOfFintype (Fin (K lam))).bind fun i => F lam true i.val) true).toReal -
        (((PMF.uniformOfFintype (Fin (K lam))).bind fun i => F lam false i.val) true).toReal =
          (1 / (K lam : ℝ)) * (H lam (K lam) - H lam 0) := by
      rw [hut, huf, ← mul_sub, ← Finset.sum_sub_distrib, sum_fin_succ_sub]
    have hdiff_le :
        |(1 / (K lam : ℝ)) * (H lam (K lam) - H lam 0)| ≤
          |(game lam true true).toReal - (game lam false true).toReal| + (1 / 2 : ℝ) ^ lam := by
      rw [← htele]
      have hpow2 : (1 / 2 : ℝ) ^ (lam + 2) + (1 / 2 : ℝ) ^ (lam + 2) ≤ (1 / 2 : ℝ) ^ lam := by
        have : (1 / 2 : ℝ) ^ (lam + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ lam := by ring
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ lam := by positivity
        linarith
      have h1 := abs_sub_le
        (((PMF.uniformOfFintype (Fin (K lam))).bind fun i => F lam true i.val) true).toReal
        (game lam true true).toReal
        (((PMF.uniformOfFintype (Fin (K lam))).bind fun i => F lam false i.val) true).toReal
      have h2 := abs_sub_le (game lam true true).toReal (game lam false true).toReal
        (((PMF.uniformOfFintype (Fin (K lam))).bind fun i => F lam false i.val) true).toReal
      rw [abs_sub_comm (game lam true true).toReal] at herr_t
      linarith
    have hKR : (0 : ℝ) < (K lam : ℝ) := by exact_mod_cast hKpos
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (K lam : ℝ)), one_div,
      inv_mul_le_iff₀ hKR] at hdiff_le
    rw [abs_sub_comm (H lam 0), ← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (abs_nonneg _), Real.coe_toNNReal _ (abs_nonneg _)]
    linarith
  intro deg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnegl_mul deg)
    (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall fun lam => mul_le_mul_of_nonneg_left (hle lam) zero_le)

end Papers.arxiv_2506_19542
