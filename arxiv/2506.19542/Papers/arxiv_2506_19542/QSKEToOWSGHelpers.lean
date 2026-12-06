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

public import Papers.arxiv_2506_19542.PrimitiveReductionsQuantum
public import Papers.arxiv_2506_19542.ObfFeed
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
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind

/-!
# Mixed-State One-Way State Generators from Quantum Symmetric-Key Encryption

This module constructs a mixed-state one-way state generator (`MixedOWSG`) from any adaptive
IND-CPA secure quantum symmetric-key encryption scheme (`QSKE`), supplying the `MixedOWSG`
component of `cor:QQQ_OWSG_EFI` (`TQC:MorYam24`, Section 5 of `arXiv:2506.19542`).

## Main definitions

* `Papers.arxiv_2506_19542.prepareBitsAt`: strict oracle PPT circuit applying Pauli `X` gates at
  an offset `off` according to a bit string `x`.
* `Papers.arxiv_2506_19542.xorRangeDevice`: exact density-matrix semantics of `prepareBitsAt`.
* `Papers.arxiv_2506_19542.QuantumChannelQPT.ofProbCompWithQ`: lifts a classical PPT program
  taking `(cls, q)` into a `QuantumChannelQPT` preserving the `q`-qubit input state untouched.

## Main results

* `Papers.arxiv_2506_19542.runWith_prepareBitsAt`: exact deterministic execution law for
  `prepareBitsAt` on an arbitrary `DeviceState`.
* `Papers.arxiv_2506_19542.QSKE.exists_mixedOWSG`: every `QSKE` yields a `MixedOWSG`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-! ### Shifted Bit-Flip State Preparation (`prepareBitsAt`) and Width-Aware Channel Lift -/

/-- Apply Pauli `X` gates on wires `off + idx` for all `idx < x.length` with `x[idx] = true`. -/
def prepareBitsAt (off : ℕ) (x : List Bool) : WordOracleComp DeviceOp Unit :=
  (fun _ => ()) <$> OracleComp.iterate x.length
    (fun idx => (fun _ => idx + 1) <$>
      (if x.getD idx false then DeviceProgram.gate (false, false, off + idx, []) else pure ())) 0

/-- `prepareBitsAt` is strict oracle PPT in unary `off` and bit string `x`. -/
theorem isOraclePPTOn_prepareBitsAt {α : Type} {enc : α ↪ List Bool}
    {off : α → ℕ} {x : α → List Bool}
    (hoff : ComputableInPolyTime off enc encUnary)
    (hx : ComputableInPolyTime x enc encBits) :
    IsOraclePPTOn (Operation := DeviceOp) enc encUnit (fun a => prepareBitsAt (off a) (x a)) := by
  unfold prepareBitsAt
  have ha := ComputableInPolyTime.fst enc encUnary
  have hidx := ComputableInPolyTime.snd enc encUnary
  have hstep_base : IsOraclePPTOn (Operation := DeviceOp) (encPair enc encUnary) encUnit
      (fun p : α × ℕ =>
        if (x p.1).getD p.2 false then
          DeviceProgram.gate (Operation := Empty) (false, false, off p.1 + p.2, [])
        else pure ()) := by
    have hbit : ComputableInPolyTime (fun p : α × ℕ => (x p.1).getD p.2 false)
        (encPair enc encUnary) encBool := by
      have hget : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.getD q.2 false)
          (encPair encBits encUnary) encBool := by fun_prop
      exact hget.comp ((hx.comp ha).prod hidx)
    refine IsOraclePPTOn.cond (Operation := DeviceOp) hbit ?_
      (ComputableInPolyTime.const ()).isOraclePPTOn
    refine isOraclePPTOn_gate_with ?_
    exact (ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.const false).prod
        (((hoff.comp ha).unary_add' hidx).prod (ComputableInPolyTime.const [])))
  have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair enc encUnary) encUnary
      (fun p : α × ℕ => (fun _ => p.2 + 1) <$>
        (if (x p.1).getD p.2 false then
          DeviceProgram.gate (Operation := Empty) (false, false, off p.1 + p.2, [])
        else pure ())) :=
    hstep_base.map_with (middle := encUnit) (f := fun p _ => p.2 + 1)
      ((hidx.comp (ComputableInPolyTime.fst (encPair enc encUnary) encUnit)).unary_add' (.const 1))
  have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
    (Operation := DeviceOp) (input := enc) (stateEncoding := encUnary)
    (count := fun a => (x a).length) (initial := fun _ => 0)
    (step := fun a idx => (fun _ => idx + 1) <$>
      (if (x a).getD idx false then
        DeviceProgram.gate (Operation := Empty) (false, false, off a + idx, [])
      else pure ()))
    (ComputableInPolyTime.length_bits.comp hx) (ComputableInPolyTime.const 0) hstep
    (growth := fun _ => 1) (PolyBounded.const 1)
    (fun a state next hnext => by
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      simp [encUnary_apply])
  exact hiter.map (ComputableInPolyTime.const ())

/-- Bitwise XOR mask applying `x` on the contiguous wire range `[off, off + x.length)`. -/
@[expose] def xorRangeBits {m : ℕ} (off : ℕ) (x : List Bool) (u : Fin m → Bool) : Fin m → Bool :=
  fun i => if off ≤ i.val ∧ i.val < off + x.length then u i ^^ x.getD (i.val - off) false else u i

/-- Coordinate evaluation of `xorRangeBits` at wire `i`. -/
theorem xorRangeBits_apply {m : ℕ} (off : ℕ) (x : List Bool) (u : Fin m → Bool) (i : Fin m) :
    xorRangeBits off x u i =
      if off ≤ i.val ∧ i.val < off + x.length then u i ^^ x.getD (i.val - off) false else u i :=
  rfl

/-- Applying `xorRangeBits` twice is the identity. -/
@[simp] theorem xorRangeBits_xorRangeBits {m : ℕ} (off : ℕ) (x : List Bool) (u : Fin m → Bool) :
    xorRangeBits off x (xorRangeBits off x u) = u := by
  funext i
  simp only [xorRangeBits]
  split_ifs
  · cases u i <;> cases x.getD (i.val - off) false <;> rfl
  · rfl

/-- Apply the involutive Pauli-`X` bit-flip mask `xorRangeBits off x` to a `DeviceState`. -/
noncomputable def xorRangeDevice {m : ℕ} (off : ℕ) (x : List Bool) (s : DeviceState m Unit Unit) :
    DeviceState m Unit Unit :=
  let eqv : ((Fin m → Bool) × Unit) ≃ ((Fin m → Bool) × Unit) :=
    { toFun := fun p => (xorRangeBits off x p.1, p.2)
      invFun := fun p => (xorRangeBits off x p.1, p.2)
      left_inv := fun ⟨u, a⟩ => Prod.ext (xorRangeBits_xorRangeBits off x u) rfl
      right_inv := fun ⟨u, a⟩ => Prod.ext (xorRangeBits_xorRangeBits off x u) rfl }
  { density := Matrix.reindex eqv eqv s.density
    isDensityMatrix := by
      refine ⟨?_, ?_⟩
      · simpa only [Matrix.reindex_apply] using s.isDensityMatrix.posSemidef.submatrix _
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact (Equiv.sum_comp eqv.symm (fun i => s.density i i)).trans
          s.isDensityMatrix.trace_eq_one
    serviceState := () }

/-- Density-matrix entry formula for `xorRangeDevice`. -/
@[simp] theorem xorRangeDevice_density {m : ℕ} (off : ℕ) (x : List Bool)
    (s : DeviceState m Unit Unit) (p q : (Fin m → Bool) × Unit) :
    (xorRangeDevice off x s).density p q =
      s.density (xorRangeBits off x p.1, p.2) (xorRangeBits off x q.1, q.2) := by
  rfl

/-- Executing `prepareBitsAt off x` on any `DeviceState` (`off + x.length ≤ m`) deterministically
applies `xorRangeDevice off x`. -/
theorem runWith_prepareBitsAt {m : ℕ} (off : ℕ) (x : List Bool) (h : off + x.length ≤ m)
    (s : DeviceState m Unit Unit) :
    ProbOracleComp.runWith (qHandler m) (prepareBitsAt off x) s =
      PMF.pure ((), xorRangeDevice off x s) := by
  have hloop : ∀ k (hk : k ≤ x.length),
      ProbOracleComp.runWith (qHandler m)
        (OracleComp.iterate k
          (fun idx => (fun _ => idx + 1) <$>
            (if x.getD idx false then DeviceProgram.gate (false, false, off + idx, [])
             else pure ())) 0) s =
      PMF.pure (k, xorRangeDevice off (x.take k) s) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, List.take_zero]
      congr 1; refine Prod.ext rfl (DeviceState.ext ?_ (Subsingleton.elim _ _))
      ext p q
      rw [xorRangeDevice_density]
      have h1 (u : Fin m → Bool) : xorRangeBits off [] u = u := by
        funext i; simp only [xorRangeBits, List.length_nil, add_zero]
        rw [ite_eq_right (by omega)]
      rw [h1 p.1, h1 q.1]
    | succ k ih =>
      intro hk
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.pure_bind,
        ProbOracleComp.runWith_map]
      have hlen_k : (x.take k).length = k := List.length_take_of_le (by omega)
      have hlen_s : (x.take (k + 1)).length = k + 1 := List.length_take_of_le hk
      have hget_take (j : ℕ) (hj : j < k) : (x.take k).getD j false = x.getD j false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
      have hget_take1 (j : ℕ) (hj : j < k + 1) :
          (x.take (k + 1)).getD j false = x.getD j false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
      by_cases hb : x.getD k false = true
      · rw [ite_eq_left hb, qHandler_eq, DeviceProgram.runWith_gate emptyOracle emptyService,
          pmf_map_pure]
        congr 1; dsimp only [Prod.map, id_eq]
        refine Prod.ext rfl (DeviceState.ext ?_ (Subsingleton.elim _ _))
        ext p q
        have hlt : off + k < m := by omega
        rw [density_instruction_not ⟨off + k, hlt⟩, xorRangeDevice_density, xorRangeDevice_density]
        have hupd (u : Fin m → Bool) :
            xorRangeBits off (x.take k) (Function.update u ⟨off + k, hlt⟩ (!u ⟨off + k, hlt⟩)) =
              xorRangeBits off (x.take (k + 1)) u := by
          funext i
          simp only [xorRangeBits, hlen_k, hlen_s]
          by_cases hik : i.val = off + k
          · have hi : i = ⟨off + k, hlt⟩ := Fin.ext hik
            have hnot : ¬ (off ≤ i.val ∧ i.val < off + k) := by omega
            have hyes : off ≤ i.val ∧ i.val < off + (k + 1) := by omega
            rw [ite_eq_right hnot, ite_eq_left hyes, hi, Function.update_self]
            have hsub : (⟨off + k, hlt⟩ : Fin m).val - off = k := by dsimp; omega
            rw [hsub, hget_take1 k (Nat.lt_succ_self k), hb]
            cases u ⟨off + k, hlt⟩ <;> rfl
          · have hne : i ≠ ⟨off + k, hlt⟩ := fun he => hik (congrArg Fin.val he)
            rw [Function.update_of_ne hne]
            by_cases h1 : off ≤ i.val ∧ i.val < off + k
            · have h2 : off ≤ i.val ∧ i.val < off + (k + 1) := ⟨h1.1, by omega⟩
              rw [ite_eq_left h1, ite_eq_left h2, hget_take _ (by omega), hget_take1 _ (by omega)]
            · have h2 : ¬ (off ≤ i.val ∧ i.val < off + (k + 1)) := by omega
              rw [ite_eq_right h1, ite_eq_right h2]
        rw [hupd p.1, hupd q.1]
      · have hbf : x.getD k false = false := Bool.eq_false_iff.mpr hb
        rw [ite_eq_right hb, ProbOracleComp.runWith_pure, pmf_map_pure]
        congr 1; dsimp only [Prod.map, id_eq]
        refine Prod.ext rfl (DeviceState.ext ?_ (Subsingleton.elim _ _))
        ext p q
        rw [xorRangeDevice_density, xorRangeDevice_density]
        have heq (u : Fin m → Bool) :
            xorRangeBits off (x.take k) u = xorRangeBits off (x.take (k + 1)) u := by
          funext i
          simp only [xorRangeBits, hlen_k, hlen_s]
          by_cases hik : i.val = off + k
          · have hnot : ¬ (off ≤ i.val ∧ i.val < off + k) := by omega
            have hyes : off ≤ i.val ∧ i.val < off + (k + 1) := by omega
            rw [ite_eq_right hnot, ite_eq_left hyes, show i.val - off = k by omega,
              hget_take1 k (Nat.lt_succ_self k), hbf, Bool.xor_false]
          · by_cases h1 : off ≤ i.val ∧ i.val < off + k
            · have h2 : off ≤ i.val ∧ i.val < off + (k + 1) := ⟨h1.1, by omega⟩
              rw [ite_eq_left h1, ite_eq_left h2, hget_take _ (by omega), hget_take1 _ (by omega)]
            · have h2 : ¬ (off ≤ i.val ∧ i.val < off + (k + 1)) := by omega
              rw [ite_eq_right h1, ite_eq_right h2]
        rw [heq p.1, heq q.1]
  rw [prepareBitsAt, ProbOracleComp.runWith_map, hloop x.length le_rfl, List.take_length,
    pmf_map_pure]
  rfl

/-- Lift a classical PPT computation `p : List Bool × ℕ → ProbComp (List Bool)` that observes both
the classical state and the current qubit register width `q` into a `QuantumChannelQPT` leaving
the quantum state untouched. -/
def QuantumChannelQPT.ofProbCompWithQ (p : List Bool × ℕ → ProbComp (List Bool))
    (hp : IsPPTOn (encPair encBits encUnary) encBits p) : QuantumChannelQPT where
  width _ q := q
  outWidth _ q := q
  program xq := ProbOracleComp.sample (p xq)
  polyTime_width := ComputableInPolyTime.snd encUnary encUnary
  polyTime_outWidth := ComputableInPolyTime.snd encUnary encUnary
  inWidth_le _ _ := le_rfl
  outWidth_le _ _ := le_rfl
  oraclePPT := hp.isOraclePPTOn

/-- Output width of `QuantumChannelQPT.ofProbCompWithQ` equals the input width `q`. -/
theorem QuantumChannelQPT.outWidth_ofProbCompWithQ
    (p : List Bool × ℕ → ProbComp (List Bool))
    (hp : IsPPTOn (encPair encBits encUnary) encBits p) (n q : ℕ) :
    (QuantumChannelQPT.ofProbCompWithQ p hp).outWidth n q = q := by rfl

/-- Exact evaluation semantics of `QuantumChannelQPT.ofProbCompWithQ` on the sigma state type. -/
theorem QuantumChannelQPT.eval_ofProbCompWithQ_sigma (p : List Bool × ℕ → ProbComp (List Bool))
    (hp : IsPPTOn (encPair encBits encUnary) encBits p) (x : List Bool) {q : ℕ}
    (ρ : QuantumState q) :
    ((QuantumChannelQPT.ofProbCompWithQ p hp).eval x ρ).map
        (fun r => (r.1, (⟨_, r.2⟩ : (n : ℕ) × QuantumState n))) =
      (ProbComp.eval (p (x, q))).map (fun y => (y, (⟨q, ρ⟩ : (n : ℕ) × QuantumState n))) := by
  rw [QuantumChannelQPT.eval_eq]
  simp only [ofProbCompWithQ, ProbOracleComp.runWith_sample, PMF.map_comp]
  congr 1; funext y
  change (y, (⟨q, (deviceToQuantumState (ρ.toDevice le_rfl)).traceSuffix le_rfl⟩ :
    (n : ℕ) × QuantumState n)) = (y, ⟨q, ρ⟩)
  rw [deviceToQuantumState_toDevice, QuantumState.traceSuffix_embedPrefix]

/-- Classical output in the support of `QuantumChannelQPT.ofProbCompWithQ` lies in the support of
`p (x, q)`. -/
theorem QuantumChannelQPT.mem_support_ofProbCompWithQ
    {p : List Bool × ℕ → ProbComp (List Bool)}
    {hp : IsPPTOn (encPair encBits encUnary) encBits p} {x out : List Bool} {q : ℕ}
    {ρ : QuantumState q}
    {ρ' : QuantumState ((QuantumChannelQPT.ofProbCompWithQ p hp).outWidth x.length q)}
    (h : (out, ρ') ∈ ((QuantumChannelQPT.ofProbCompWithQ p hp).eval x ρ).support) :
    out ∈ (ProbComp.eval (p (x, q))).support := by
  have h1 : (out, (⟨_, ρ'⟩ : (n : ℕ) × QuantumState n)) ∈
      (((QuantumChannelQPT.ofProbCompWithQ p hp).eval x ρ).map
        (fun r => (r.1, (⟨_, r.2⟩ : (n : ℕ) × QuantumState n)))).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨(out, ρ'), h, rfl⟩
  rw [QuantumChannelQPT.eval_ofProbCompWithQ_sigma, PMF.mem_support_map_iff] at h1
  obtain ⟨y, hy, heq⟩ := h1
  have hEq : y = out := congrArg Prod.fst heq
  rwa [← hEq]

/-- Packing a cast `QuantumState` into `(n : ℕ) × QuantumState n` removes the cast. -/
theorem sigma_mk_cast {a b : ℕ} (h : a = b) (ρ : QuantumState a) :
    (⟨b, ρ.cast h⟩ : (n : ℕ) × QuantumState n) = ⟨a, ρ⟩ := by
  subst h; rfl

/-! ### Quantum Register Lemmas for `QSKE.exists_mixedOWSG` -/

/-- Helper: `a ^^ b = false` implies `a = b`. -/
private theorem xor_eq_false_eq {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Helper: `a ^^ b = b` implies `a = false`. -/
private theorem xor_eq_right_eq_false {a b : Bool} (h : (a ^^ b) = b) : a = false := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Helper: trace out `[outW, outW + W_enc)` after running `S.enc` on `[outW, outW + w_e)`,
swapping `[0, q_ct)` with `[outW, outW + q_ct)`, and writing `|suf⟩` on `[Q_cap, Q_cap + S_len)`. -/
theorem traceSuffix_swap_xor_stateGen {Q_cap S_len W_enc w_e q_ct : ℕ}
    (hq_cap : q_ct ≤ Q_cap) (hq_w : q_ct ≤ w_e) (hw_e : w_e ≤ W_enc)
    (suf : List Bool) (hsuf : suf.length = S_len) (s_e : DeviceState w_e Unit Unit) :
    let outW := Q_cap + S_len
    let M := outW + W_enc
    let s1 := productDevice (off := outW) (w := w_e) (m := M) (by omega) s_e
      (QuantumState.zero (M - w_e))
    let s2 := permDevice (blockSwapEquiv 0 outW q_ct (by omega) (by omega) (Or.inl (by omega))) s1
    let s3 := xorRangeDevice Q_cap suf s2
    (deviceToQuantumState s3).traceSuffix (Nat.le_add_right outW W_enc) =
      (((deviceToQuantumState s_e).traceSuffix hq_w).embedPrefix hq_cap).tensor
        ((QuantumState.ofBits suf).cast hsuf) := by
  intro outW M s1 s2 s3
  ext u v
  rw [QuantumState.traceSuffix_density, QuantumState.tensor_density,
    QuantumState.embedPrefix_density, QuantumState.traceSuffix_density]
  simp only [partialTraceRight_apply, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, QuantumState.cast_density, QuantumState.ofBits_density,
    deviceToQuantumState_density, s3, xorRangeDevice_density, s2, permDevice_density, s1,
    productDevice_density, QuantumState.zero_density, pureState_apply, ket_apply]
  have hM_out : M - outW = W_enc := Nat.add_sub_cancel_left outW W_enc
  let ez : (Fin (M - outW) → Bool) ≃
      (Fin q_ct → Bool) × (Fin (w_e - q_ct) → Bool) × (Fin (W_enc - w_e) → Bool) :=
    { toFun := fun z =>
        (fun i => z ⟨i.val, by omega⟩,
         fun j => z ⟨q_ct + j.val, by omega⟩,
         fun k => z ⟨w_e + k.val, by omega⟩)
      invFun := fun t i =>
        if h1 : i.val < q_ct then t.1 ⟨i.val, h1⟩
        else if h2 : i.val < w_e then t.2.1 ⟨i.val - q_ct, by omega⟩
        else t.2.2 ⟨i.val - w_e, by omega⟩
      left_inv := fun z => by
        funext i
        by_cases h1 : i.val < q_ct
        · simp [h1]
        · by_cases h2 : i.val < w_e
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg z (Fin.ext (by dsimp; omega))
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg z (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨t1, t2, t3⟩ => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun k => ?_))
        · simp [i.isLt]
        · have h1 : ¬ (q_ct + j.val < q_ct) := by omega
          have h2 : q_ct + j.val < w_e := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg t2 (Fin.ext (by dsimp; omega))
        · have h1 : ¬ (w_e + k.val < q_ct) := by omega
          have h2 : ¬ (w_e + k.val < w_e) := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg t3 (Fin.ext (by dsimp; omega)) }
  let swapEq := blockSwapEquiv (m := M) 0 outW q_ct (by omega) (by omega) (Or.inl (by omega))
  let hwe : outW + w_e ≤ M := by omega
  have h1_eq (x : Fin outW → Bool) (z : Fin (M - outW) → Bool) :
      (splitBlock hwe (xorRangeBits Q_cap suf
        ((QuantumState.splitPrefix (Nat.le_add_right outW W_enc)).symm (x, z)) ∘ swapEq)).1 =
      (QuantumState.splitPrefix hq_w).symm
        ((QuantumState.splitPrefix hq_cap (QuantumState.splitAdd Q_cap S_len x).1).1, (ez z).2.1) :=
    by
    funext i
    simp only [splitBlock_apply, Equiv.coe_fn_mk, Function.comp_apply,
      xorRangeBits,
      QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
        QuantumState.splitAdd_apply, ez]
    by_cases hi : i.val < q_ct
    · have hsw_i : swapEq ⟨outW + i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        have h0 : ¬ (0 ≤ outW + i.val ∧ outW + i.val < 0 + q_ct) := by omega
        have h2 : outW ≤ outW + i.val ∧ outW + i.val < outW + q_ct := by omega
        simp only [swapEq, blockSwapEquiv_apply, h0, h2, and_self, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
      have h3 : ¬ (Q_cap ≤ i.val ∧ i.val < Q_cap + suf.length) := by omega
      have h4 : i.val < outW := by omega
      simp only [hsw_i, h3, h4, hi, ↓reduceIte, ↓reduceDIte]
      exact congrArg x (Fin.ext rfl)
    · have hsw_i : swapEq ⟨outW + i.val, by omega⟩ = ⟨outW + i.val, by omega⟩ := by
        have h0 : ¬ (0 ≤ outW + i.val ∧ outW + i.val < 0 + q_ct) := by omega
        have h2 : ¬ (outW ≤ outW + i.val ∧ outW + i.val < outW + q_ct) := by omega
        simp only [swapEq, blockSwapEquiv_apply, h0, h2, ↓reduceDIte]
      have h3 : ¬ (Q_cap ≤ outW + i.val ∧ outW + i.val < Q_cap + suf.length) := by omega
      have h4 : ¬ (outW + i.val < outW) := by omega
      simp only [hsw_i, h3, h4, hi, ↓reduceIte, ↓reduceDIte]
      exact congrArg z (Fin.ext (by dsimp; omega))
  have h2_iff (x : Fin outW → Bool) (z : Fin (M - outW) → Bool) :
      ((splitBlock hwe (xorRangeBits Q_cap suf
        ((QuantumState.splitPrefix (Nat.le_add_right outW W_enc)).symm (x, z)) ∘ swapEq)).2 =
          fun _ => false) ↔
      ((ez z).1 = (fun _ => false) ∧ (ez z).2.2 = (fun _ => false) ∧
       (QuantumState.splitPrefix hq_cap (QuantumState.splitAdd Q_cap S_len x).1).2 =
         (fun _ => false) ∧
       (QuantumState.splitAdd Q_cap S_len x).2 ∘ Fin.cast hsuf =
         (fun i : Fin suf.length => suf[i])) := by
    constructor
    · intro hz2
      refine ⟨funext fun i => ?_, funext fun k => ?_, funext fun j => ?_, funext fun i => ?_⟩
      · have h := congrFun hz2 ⟨i.val, by omega⟩
        have hlt : i.val < outW := by omega
        have hsw_i : swapEq ⟨i.val, by omega⟩ = ⟨outW + i.val, by omega⟩ := by
          have hb1 : 0 ≤ i.val ∧ i.val < 0 + q_ct := by omega
          simp only [swapEq, blockSwapEquiv_apply, hb1, and_self, ↓reduceDIte]
          exact Fin.ext (by simp)
        simp only [splitBlock_apply, Equiv.coe_fn_mk, Function.comp_apply,
          hlt, ↓reduceIte, hsw_i,
          xorRangeBits, QuantumState.splitPrefix_symm_apply,
            ez] at h ⊢
        have hnx : ¬ (Q_cap ≤ outW + i.val ∧ outW + i.val < Q_cap + suf.length) := by omega
        have hno : ¬ (outW + i.val < outW) := by omega
        simp only [hnx, hno, ↓reduceIte, ↓reduceDIte] at h
        convert h using 2; exact Fin.ext (by dsimp; omega)
      · have h := congrFun hz2 ⟨outW + k.val, by omega⟩
        have hlt : ¬ (outW + k.val < outW) := by omega
        have hsw_k : swapEq ⟨outW + k.val + w_e, by omega⟩ = ⟨outW + k.val + w_e, by omega⟩ := by
          have hb1 : ¬ (0 ≤ outW + k.val + w_e ∧ outW + k.val + w_e < 0 + q_ct) := by omega
          have hb2 : ¬ (outW ≤ outW + k.val + w_e ∧ outW + k.val + w_e < outW + q_ct) := by omega
          simp only [swapEq, blockSwapEquiv_apply, hb1, hb2, ↓reduceDIte]
        simp only [splitBlock_apply, Equiv.coe_fn_mk, Function.comp_apply,
          hlt, ↓reduceIte, hsw_k,
          xorRangeBits, QuantumState.splitPrefix_symm_apply,
            ez] at h ⊢
        have hnx : ¬ (Q_cap ≤ outW + k.val + w_e ∧ outW + k.val + w_e < Q_cap + suf.length) := by
          omega
        have hno : ¬ (outW + k.val + w_e < outW) := by omega
        simp only [hnx, hno, ↓reduceIte, ↓reduceDIte] at h
        convert h using 2; exact Fin.ext (by dsimp; omega)
      · have h := congrFun hz2 ⟨q_ct + j.val, by omega⟩
        have hlt : q_ct + j.val < outW := by omega
        have hsw_j : swapEq ⟨q_ct + j.val, by omega⟩ = ⟨q_ct + j.val, by omega⟩ := by
          have hb1 : ¬ (0 ≤ q_ct + j.val ∧ q_ct + j.val < 0 + q_ct) := by omega
          have hb2 : ¬ (outW ≤ q_ct + j.val ∧ q_ct + j.val < outW + q_ct) := by omega
          simp only [swapEq, blockSwapEquiv_apply, hb1, hb2, ↓reduceDIte]
        simp only [splitBlock_apply, Function.comp_apply,
          hlt, ↓reduceIte, hsw_j,
          xorRangeBits, QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
            QuantumState.splitAdd_apply]
          at h ⊢
        have hnx : ¬ (Q_cap ≤ q_ct + j.val ∧ q_ct + j.val < Q_cap + suf.length) := by omega
        simp only [hnx, ↓reduceIte, ↓reduceDIte] at h
        exact h
      · have h := congrFun hz2 ⟨Q_cap + i.val, by omega⟩
        have hlt : Q_cap + i.val < outW := by omega
        have hsw_i : swapEq ⟨Q_cap + i.val, by omega⟩ = ⟨Q_cap + i.val, by omega⟩ := by
          have hb1 : ¬ (0 ≤ Q_cap + i.val ∧ Q_cap + i.val < 0 + q_ct) := by omega
          have hb2 : ¬ (outW ≤ Q_cap + i.val ∧ Q_cap + i.val < outW + q_ct) := by omega
          simp only [swapEq, blockSwapEquiv_apply, hb1, hb2, ↓reduceDIte]
        simp only [splitBlock_apply, Function.comp_apply,
          hlt, ↓reduceIte, hsw_i,
          xorRangeBits, QuantumState.splitPrefix_symm_apply,
            QuantumState.splitAdd_apply]
          at h ⊢
        have hnx : Q_cap ≤ Q_cap + i.val ∧ Q_cap + i.val < Q_cap + suf.length := by omega
        simp only [hnx, and_self, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left] at h
        have hget : suf.getD i.val false = suf[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]; rfl
        rw [hget] at h
        have hxb : x ⟨Q_cap + i.val, hlt⟩ = suf[i] := xor_eq_false_eq h
        convert hxb using 2
        exact Fin.ext rfl
    · rintro ⟨hz1, hz3, hpad, hsuf_eq⟩
      funext j
      simp only [splitBlock_apply, Function.comp_apply,
        xorRangeBits,
        QuantumState.splitPrefix_symm_apply]
      by_cases hj1 : j.val < q_ct
      · have hlt : j.val < outW := by omega
        have hsw_j : swapEq ⟨j.val, by omega⟩ = ⟨outW + j.val, by omega⟩ := by
          have hb1 : 0 ≤ j.val ∧ j.val < 0 + q_ct := by omega
          simp only [swapEq, blockSwapEquiv_apply, hb1, and_self, ↓reduceDIte]
          exact Fin.ext (by simp)
        have hnx : ¬ (Q_cap ≤ outW + j.val ∧ outW + j.val < Q_cap + suf.length) := by omega
        have hno : ¬ (outW + j.val < outW) := by omega
        simp only [hlt, ↓reduceIte, hsw_j, hnx, hno, ↓reduceDIte]
        have h1 := congrFun hz1 ⟨j.val, hj1⟩
        simp only [ez, Equiv.coe_fn_mk] at h1
        convert h1 using 2; exact Fin.ext (by dsimp; omega)
      · by_cases hj2 : j.val < Q_cap
        · have hlt : j.val < outW := by omega
          have hsw_j : swapEq ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := by
            have hb1 : ¬ (0 ≤ j.val ∧ j.val < 0 + q_ct) := by omega
            have hb2 : ¬ (outW ≤ j.val ∧ j.val < outW + q_ct) := by omega
            simp only [swapEq, blockSwapEquiv_apply, hb1, hb2, ↓reduceDIte]
          have hnx : ¬ (Q_cap ≤ j.val ∧ j.val < Q_cap + suf.length) := by omega
          simp only [hlt, ↓reduceIte, hsw_j, hnx, ↓reduceDIte]
          have hp := congrFun hpad ⟨j.val - q_ct, by omega⟩
          simp only [QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply] at hp
          convert hp using 2; exact Fin.ext (by dsimp; omega)
        · by_cases hj3 : j.val < outW
          · have hsw_j : swapEq ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := by
              have hb1 : ¬ (0 ≤ j.val ∧ j.val < 0 + q_ct) := by omega
              have hb2 : ¬ (outW ≤ j.val ∧ j.val < outW + q_ct) := by omega
              simp only [swapEq, blockSwapEquiv_apply, hb1, hb2, ↓reduceDIte]
            have hnx : Q_cap ≤ j.val ∧ j.val < Q_cap + suf.length := by omega
            simp only [hj3, ↓reduceIte, hsw_j, hnx, and_self, ↓reduceDIte]
            have hsi := congrFun hsuf_eq ⟨j.val - Q_cap, by omega⟩
            simp only [Function.comp_apply, QuantumState.splitAdd_apply] at hsi
            have hget : suf.getD (j.val - Q_cap) false = suf[j.val - Q_cap]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
            rw [hget]
            have hx_eq : x ⟨j.val, hj3⟩ = suf[j.val - Q_cap]'(by omega) := by
              convert hsi using 2; exact Fin.ext (by dsimp; omega)
            rw [hx_eq, Bool.xor_self]
          · have hsw_j : swapEq ⟨j.val + w_e, by omega⟩ = ⟨j.val + w_e, by omega⟩ := by
              have hb1 : ¬ (0 ≤ j.val + w_e ∧ j.val + w_e < 0 + q_ct) := by omega
              have hb2 : ¬ (outW ≤ j.val + w_e ∧ j.val + w_e < outW + q_ct) := by omega
              simp only [swapEq, blockSwapEquiv_apply, hb1, hb2, ↓reduceDIte]
            have hnx : ¬ (Q_cap ≤ j.val + w_e ∧ j.val + w_e < Q_cap + suf.length) := by omega
            have hno : ¬ (j.val + w_e < outW) := by omega
            simp only [hj3, ↓reduceIte, hsw_j, hnx, hno, ↓reduceDIte]
            have hk := congrFun hz3 ⟨j.val - outW, by omega⟩
            simp only [ez, Equiv.coe_fn_mk] at hk
            convert hk using 2; exact Fin.ext (by dsimp; omega)
  rw [← Equiv.sum_comp ez.symm]
  dsimp only [swapEq] at h1_eq h2_iff
  simp only [h1_eq, h2_iff, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hz1_sum : ∀ f : (Fin q_ct → Bool) → ℂ,
      (∀ z1, z1 ≠ (fun _ => false) → f z1 = 0) → ∑ z1, f z1 = f (fun _ => false) :=
    fun f hf => Finset.sum_eq_single (fun _ => false) (fun b _ hb => hf b hb) (by simp)
  rw [hz1_sum _ (fun z1 hz1 => Finset.sum_eq_zero fun z2 _ => Finset.sum_eq_zero fun z3 _ => by
    simp [hz1])]
  simp only [true_and]
  have hz3_sum (z2 : Fin (w_e - q_ct) → Bool) :
      (∑ z3 : Fin (W_enc - w_e) → Bool,
        s_e.density ((QuantumState.splitPrefix hq_w).symm
            ((QuantumState.splitPrefix hq_cap (QuantumState.splitAdd Q_cap S_len u).1).1, z2), ())
          ((QuantumState.splitPrefix hq_w).symm
            ((QuantumState.splitPrefix hq_cap (QuantumState.splitAdd Q_cap S_len v).1).1, z2), ()) *
          ((if z3 = (fun _ => false) ∧
              (QuantumState.splitPrefix hq_cap (QuantumState.splitAdd Q_cap S_len u).1).2 =
                (fun _ => false) ∧
              (QuantumState.splitAdd Q_cap S_len u).2 ∘ Fin.cast hsuf =
                (fun i : Fin suf.length => suf[i]) then (1 : ℂ) else 0) *
           star (if z3 = (fun _ => false) ∧
              (QuantumState.splitPrefix hq_cap (QuantumState.splitAdd Q_cap S_len v).1).2 =
                (fun _ => false) ∧
              (QuantumState.splitAdd Q_cap S_len v).2 ∘ Fin.cast hsuf =
                (fun i : Fin suf.length => suf[i]) then (1 : ℂ) else 0))) =
      s_e.density ((QuantumState.splitPrefix hq_w).symm
          ((QuantumState.splitPrefix hq_cap (QuantumState.splitAdd Q_cap S_len u).1).1, z2), ())
        ((QuantumState.splitPrefix hq_w).symm
          ((QuantumState.splitPrefix hq_cap (QuantumState.splitAdd Q_cap S_len v).1).1, z2), ()) *
        ((if (QuantumState.splitPrefix hq_cap (QuantumState.splitAdd Q_cap S_len u).1).2 =
              (fun _ => false) ∧
            (QuantumState.splitAdd Q_cap S_len u).2 ∘ Fin.cast hsuf =
              (fun i : Fin suf.length => suf[i]) then (1 : ℂ) else 0) *
         star (if (QuantumState.splitPrefix hq_cap (QuantumState.splitAdd Q_cap S_len v).1).2 =
              (fun _ => false) ∧
            (QuantumState.splitAdd Q_cap S_len v).2 ∘ Fin.cast hsuf =
              (fun i : Fin suf.length => suf[i]) then (1 : ℂ) else 0)) := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro z3 _ hz3; simp [hz3]
    · simp
  simp_rw [hz3_sum, ← Finset.sum_mul]
  by_cases hu1 : (QuantumState.splitPrefix hq_cap (QuantumState.splitAdd Q_cap S_len u).1).2 =
      fun _ => false <;>
    by_cases hu2 : (QuantumState.splitAdd Q_cap S_len u).2 ∘ Fin.cast hsuf =
      (fun i : Fin suf.length => suf[i]) <;>
    by_cases hv1 : (QuantumState.splitPrefix hq_cap (QuantumState.splitAdd Q_cap S_len v).1).2 =
      fun _ => false <;>
    by_cases hv2 : (QuantumState.splitAdd Q_cap S_len v).2 ∘ Fin.cast hsuf =
      (fun i : Fin suf.length => suf[i]) <;>
    simp [hu1, hu2, hv1, hv2]

/-- Casting the right factor of a tensor product inside `toDevice` leaves the `DeviceState`
unchanged. -/
theorem toDevice_tensor_cast_right {q₁ q₂ q₂' m : ℕ} (h : q₂ = q₂')
    (h1 : q₁ + q₂ ≤ m) (h2 : q₁ + q₂' ≤ m) (ρ : QuantumState q₁) (σ : QuantumState q₂) :
    (ρ.tensor (σ.cast h)).toDevice h2 = (ρ.tensor σ).toDevice h1 := by
  subst h; rfl

/-- Applying `xorRangeDevice Q_cap suf` to `((ct.embedPrefix hq).tensor (ofBits suf)).toDevice`
uncomputes `|suf⟩` back to `|0⟩`, yielding `ct.toDevice`. -/
theorem xorRangeDevice_uncompute_suffix {q_ct Q_cap M : ℕ} (hq : q_ct ≤ Q_cap)
    (suf : List Bool) (hM : Q_cap + suf.length ≤ M) (ct : QuantumState q_ct) :
    xorRangeDevice Q_cap suf
      (((ct.embedPrefix hq).tensor (QuantumState.ofBits suf)).toDevice hM) =
      ct.toDevice (by omega) := by
  apply DeviceState.ext
  · ext p q
    rw [xorRangeDevice_density, QuantumState.toDevice_density, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, QuantumState.embedPrefix_density,
      QuantumState.tensor_density, QuantumState.embedPrefix_density, QuantumState.ofBits_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
    have h1 (u : Fin M → Bool) :
        (QuantumState.splitPrefix hq
          (QuantumState.splitAdd Q_cap suf.length
            (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf u)).1).1).1 =
        (QuantumState.splitPrefix (by omega : q_ct ≤ M) u).1 := by
      funext i
      simp only [QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply, xorRangeBits,
        Fin.val_castLE, Fin.val_castAdd]
      rw [ite_eq_right (by have := i.isLt; omega)]
      exact congrArg u (Fin.ext rfl)
    have h2 (u : Fin M → Bool) :
        ((QuantumState.splitPrefix hq
            (QuantumState.splitAdd Q_cap suf.length
              (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf u)).1).1).2 =
            (fun _ => false) ∧
         (QuantumState.splitAdd Q_cap suf.length
            (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf u)).1).2 =
            (fun i : Fin suf.length => suf[i]) ∧
         (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf u)).2 = (fun _ => false)) ↔
        (QuantumState.splitPrefix (by omega : q_ct ≤ M) u).2 = (fun _ => false) := by
      constructor
      · rintro ⟨ha, hb, hc⟩
        funext i
        by_cases h1' : q_ct + i.val < Q_cap
        · have h := congrFun ha ⟨i.val, by omega⟩
          simp only [QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply, xorRangeBits,
            Fin.val_castLE, Fin.val_castAdd] at h ⊢
          rw [ite_eq_right (by omega)] at h; exact h
        · by_cases h2' : q_ct + i.val < Q_cap + suf.length
          · have h := congrFun hb ⟨q_ct + i.val - Q_cap, by omega⟩
            simp only [QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply, xorRangeBits,
              Fin.val_castLE, Fin.val_natAdd] at h ⊢
            have hy : Q_cap ≤ Q_cap + (q_ct + i.val - Q_cap) ∧
                Q_cap + (q_ct + i.val - Q_cap) < Q_cap + suf.length := by omega
            rw [ite_eq_left hy, Nat.add_sub_cancel_left] at h
            have hget : suf.getD (q_ct + i.val - Q_cap) false =
                suf[q_ct + i.val - Q_cap]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
            rw [hget] at h
            have hidx : (Fin.castLE hM (Fin.natAdd Q_cap ⟨q_ct + i.val - Q_cap, by omega⟩) :
                Fin M) = ⟨q_ct + i.val, by omega⟩ := Fin.ext (by simp; omega)
            rw [hidx] at h
            exact xor_eq_right_eq_false h
          · have h := congrFun hc ⟨q_ct + i.val - (Q_cap + suf.length), by omega⟩
            simp only [QuantumState.splitPrefix_apply, xorRangeBits] at h ⊢
            rw [ite_eq_right (by omega)] at h
            convert h using 2; exact Fin.ext (by dsimp; omega)
      · intro hu
        refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
        · simp only [QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply, xorRangeBits,
            Fin.val_castLE, Fin.val_castAdd]
          rw [ite_eq_right (by have := i.isLt; omega)]
          simpa [QuantumState.splitPrefix_apply] using congrFun hu ⟨i.val, by omega⟩
        · simp only [QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply, xorRangeBits,
            Fin.val_castLE, Fin.val_natAdd]
          have hy : Q_cap ≤ Q_cap + i.val ∧ Q_cap + i.val < Q_cap + suf.length := by
            have := i.isLt; omega
          rw [ite_eq_left hy, Nat.add_sub_cancel_left]
          have hz := congrFun hu ⟨Q_cap - q_ct + i.val, by have := i.isLt; omega⟩
          simp only [QuantumState.splitPrefix_apply] at hz
          have hidx : (Fin.castLE hM (Fin.natAdd Q_cap i) : Fin M) =
              ⟨q_ct + (Q_cap - q_ct + i.val), by have := i.isLt; omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hidx, hz, Bool.false_xor]
          simp [List.getD_eq_getElem?_getD]
        · simp only [QuantumState.splitPrefix_apply, xorRangeBits]
          rw [ite_eq_right (by omega)]
          have hz := congrFun hu ⟨Q_cap + suf.length - q_ct + i.val, by have := i.isLt; omega⟩
          simp only [QuantumState.splitPrefix_apply] at hz
          convert hz using 2; exact Fin.ext (by dsimp; omega)
    rw [h1 p.1, h1 q.1]
    simp only [Fin.getElem_fin]
    have h2' (u : Fin M → Bool) :
        ((QuantumState.splitPrefix hq
            (QuantumState.splitAdd Q_cap suf.length
              (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf u)).1).1).2 =
            (fun _ => false) ∧
         (QuantumState.splitAdd Q_cap suf.length
            (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf u)).1).2 =
            (fun i : Fin suf.length => suf[i.val]) ∧
         (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf u)).2 = (fun _ => false)) ↔
        (QuantumState.splitPrefix (by omega : q_ct ≤ M) u).2 = (fun _ => false) := h2 u
    by_cases hp : (QuantumState.splitPrefix (by omega : q_ct ≤ M) p.1).2 = fun _ => false <;>
      by_cases hq' : (QuantumState.splitPrefix (by omega : q_ct ≤ M) q.1).2 = fun _ => false
    · have hp' := (h2' p.1).mpr hp; have hq'' := (h2' q.1).mpr hq'
      simp [hp, hq', hp'.1, hp'.2.1, hp'.2.2, hq''.1, hq''.2.1, hq''.2.2]
    · have hq'' := mt (h2' q.1).mp hq'
      by_cases h1' : (QuantumState.splitPrefix hq
          (QuantumState.splitAdd Q_cap suf.length
            (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf q.1)).1).1).2 = fun _ => false
      · by_cases h2a : (QuantumState.splitAdd Q_cap suf.length
            (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf q.1)).1).2 =
            (fun i : Fin suf.length => suf[i.val])
        · have h3' : (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf q.1)).2 ≠
              fun _ => false := fun h3 => hq'' ⟨h1', h2a, h3⟩
          simp [hq', h3']
        · simp [hq', h2a]
      · simp [hq', h1']
    · have hp' := mt (h2' p.1).mp hp
      by_cases h1' : (QuantumState.splitPrefix hq
          (QuantumState.splitAdd Q_cap suf.length
            (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf p.1)).1).1).2 = fun _ => false
      · by_cases h2a : (QuantumState.splitAdd Q_cap suf.length
            (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf p.1)).1).2 =
            (fun i : Fin suf.length => suf[i.val])
        · have h3' : (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf p.1)).2 ≠
              fun _ => false := fun h3 => hp' ⟨h1', h2a, h3⟩
          simp [hp, h3']
        · simp [hp, h2a]
      · simp [hp, h1']
    · have hp' := mt (h2' p.1).mp hp
      by_cases h1' : (QuantumState.splitPrefix hq
          (QuantumState.splitAdd Q_cap suf.length
            (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf p.1)).1).1).2 = fun _ => false
      · by_cases h2a : (QuantumState.splitAdd Q_cap suf.length
            (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf p.1)).1).2 =
            (fun i : Fin suf.length => suf[i.val])
        · have h3' : (QuantumState.splitPrefix hM (xorRangeBits Q_cap suf p.1)).2 ≠
              fun _ => false := fun h3 => hp' ⟨h1', h2a, h3⟩
          simp [hp, h3']
        · simp [hp, h2a]
      · simp [hp, h1']
  · rfl

/-- Embed a `q`-qubit state `σ` at offset `off` inside an `m`-qubit register (`off + q ≤ m`),
with all other wires in `|0⟩`. -/
noncomputable def embedBlockState {off q m : ℕ} (h : off + q ≤ m)
    (σ : QuantumState q) : QuantumState m :=
  deviceToQuantumState (productDevice h (σ.toDevice le_rfl) (QuantumState.zero (m - q)))

/-- Entry formula for `embedBlockState`. -/
theorem embedBlockState_density {off q m : ℕ} (h : off + q ≤ m)
    (σ : QuantumState q) (u v : Fin m → Bool) :
    (embedBlockState h σ).density u v =
      σ.density (splitBlock h u).1 (splitBlock h v).1 *
        ((if (splitBlock h u).2 = fun _ => false then (1 : ℂ) else 0) *
         star (if (splitBlock h v).2 = fun _ => false then (1 : ℂ) else 0)) := by
  simp only [embedBlockState, deviceToQuantumState_density, productDevice_density,
    QuantumState.toDevice_density, QuantumState.embedPrefix_density, Matrix.reindex_apply,
    Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, QuantumState.zero_density,
    pureState_apply, ket_apply]
  have h0 (z : Fin (q - q) → Bool) : z = fun _ => false :=
    funext fun i => Fin.elim0 (Nat.sub_self q ▸ i)
  have h1 (z : Fin q → Bool) : (QuantumState.splitPrefix (le_rfl : q ≤ q) z).1 = z := rfl
  simp [h0, h1]

/-- Arithmetic helper: `a < b` and `c < d` imply `a * d + c < b * d`. -/
private theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < b) (hc : c < d) : a * d + c < b * d := by
  calc a * d + c < a * d + d := Nat.add_lt_add_left hc _
    _ = (a + 1) * d := by ring
    _ ≤ b * d := Nat.mul_le_mul_right d ha

private theorem xor_eq_false_imp_eq {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

/-- Rearrange-loop step invariant: after `r ≤ k` iterations of moving `ct_i` from `[i * q_ct, ...)`
to `[q_fin + i * outW0, ...)` and writing `suf_i` on `[q_fin + i * outW0 + Q0, ...)`, the device
state has exact closed-form density entries. -/
theorem rearrange_loop_density {k q_ct Q0 S0 outW0 q_fin M : ℕ}
    (houtW0 : Q0 + S0 = outW0) (hq_fin : k * q_ct + q_ct = q_fin)
    (hq_cap : q_ct ≤ Q0) (hM : q_fin + k * outW0 ≤ M)
    (cts : Fin k → QuantumState q_ct) (ctStar : QuantumState q_ct)
    (sufs : Fin k → List Bool) (hsufs : ∀ i, (sufs i).length = S0)
    (sufOfIdx : ℕ → List Bool) (hsufOfIdx : ∀ i : Fin k, sufOfIdx i.val = sufs i) :
    let initDev : DeviceState M Unit Unit :=
      ((QuantumState.tensorTuple cts).tensor ctStar).toDevice (by omega)
    ∀ r (_hr : r ≤ k),
      ∃ s_r : DeviceState M Unit Unit,
        ProbOracleComp.runWith (qHandler M)
          (OracleComp.iterate r
            (fun idx => do
              swapBlock (idx * q_ct) (q_fin + idx * outW0) q_ct
              prepareBitsAt (q_fin + idx * outW0 + Q0) (sufOfIdx idx)
              pure (idx + 1)) 0) initDev = PMF.pure (r, s_r) ∧
        ∀ p q : (Fin M → Bool) × Unit,
          s_r.density p q =
            (∏ i : Fin k, (cts i).density
              (fun j : Fin q_ct =>
                p.1 ⟨(if i.val < r then q_fin + i.val * outW0 else i.val * q_ct) + j.val,
                  by
                    split_ifs
                    · have := mul_add_lt_mul i.isLt (by omega : j.val < outW0); omega
                    · have := mul_add_lt_mul i.isLt j.isLt; omega⟩)
              (fun j : Fin q_ct =>
                q.1 ⟨(if i.val < r then q_fin + i.val * outW0 else i.val * q_ct) + j.val,
                  by
                    split_ifs
                    · have := mul_add_lt_mul i.isLt (by omega : j.val < outW0); omega
                    · have := mul_add_lt_mul i.isLt j.isLt; omega⟩)) *
            ctStar.density
              (fun j : Fin q_ct => p.1 ⟨k * q_ct + j.val, by have := j.isLt; omega⟩)
              (fun j : Fin q_ct => q.1 ⟨k * q_ct + j.val, by have := j.isLt; omega⟩) *
            ((if (∀ a : Fin M,
                (a.val < r * q_ct → p.1 a = false) ∧
                (∀ i : Fin k, i.val < r →
                  (q_fin + i.val * outW0 + q_ct ≤ a.val → a.val < q_fin + i.val * outW0 + Q0 →
                    p.1 a = false) ∧
                  (∀ (_h1 : q_fin + i.val * outW0 + Q0 ≤ a.val)
                    (_h2 : a.val < q_fin + (i.val + 1) * outW0),
                    p.1 a = (sufs i)[a.val - (q_fin + i.val * outW0 + Q0)]'(by
                      rw [hsufs]; have : (i.val + 1) * outW0 = i.val * outW0 + outW0 := by ring
                      omega))) ∧
                (q_fin + r * outW0 ≤ a.val → p.1 a = false))
              then (1 : ℂ) else 0) *
             star (if (∀ a : Fin M,
                (a.val < r * q_ct → q.1 a = false) ∧
                (∀ i : Fin k, i.val < r →
                  (q_fin + i.val * outW0 + q_ct ≤ a.val → a.val < q_fin + i.val * outW0 + Q0 →
                    q.1 a = false) ∧
                  (∀ (_h1 : q_fin + i.val * outW0 + Q0 ≤ a.val)
                    (_h2 : a.val < q_fin + (i.val + 1) * outW0),
                    q.1 a = (sufs i)[a.val - (q_fin + i.val * outW0 + Q0)]'(by
                      rw [hsufs]; have : (i.val + 1) * outW0 = i.val * outW0 + outW0 := by ring
                      omega))) ∧
                (q_fin + r * outW0 ≤ a.val → q.1 a = false))
              then (1 : ℂ) else 0)) := by
  intro initDev r
  induction r with
  | zero =>
    intro _
    refine ⟨initDev, by simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure], fun p q => ?_⟩
    simp only [initDev, QuantumState.toDevice_density, QuantumState.embedPrefix_density,
      QuantumState.tensor_density, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, tensorTuple_density, QuantumState.zero_density, pureState_apply,
      ket_apply, Nat.not_lt_zero, ↓reduceIte, zero_mul, add_zero, IsEmpty.forall_iff,
      implies_true, true_and]
    have hq_le : k * q_ct + q_ct ≤ M := by omega
    have hsplit (u : Fin M → Bool) :
        ((QuantumState.splitPrefix hq_le u).2 = fun _ => false) ↔
        (∀ a : Fin M, q_fin ≤ a.val → u a = false) := by
      constructor
      · intro h a ha
        simpa [QuantumState.splitPrefix_apply,
          show k * q_ct + q_ct + (a.val - (k * q_ct + q_ct)) = a.val
          by omega] using congrFun h ⟨a.val - (k * q_ct + q_ct), by omega⟩
      · intro h; funext j; exact h ⟨k * q_ct + q_ct + j.val, by have := j.isLt; omega⟩ (by
          dsimp; omega)
    simp only [hsplit]
    congr 1
  | succ r ih =>
    intro hr
    obtain ⟨s_r, hrun_r, hdens_r⟩ := ih (by omega)
    have hrk : r < k := by omega
    have hget : sufOfIdx r = sufs ⟨r, hrk⟩ := hsufOfIdx ⟨r, hrk⟩
    have hmul_r_q : r * q_ct + q_ct ≤ k * q_ct := by
      have : (r + 1) * q_ct ≤ k * q_ct := Nat.mul_le_mul_right q_ct hr
      linarith
    have hmul_r_o : r * outW0 + outW0 ≤ k * outW0 := by
      have : (r + 1) * outW0 ≤ k * outW0 := Nat.mul_le_mul_right outW0 hr
      linarith
    have hsw1 : r * q_ct + q_ct ≤ M := by omega
    have hsw2 : q_fin + r * outW0 + q_ct ≤ M := by omega
    have hdisj : r * q_ct + q_ct ≤ q_fin + r * outW0 ∨ q_fin + r * outW0 + q_ct ≤ r * q_ct :=
      Or.inl (by omega)
    have hprep : q_fin + r * outW0 + Q0 + (sufs ⟨r, hrk⟩).length ≤ M := by
      rw [hsufs]; omega
    let sw := blockSwapEquiv (m := M) (r * q_ct) (q_fin + r * outW0) q_ct hsw1 hsw2 hdisj
    let s_next := xorRangeDevice (q_fin + r * outW0 + Q0) (sufs ⟨r, hrk⟩) (permDevice sw s_r)
    refine ⟨s_next, ?_, fun p q => ?_⟩
    · rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, hrun_r, PMF.pure_bind,
        ProbOracleComp.runWith_bind, runWith_swapBlock _ _ _ hsw1 hsw2 hdisj, PMF.pure_bind,
        hget, ProbOracleComp.runWith_bind, runWith_prepareBitsAt _ _ hprep, PMF.pure_bind,
        ProbOracleComp.runWith_pure]
    · rw [xorRangeDevice_density, permDevice_density, hdens_r]
      let tr (u : Fin M → Bool) : Fin M → Bool :=
        xorRangeBits (q_fin + r * outW0 + Q0) (sufs ⟨r, hrk⟩) u ∘ sw
      have htr_id (u : Fin M → Bool) (a : Fin M)
          (h1 : ¬ (r * q_ct ≤ a.val ∧ a.val < r * q_ct + q_ct))
          (h2 : ¬ (q_fin + r * outW0 ≤ a.val ∧ a.val < q_fin + r * outW0 + q_ct))
          (h3 : ¬ (q_fin + r * outW0 + Q0 ≤ a.val ∧
            a.val < q_fin + r * outW0 + Q0 + (sufs ⟨r, hrk⟩).length)) : tr u a = u a := by
        dsimp only [tr, Function.comp_apply]
        have hsw_a : sw a = a := by simp only [sw, blockSwapEquiv_apply, h1, h2, ↓reduceDIte]
        simp only [hsw_a, xorRangeBits, h3, ↓reduceIte]
      have hct_i (u : Fin M → Bool) (i : Fin k) (j : Fin q_ct) :
          tr u ⟨(if i.val < r then q_fin + i.val * outW0 else i.val * q_ct) + j.val,
            by
              split_ifs
              · have := mul_add_lt_mul i.isLt (by omega : j.val < outW0); omega
              · have := mul_add_lt_mul i.isLt j.isLt; omega⟩ =
          u ⟨(if i.val < r + 1 then q_fin + i.val * outW0 else i.val * q_ct) + j.val,
            by
              split_ifs
              · have := mul_add_lt_mul i.isLt (by omega : j.val < outW0); omega
              · have := mul_add_lt_mul i.isLt j.isLt; omega⟩ := by
        by_cases hir : i.val = r
        · have hidxL : (⟨(if i.val < r then q_fin + i.val * outW0 else i.val * q_ct) + j.val,
              by
                split_ifs
                · have := mul_add_lt_mul i.isLt (by omega : j.val < outW0); omega
                · have := mul_add_lt_mul i.isLt j.isLt; omega⟩ : Fin M) =
              ⟨r * q_ct + j.val, by have := j.isLt; omega⟩ :=
            Fin.ext (by simp [hir])
          have hidxR : (⟨(if i.val < r + 1 then q_fin + i.val * outW0 else i.val * q_ct) + j.val,
              by
                split_ifs
                · have := mul_add_lt_mul i.isLt (by omega : j.val < outW0); omega
                · have := mul_add_lt_mul i.isLt j.isLt; omega⟩ : Fin M) =
              ⟨q_fin + r * outW0 + j.val, by have := j.isLt; omega⟩ :=
            Fin.ext (by simp [hir])
          rw [hidxL, hidxR]
          dsimp only [tr, Function.comp_apply]
          have hb1 : r * q_ct ≤ r * q_ct + j.val ∧ r * q_ct + j.val < r * q_ct + q_ct := by
            have := j.isLt; omega
          have hsw_val : sw ⟨r * q_ct + j.val, by have := j.isLt; omega⟩ =
              ⟨q_fin + r * outW0 + j.val, by have := j.isLt; omega⟩ := by
            simp only [sw, blockSwapEquiv_apply, hb1, and_self, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          have hnx : ¬ (q_fin + r * outW0 + Q0 ≤ q_fin + r * outW0 + j.val ∧
              q_fin + r * outW0 + j.val < q_fin + r * outW0 + Q0 + (sufs ⟨r, hrk⟩).length) := by
            rw [hsufs]; have := j.isLt; omega
          simp only [hsw_val, xorRangeBits, hnx, ↓reduceIte]
        · have hiff : (i.val < r) ↔ (i.val < r + 1) := by omega
          simp only [hiff]
          set idx : Fin M :=
            ⟨(if i.val < r + 1 then q_fin + i.val * outW0 else i.val * q_ct) + j.val,
              by
                split_ifs
                · have := mul_add_lt_mul i.isLt (by omega : j.val < outW0); omega
                · have := mul_add_lt_mul i.isLt j.isLt; omega⟩
          apply htr_id u idx
          · dsimp only [idx]
            split_ifs with hlt
            · omega
            · have hge : (r + 1) * q_ct ≤ i.val * q_ct := Nat.mul_le_mul_right q_ct (by omega)
              have : (r + 1) * q_ct = r * q_ct + q_ct := by ring
              omega
          · dsimp only [idx]
            split_ifs with hlt
            · have hle : i.val * outW0 + outW0 ≤ r * outW0 := by
                have := Nat.mul_le_mul_right outW0 (by omega : i.val + 1 ≤ r); linarith
              have := j.isLt; omega
            · have := mul_add_lt_mul i.isLt j.isLt; omega
          · rw [hsufs]; dsimp only [idx]
            split_ifs with hlt
            · have hle : i.val * outW0 + outW0 ≤ r * outW0 := by
                have := Nat.mul_le_mul_right outW0 (by omega : i.val + 1 ≤ r); linarith
              have := j.isLt; omega
            · have := mul_add_lt_mul i.isLt j.isLt; omega
      have hctStar (u : Fin M → Bool) (j : Fin q_ct) :
          tr u ⟨k * q_ct + j.val, by have := j.isLt; omega⟩ =
          u ⟨k * q_ct + j.val, by have := j.isLt; omega⟩ := by
        apply htr_id u ⟨k * q_ct + j.val, by have := j.isLt; omega⟩
        · dsimp; omega
        · dsimp; have := j.isLt; omega
        · dsimp; have := j.isLt; omega
      have hpred (u : Fin M → Bool) :
          (∀ a : Fin M,
            (a.val < r * q_ct → tr u a = false) ∧
            (∀ i : Fin k, i.val < r →
              (q_fin + i.val * outW0 + q_ct ≤ a.val → a.val < q_fin + i.val * outW0 + Q0 →
                tr u a = false) ∧
              (∀ (_h1 : q_fin + i.val * outW0 + Q0 ≤ a.val)
                (_h2 : a.val < q_fin + (i.val + 1) * outW0),
                tr u a = (sufs i)[a.val - (q_fin + i.val * outW0 + Q0)]'(by
                  rw [hsufs]; have : (i.val + 1) * outW0 = i.val * outW0 + outW0 := by ring
                  omega))) ∧
            (q_fin + r * outW0 ≤ a.val → tr u a = false)) ↔
          (∀ a : Fin M,
            (a.val < (r + 1) * q_ct → u a = false) ∧
            (∀ i : Fin k, i.val < r + 1 →
              (q_fin + i.val * outW0 + q_ct ≤ a.val → a.val < q_fin + i.val * outW0 + Q0 →
                u a = false) ∧
              (∀ (_h1 : q_fin + i.val * outW0 + Q0 ≤ a.val)
                (_h2 : a.val < q_fin + (i.val + 1) * outW0),
                u a = (sufs i)[a.val - (q_fin + i.val * outW0 + Q0)]'(by
                  rw [hsufs]; have : (i.val + 1) * outW0 = i.val * outW0 + outW0 := by ring
                  omega))) ∧
            (q_fin + (r + 1) * outW0 ≤ a.val → u a = false)) := by
        have hrq_eq : (r + 1) * q_ct = r * q_ct + q_ct := by ring
        have hro_eq : (r + 1) * outW0 = r * outW0 + outW0 := by ring
        constructor
        · intro h a
          refine ⟨fun ha => ?_, fun i hi => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩, fun ha => ?_⟩
          · by_cases har : a.val < r * q_ct
            · have := (h a).1 har
              rwa [htr_id u a (by omega) (by omega) (by omega)] at this
            · have hpos : q_fin + r * outW0 + (a.val - r * q_ct) < M := by omega
              have := (h ⟨q_fin + r * outW0 + (a.val - r * q_ct), hpos⟩).2.2 (by dsimp; omega)
              dsimp only [tr, Function.comp_apply] at this
              have hn1 : ¬ (r * q_ct ≤ q_fin + r * outW0 + (a.val - r * q_ct) ∧
                  q_fin + r * outW0 + (a.val - r * q_ct) < r * q_ct + q_ct) := by omega
              have hb2 : q_fin + r * outW0 ≤ q_fin + r * outW0 + (a.val - r * q_ct) ∧
                  q_fin + r * outW0 + (a.val - r * q_ct) < q_fin + r * outW0 + q_ct := by omega
              have hsw_eq : sw ⟨q_fin + r * outW0 + (a.val - r * q_ct), hpos⟩ = a := by
                simp only [sw, blockSwapEquiv_apply, hn1, hb2, and_self, ↓reduceDIte]
                exact Fin.ext (by dsimp; omega)
              have hnx : ¬ (q_fin + r * outW0 + Q0 ≤ a.val ∧
                  a.val < q_fin + r * outW0 + Q0 + (sufs ⟨r, hrk⟩).length) := by omega
              simp only [hsw_eq, xorRangeBits, hnx, ↓reduceIte] at this
              exact this
          · by_cases hir : i.val < r
            · have := ((h a).2.1 i hir).1 h1 h2
              have hle : i.val * outW0 + outW0 ≤ r * outW0 := by
                have := Nat.mul_le_mul_right outW0 (by omega : i.val + 1 ≤ r); linarith
              rwa [htr_id u a (by omega) (by omega) (by omega)] at this
            · have hi_eq : i.val = r := by omega
              rw [hi_eq] at h1 h2
              have := (h a).2.2 (by omega)
              rwa [htr_id u a (by omega) (by omega) (by omega)] at this
          · by_cases hir : i.val < r
            · have := ((h a).2.1 i hir).2 h1 h2
              have hle : i.val * outW0 + outW0 ≤ r * outW0 := by
                have := Nat.mul_le_mul_right outW0 (by omega : i.val + 1 ≤ r); linarith
              have hi_eq' : (i.val + 1) * outW0 = i.val * outW0 + outW0 := by ring
              rwa [htr_id u a (by omega) (by omega) (by rw [hsufs]; omega)] at this
            · have hi_eq : i = ⟨r, hrk⟩ := Fin.ext (by dsimp; omega)
              subst hi_eq
              dsimp only at h1 h2 ⊢
              have := (h a).2.2 (by omega)
              dsimp only [tr, Function.comp_apply] at this
              have hsw_a : sw a = a := by
                have hn1 : ¬ (r * q_ct ≤ a.val ∧ a.val < r * q_ct + q_ct) := by omega
                have hn2 : ¬ (q_fin + r * outW0 ≤ a.val ∧ a.val < q_fin + r * outW0 + q_ct) := by
                  omega
                simp only [sw, blockSwapEquiv_apply, hn1, hn2, ↓reduceDIte]
              have hy : q_fin + r * outW0 + Q0 ≤ a.val ∧
                  a.val < q_fin + r * outW0 + Q0 + (sufs ⟨r, hrk⟩).length := by
                rw [hsufs]; omega
              simp only [hsw_a, xorRangeBits, hy, and_self, ↓reduceIte] at this
              have hget' : (sufs ⟨r, hrk⟩).getD (a.val - (q_fin + r * outW0 + Q0)) false =
                  (sufs ⟨r, hrk⟩)[a.val - (q_fin + r * outW0 + Q0)]'(by rw [hsufs]; omega) := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by rw [hsufs]; omega)]; rfl
              rw [hget'] at this
              exact xor_eq_false_imp_eq this
          · have := (h a).2.2 (by omega)
            rwa [htr_id u a (by omega) (by omega) (by rw [hsufs]; omega)] at this
        · intro h a
          refine ⟨fun ha => ?_, fun i hi => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩, fun ha => ?_⟩
          · rw [htr_id u a (by omega) (by omega) (by omega)]
            exact (h a).1 (by omega)
          · have hle : i.val * outW0 + outW0 ≤ r * outW0 := by
              have := Nat.mul_le_mul_right outW0 (by omega : i.val + 1 ≤ r); linarith
            rw [htr_id u a (by omega) (by omega) (by omega)]
            exact ((h a).2.1 i (by omega)).1 h1 h2
          · have hle : i.val * outW0 + outW0 ≤ r * outW0 := by
              have := Nat.mul_le_mul_right outW0 (by omega : i.val + 1 ≤ r); linarith
            have hi_eq' : (i.val + 1) * outW0 = i.val * outW0 + outW0 := by ring
            rw [htr_id u a (by omega) (by omega) (by omega)]
            exact ((h a).2.1 i (by omega)).2 h1 h2
          · by_cases ha1 : a.val < q_fin + r * outW0 + q_ct
            · dsimp only [tr, Function.comp_apply]
              have hn1 : ¬ (r * q_ct ≤ a.val ∧ a.val < r * q_ct + q_ct) := by omega
              have hb2 : q_fin + r * outW0 ≤ a.val ∧ a.val < q_fin + r * outW0 + q_ct := ⟨ha, ha1⟩
              have hsw_a : sw a = ⟨r * q_ct + (a.val - (q_fin + r * outW0)), by omega⟩ := by
                simp only [sw, blockSwapEquiv_apply, hn1, hb2, and_self, ↓reduceDIte]
              have hnx : ¬ (q_fin + r * outW0 + Q0 ≤ r * q_ct + (a.val - (q_fin + r * outW0)) ∧
                  r * q_ct + (a.val - (q_fin + r * outW0)) <
                    q_fin + r * outW0 + Q0 + (sufs ⟨r, hrk⟩).length) := by omega
              simp only [hsw_a, xorRangeBits, hnx, ↓reduceIte]
              exact (h _).1 (by dsimp; omega)
            · by_cases ha2 : a.val < q_fin + r * outW0 + Q0
              · rw [htr_id u a (by omega) (by omega) (by omega)]
                exact ((h a).2.1 ⟨r, hrk⟩ (Nat.lt_succ_self r)).1 (by dsimp only; omega) ha2
              · by_cases ha3 : a.val < q_fin + (r + 1) * outW0
                · dsimp only [tr, Function.comp_apply]
                  have hsw_a : sw a = a := by
                    have hn1 : ¬ (r * q_ct ≤ a.val ∧ a.val < r * q_ct + q_ct) := by omega
                    have hn2 : ¬ (q_fin + r * outW0 ≤ a.val ∧
                        a.val < q_fin + r * outW0 + q_ct) := by omega
                    simp only [sw, blockSwapEquiv_apply, hn1, hn2, ↓reduceDIte]
                  have hy : q_fin + r * outW0 + Q0 ≤ a.val ∧
                      a.val < q_fin + r * outW0 + Q0 + (sufs ⟨r, hrk⟩).length := by
                    rw [hsufs]; omega
                  simp only [hsw_a, xorRangeBits, hy, and_self, ↓reduceIte]
                  have hget' : (sufs ⟨r, hrk⟩).getD (a.val - (q_fin + r * outW0 + Q0)) false =
                      (sufs ⟨r, hrk⟩)[a.val - (q_fin + r * outW0 + Q0)]'(by rw [hsufs]; omega) := by
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by rw [hsufs]; omega)]; rfl
                  have hsu := ((h a).2.1 ⟨r, hrk⟩ (Nat.lt_succ_self r)).2
                    (by dsimp only; omega) (by dsimp only; omega)
                  rw [hget', hsu, Bool.xor_self]
                · rw [htr_id u a (by omega) (by omega) (by rw [hsufs]; omega)]
                  exact (h a).2.2 (by omega)
      simp only [tr] at hct_i hctStar hpred
      simp only [hct_i, hctStar, hpred]

end Papers.arxiv_2506_19542
