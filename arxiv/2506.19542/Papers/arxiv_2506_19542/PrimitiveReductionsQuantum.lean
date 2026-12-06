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

public import Papers.arxiv_2506_19542.EncryptionConsequences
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
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.PMF.Bind

/-!
# Mixed-State One-Way State Generators from QCCC Encryption

This module constructs mixed-state one-way state generators (`MixedOWSG`) from both `QCCCSKE` and
`QCCCPKE`, supplying the `MixedOWSG` components of Corollaries `cor:QQC_EVOWPuzz` and
`cor:QCC_EVOWPuzz`.

## Main results

* `Papers.arxiv_2506_19542.QuantumInputQPT.exists_output_length_bound`: polynomial output-length
  bound for every uniform `QuantumInputQPT`.
* `Papers.arxiv_2506_19542.tensorTuple_ofBits_eq_ofBits_flatten`: tensor products of fixed-width
  computational basis states coincide with the basis state of their concatenated bit string.
* `Papers.arxiv_2506_19542.exists_classicalOWSGBundle`: shared `MixedOWSG` keygen/stategen/ver
  bundle for classical-ciphertext encryption schemes.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

/-! ### Shared Quantum-Basis and Uniform-Matching Helpers -/

/-- Every uniform `QuantumInputQPT` algorithm has a polynomial upper bound on the bit-length of
every supported classical output string. -/
theorem QuantumInputQPT.exists_output_length_bound (Q : QuantumInputQPT) :
    ∃ c d : ℕ, ∀ (x : List Bool) {q : ℕ} (ρ : QuantumState q) (y : List Bool),
      y ∈ (Q.eval x ρ).support →
      y.length ≤ c * ((encPair encBits encUnary (x, q)).length + 1) ^ d := by
  obtain ⟨c, d, hlen⟩ := Q.oraclePPT.length_le
  refine ⟨c, d, fun x q ρ y hy => ?_⟩
  rw [QuantumInputQPT.eval_eq, PMF.mem_support_map_iff] at hy
  obtain ⟨⟨y', s'⟩, hmem, rfl⟩ := hy
  exact hlen (x, q) (DeviceState (Q.width x.length q) Unit Unit) (qHandler (Q.width x.length q))
    (ρ.toDevice (Q.inWidth_le x.length q)) s' y' hmem

/-- `unframe` recovers the original word from `BitString.padWord`. -/
theorem unframe_padWord (bound : ℕ) (w : List Bool) :
    unframe (BitString.padWord bound w) = w :=
  unframe_frame_append w _

/-- Extracting the prefix of `deviceToQuantumState (ρ.toDevice hqM)` at an equal width `q' = q`
recovers `ρ.cast heq`. -/
theorem traceSuffix_deviceToQuantumState_toDevice {q q' M : ℕ} (hqM : q ≤ M) (hq'M : q' ≤ M)
    (heq : q = q') (ρ : QuantumState q) :
    (deviceToQuantumState (ρ.toDevice hqM)).traceSuffix hq'M = ρ.cast heq := by
  subst heq
  have hdev : deviceToQuantumState (ρ.toDevice hqM) = ρ.embedPrefix hqM := by
    ext i j
    rw [deviceToQuantumState_density, QuantumState.toDevice_density]
  rw [hdev, QuantumState.traceSuffix_embedPrefix]
  rfl

/-- Measuring wires `[0, w.length)` on `QuantumState.ofBits w` deterministically returns `w` and
leaves the register unchanged. -/
theorem runWith_measureRange_ofBits {m : ℕ} (w : List Bool) (hw : w.length ≤ m) :
    ProbOracleComp.runWith (qHandler m) (measureRange 0 w.length)
      ((QuantumState.ofBits w).toDevice hw) =
    PMF.pure (w, (QuantumState.ofBits w).toDevice hw) := by
  have hst : (QuantumState.zero 0).tensor (QuantumState.ofBits w) =
      (QuantumState.ofBits w).cast (Nat.zero_add w.length).symm := by
    ext u v
    rw [QuantumState.tensor_density, QuantumState.cast_density, QuantumState.ofBits_density,
      QuantumState.zero_density, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply]
    simp only [pureState_apply, ket_apply]
    have h0 (z : Fin 0 → Bool) : z = fun _ => false := funext fun i => Fin.elim0 i
    rw [h0 (QuantumState.splitAdd 0 w.length u).1, h0 (QuantumState.splitAdd 0 w.length v).1]
    simp only [↓reduceIte, star_one, mul_one, one_mul]
    have hEq (z : Fin (0 + w.length) → Bool) :
        ((QuantumState.splitAdd 0 w.length z).2 = fun i : Fin w.length => w[i]) ↔
        (z ∘ Fin.cast (Nat.zero_add w.length).symm = fun i : Fin w.length => w[i]) := by
      constructor <;> intro h <;> funext i
      · have hi := congrFun h i
        simpa [QuantumState.splitAdd_apply, QuantumState.splitAdd_symm_apply,
          Function.comp_apply] using hi
      · have hi := congrFun h i
        simpa [QuantumState.splitAdd_apply, QuantumState.splitAdd_symm_apply,
          Function.comp_apply] using hi
    simp only [hEq]
  have hdev : ((QuantumState.zero 0).tensor (QuantumState.ofBits w)).toDevice
      (by simpa using hw : 0 + w.length ≤ m) = (QuantumState.ofBits w).toDevice hw := by
    apply DeviceState.ext
    · ext p r
      rw [hst, QuantumState.toDevice_density, QuantumState.toDevice_density,
        QuantumState.embedPrefix_density, QuantumState.embedPrefix_density]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, QuantumState.cast_density, QuantumState.zero_density,
        pureState_apply, ket_apply]
      have heq (z : Fin m → Bool) :
          ((QuantumState.splitPrefix (by simpa using hw : 0 + w.length ≤ m) z).2 =
            fun _ => false) ↔
          ((QuantumState.splitPrefix hw z).2 = fun _ => false) := by
        constructor <;> intro h <;> funext i
        · have hi := congrFun h ⟨i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply] using hi
        · have hi := congrFun h ⟨i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply] using hi
      congr 1
      simp only [heq]
    · rfl
  rw [← hdev]
  exact runWith_measureRange_tensor_ofBits (QuantumState.zero 0) w (by simpa using hw)

/-- Tensor product of two computational basis states equals the basis state of their concatenation.
-/
theorem ofBits_tensor_ofBits (a b : List Bool) :
    (QuantumState.ofBits a).tensor (QuantumState.ofBits b) =
      (QuantumState.ofBits (a ++ b)).cast List.length_append := by
  ext u v
  rw [QuantumState.tensor_density, QuantumState.cast_density, QuantumState.ofBits_density,
    QuantumState.ofBits_density, QuantumState.ofBits_density, Matrix.reindex_apply,
    Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simp only [pureState_apply, ket_apply]
  have heq (z : Fin (a.length + b.length) → Bool) :
      ((QuantumState.splitAdd a.length b.length z).1 = (fun i : Fin a.length => a[i.val]) ∧
       (QuantumState.splitAdd a.length b.length z).2 = (fun j : Fin b.length => b[j.val])) ↔
      (z ∘ Fin.cast List.length_append = fun k : Fin (a ++ b).length => (a ++ b)[k.val]) := by
    constructor
    · rintro ⟨h1, h2⟩
      funext k
      simp only [Function.comp_apply]
      by_cases hk : k.val < a.length
      · have h1k := congrFun h1 ⟨k.val, hk⟩
        simp only [QuantumState.splitAdd_apply] at h1k
        rw [List.getElem_append_left hk]
        convert h1k using 2; ext; rfl
      · have h2k := congrFun h2 ⟨k.val - a.length, by have := k.isLt; simp at this; omega⟩
        simp only [QuantumState.splitAdd_apply] at h2k
        rw [List.getElem_append_right (by omega)]
        convert h2k using 2
        ext; simp; omega
    · intro h
      constructor
      · funext i
        have hk := congrFun h ⟨i.val, by simp; omega⟩
        simp only [Function.comp_apply, List.getElem_append_left i.isLt] at hk
        simp only [QuantumState.splitAdd_apply]
        convert hk using 2; ext; rfl
      · funext j
        have hk := congrFun h ⟨a.length + j.val, by simp⟩
        simp only [Function.comp_apply,
          List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hk
        simp only [QuantumState.splitAdd_apply]
        convert hk using 2; ext; rfl
  simp only [Fin.getElem_fin]
  by_cases hu : (QuantumState.splitAdd a.length b.length u).1 = (fun i : Fin a.length => a[i.val]) ∧
      (QuantumState.splitAdd a.length b.length u).2 = (fun j : Fin b.length => b[j.val])
  · have hu' := (heq u).mp hu
    by_cases hv : (QuantumState.splitAdd a.length b.length v).1 =
          (fun i : Fin a.length => a[i.val]) ∧
        (QuantumState.splitAdd a.length b.length v).2 = (fun j : Fin b.length => b[j.val])
    · have hv' := (heq v).mp hv
      simp [hu.1, hu.2, hv.1, hv.2, hu', hv']
    · have hv' : ¬ (v ∘ Fin.cast List.length_append =
          fun k : Fin (a ++ b).length => (a ++ b)[k.val]) := fun h => hv ((heq v).mpr h)
      have hnv : ¬ ((QuantumState.splitAdd a.length b.length v).1 =
            (fun i : Fin a.length => a[i.val])) ∨
          ¬ ((QuantumState.splitAdd a.length b.length v).2 = (fun j : Fin b.length => b[j.val])) :=
        not_and_or.mp hv
      rcases hnv with h1 | h2
      · simp [hu.1, hu.2, h1, hu', hv']
      · simp [hu.1, hu.2, h2, hu', hv']
  · have hu' : ¬ (u ∘ Fin.cast List.length_append =
        fun k : Fin (a ++ b).length => (a ++ b)[k.val]) := fun h => hu ((heq u).mpr h)
    have hnu : ¬ ((QuantumState.splitAdd a.length b.length u).1 =
          (fun i : Fin a.length => a[i.val])) ∨
        ¬ ((QuantumState.splitAdd a.length b.length u).2 = (fun j : Fin b.length => b[j.val])) :=
      not_and_or.mp hu
    rcases hnu with h1 | h2
    · simp [h1, hu']
    · simp [h2, hu']

/-- Tensor product of `k` computational basis states of fixed length `q` equals the computational
basis state of their flattened bit string. -/
theorem tensorTuple_ofBits_eq_ofBits_flatten {q k : ℕ} (ws : Fin k → List Bool)
    (hlen : ∀ i, (ws i).length = q) :
    QuantumState.tensorTuple (fun i => (QuantumState.ofBits (ws i)).cast (hlen i)) =
      (QuantumState.ofBits (List.ofFn ws).flatten).cast
        (by simp [List.length_flatten, List.map_ofFn, Function.comp_def, hlen]) := by
  induction k with
  | zero =>
    rw [QuantumState.tensorTuple_zero]
    ext u v
    rw [QuantumState.cast_density, QuantumState.cast_density, QuantumState.zero_density,
      QuantumState.ofBits_density]
    simp only [pureState_apply, ket_apply]
    have h0 (z : Fin 0 → Bool) : z = fun _ => false := funext fun i => Fin.elim0 i
    have h0' (z : Fin (List.ofFn ws).flatten.length → Bool) :
        z = fun i : Fin (List.ofFn ws).flatten.length => (List.ofFn ws).flatten[i] :=
      funext fun i => Fin.elim0 (Fin.cast (by simp) i)
    rw [h0 (u ∘ _), h0 (v ∘ _), h0' (u ∘ _), h0' (v ∘ _)]
    simp
  | succ k ih =>
    have hof : List.ofFn ws = List.ofFn (fun i : Fin k => ws i.castSucc) ++ [ws (Fin.last k)] := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_ofFn]
      by_cases hlt : i < k
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]; rfl
      · have hik : i = k := by simp at hi; omega
        subst hik
        rw [List.getElem_append_right (by simp)]
        simp [Fin.last]
    have hflat : (List.ofFn ws).flatten =
        (List.ofFn (fun i : Fin k => ws i.castSucc)).flatten ++ ws (Fin.last k) := by
      rw [hof, List.flatten_append, List.flatten_singleton]
    have hlen_init : (List.ofFn (fun i : Fin k => ws i.castSucc)).flatten.length = k * q := by
      simp [List.length_flatten, List.map_ofFn, Function.comp_def, hlen]
    rw [QuantumState.tensorTuple_succ, ih (fun i : Fin k => ws i.castSucc) (fun i => hlen _)]
    have hcast_t {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
        (ρ₁ : QuantumState a) (ρ₂ : QuantumState b) :
        (ρ₁.cast ha).tensor (ρ₂.cast hb) = (ρ₁.tensor ρ₂).cast (by omega) := by
      subst ha; subst hb; rfl
    have hcast_cast : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (ρ : QuantumState a),
        (ρ.cast h1).cast h2 = ρ.cast (h1.trans h2) := by
      rintro a b c rfl rfl ρ; rfl
    have hof_cast : ∀ (w₁ w₂ : List Bool) (_ : w₁ = w₂) {n : ℕ}
        (h1 : w₁.length = n) (h2 : w₂.length = n),
        (QuantumState.ofBits w₁).cast h1 = (QuantumState.ofBits w₂).cast h2 := by
      rintro w₁ w₂ rfl n h1 h2; rfl
    rw [hcast_t hlen_init (hlen (Fin.last k)), ofBits_tensor_ofBits, hcast_cast, hcast_cast]
    exact hof_cast _ _ hflat.symm _ _

/-- Matching a fixed distribution `μ` against an independent uniform `λ`-bit string succeeds with
probability at most `2^{-λ}`. -/
theorem prob_eq_uniform_le_inv_two_pow (lam : ℕ) (μ : PMF (List Bool)) :
    (((BitString.uniformList lam).bind fun m =>
      μ.map fun m' => decide (m' = m)) true).toReal ≤ (1 / 2 : ℝ) ^ lam := by
  have hswap :
      ((BitString.uniformList lam).bind fun m => μ.map fun m' => decide (m' = m)) =
      μ.bind fun m' => (BitString.uniformList lam).map fun m => decide (m' = m) := by
    simp_rw [← PMF.bind_pure_comp]
    exact PMF.bind_comm _ _ _
  have hsingle (m' : List Bool) :
      ((BitString.uniformList lam).map fun m => decide (m' = m)) true ≤
        ((2 ^ lam : ℕ) : ENNReal)⁻¹ := by
    rw [BitString.uniformList, PMF.map_comp, PMF.map_apply, tsum_fintype]
    by_cases hlen : m'.length = lam
    · let v0 : Fin lam → Bool := fun i => m'[i.val]'(by omega)
      have hv0 : List.ofFn v0 = m' := List.ext_getElem (by simp [hlen]) fun i hi _ => by
        simp [v0]
      calc _ = ∑ v : Fin lam → Bool, if v = v0 then ((2 ^ lam : ℕ) : ENNReal)⁻¹ else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hv : v = v0
              · subst hv
                simp [Function.comp_apply, hv0, PMF.uniformOfFintype_apply,
                  Fintype.card_bool, Fintype.card_fin]
              · have hne : m' ≠ List.ofFn v := fun h => hv (List.ofFn_inj.mp (hv0.trans h)).symm
                simp [Function.comp_apply, hne, hv]
        _ ≤ ((2 ^ lam : ℕ) : ENNReal)⁻¹ := by simp
    · calc _ = 0 := by
              refine Finset.sum_eq_zero fun v _ => ?_
              have hne : m' ≠ List.ofFn v := fun h => hlen (by rw [h, List.length_ofFn])
              simp [Function.comp_apply, hne]
        _ ≤ ((2 ^ lam : ℕ) : ENNReal)⁻¹ := zero_le
  have hall :
      ((BitString.uniformList lam).bind fun m => μ.map fun m' => decide (m' = m)) true ≤
        ((2 ^ lam : ℕ) : ENNReal)⁻¹ := by
    rw [hswap, PMF.bind_apply]
    calc ∑' m', μ m' * ((BitString.uniformList lam).map fun m => decide (m' = m)) true
        ≤ ∑' m', μ m' * ((2 ^ lam : ℕ) : ENNReal)⁻¹ :=
          tsum_le_tsum fun m' => mul_le_mul_of_nonneg_left (hsingle m') zero_le
      _ = ((2 ^ lam : ℕ) : ENNReal)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hne : ((2 ^ lam : ℕ) : ENNReal)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by positivity)
  have hr := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hne).mpr hall
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat] at hr
  simpa only [one_div, inv_pow] using hr

/-! ### Shared Classical-Ciphertext `MixedOWSG` Construction -/

/-- Every polynomial over `ℕ` is monotone in its argument. -/
theorem poly_eval_mono (t : Polynomial ℕ) : Monotone (fun n => t.eval n) := by
  intro a b hab
  induction t using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

/-- Bundles the shared `KeyGen`, `StateGen`, `Ver` algorithms, length bounds, and correctness proof
for constructing a `MixedOWSG` from a classical-ciphertext encryption triple `(gen, enc, dec)`. -/
structure ClassicalOWSGBundle (gen enc dec : ClassicalQPT)
    (ek dk : List Bool → List Bool) where
  /-- Upper bound on raw key length. -/
  L_key : ℕ → ℕ
  /-- `L_key` is computable in polynomial time. -/
  polyTime_L_key : ComputableInPolyTime L_key encUnary encUnary
  /-- `L_key` is monotone. -/
  mono_L_key : Monotone L_key
  /-- Supported keys fit within `L_key lam`. -/
  key_bound : ∀ lam ks, ks ∈ (gen.eval (encUnary lam)).support → ks.length ≤ L_key lam
  /-- Upper bound on `(m, ct)` pair length. -/
  L_pair : ℕ → ℕ
  /-- `L_pair` is computable in polynomial time. -/
  polyTime_L_pair : ComputableInPolyTime L_pair encUnary encUnary
  /-- `L_pair` is monotone. -/
  mono_L_pair : Monotone L_pair
  /-- Supported `(m, ct)` pairs fit within `L_pair lam`. -/
  pair_bound : ∀ lam ks m ct, ks ∈ (gen.eval (encUnary lam)).support → m.length = lam →
    ct ∈ (enc.eval (encPair encBits encBits (ek ks, m))).support →
    (encPair encBits encBits (m, ct)).length ≤ L_pair lam
  /-- Padded key generator `KeyGen`. -/
  keyGen : ClassicalQPT
  /-- Evaluation law of `keyGen`. -/
  eval_keyGen : ∀ lam, keyGen.eval (encUnary lam) =
    (gen.eval (encUnary lam)).map (BitString.padWord (L_key lam))
  /-- Basis-state generator `StateGen`. -/
  stateGen : QuantumOutputQPT
  /-- Output qubit width of `stateGen`. -/
  outWidth_stateGen : ∀ n, stateGen.outWidth n = 2 * L_pair n + 1
  /-- Evaluation law of `stateGen`. -/
  eval_stateGen : ∀ lam k,
    let x := encPair encUnary encBits (lam, k)
    stateGen.eval x =
      (BitString.uniformList lam).bind fun m =>
        (enc.eval (encPair encBits encBits (ek (unframe k), m))).map fun ct =>
          let raw := BitString.padWord (L_pair x.length) (encPair encBits encBits (m, ct))
          if hlen : raw.length = 2 * L_pair x.length + 1 then
            (QuantumState.ofBits raw).cast (hlen.trans (outWidth_stateGen x.length).symm)
          else
            (QuantumState.zero (2 * L_pair x.length + 1)).cast (outWidth_stateGen x.length).symm
  /-- Verification algorithm `Ver`. -/
  ver : QuantumInputQPT
  /-- Verification law on computational basis states. -/
  evalBit_ver_ofBits : ∀ lam k' (w : List Bool) {q : ℕ} (hq : w.length = q),
    ver.evalBit (encPair encUnary encBits (lam, k')) ((QuantumState.ofBits w).cast hq) =
      let mc := unframe w
      (dec.eval (encPair encBits encBits (dk (unframe k'), dropFrame mc))).map fun m' =>
        decide (m' = unframe mc)
  /-- Correctness of the constructed `MixedOWSG`. -/
  correct : Negligible fun lam =>
    (((keyGen.eval (encUnary lam)).bind fun k =>
      (stateGen.eval (encPair encUnary encBits (lam, k))).bind fun ϕ =>
        (ver.evalBit (encPair encUnary encBits (lam, k)) ϕ).map not) true).toNNReal

/-- Build the shared `KeyGen`, `StateGen`, `Ver` triple and prove correctness from a
classical-ciphertext encryption scheme `(gen, enc, dec)`. -/
theorem exists_classicalOWSGBundle (gen enc dec : ClassicalQPT)
    (ek dk : List Bool → List Bool)
    (hek_pt : ComputableInPolyTime ek encBits encBits)
    (hdk_pt : ComputableInPolyTime dk encBits encBits)
    (hcorr : ∀ msg : ℕ → List Bool, PolynomiallyBounded (fun lam => (msg lam).length) →
      Negligible fun lam =>
        (((gen.eval (encUnary lam)).bind fun ks =>
          (enc.eval (encPair encBits encBits (ek ks, msg lam))).bind fun ct =>
            (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
              decide (m' ≠ msg lam)) true).toNNReal) :
    Nonempty (ClassicalOWSGBundle gen enc dec ek dk) := by
  obtain ⟨cg, dg, hlenG⟩ := gen.exists_output_length_bound
  obtain ⟨cek, dek, hpbEk⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp hek_pt)
  obtain ⟨cdk, ddk, hpbDk⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp hdk_pt)
  obtain ⟨ce, de, hlenE⟩ := enc.exists_output_length_bound
  obtain ⟨cwe, dwe, hpbWe⟩ := exists_poly_bound enc.polyTime_width
  obtain ⟨cwd, dwd, hpbWd⟩ := exists_poly_bound dec.polyTime_width
  let L_key (n : ℕ) : ℕ := cg * (n + 1) ^ dg
  let L_ek (n : ℕ) : ℕ := cek * (L_key n + 1) ^ dek
  let L_ct (n : ℕ) : ℕ := ce * (2 * L_ek n + 1 + n + 1) ^ de
  let L_pair (n : ℕ) : ℕ := 2 * n + 1 + L_ct n
  have hL_key_pt : ComputableInPolyTime L_key encUnary encUnary :=
    (ComputableInPolyTime.const cg).unary_mul'
      ((ComputableInPolyTime.unary_pow dg).comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))
  have hL_key_mono : Monotone L_key := fun a b hab =>
    Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)
  have hL_pair_pt : ComputableInPolyTime L_pair encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    have hLek := (ComputableInPolyTime.const cek).unary_mul'
      ((ComputableInPolyTime.unary_pow dek).comp (hL_key_pt.unary_add' (.const 1)))
    have hLct := (ComputableInPolyTime.const ce).unary_mul'
      ((ComputableInPolyTime.unary_pow de).comp
        (((((ComputableInPolyTime.const 2).unary_mul' hLek).unary_add' (.const 1)).unary_add'
          hn).unary_add' (.const 1)))
    exact (((ComputableInPolyTime.const 2).unary_mul' hn).unary_add' (.const 1)).unary_add' hLct
  have hL_pair_mono : Monotone L_pair := by
    intro a b hab
    have h1 : L_key a ≤ L_key b := hL_key_mono hab
    have h2 : L_ek a ≤ L_ek b := Nat.mul_le_mul_left cek (Nat.pow_le_pow_left (by omega) dek)
    have h3 : L_ct a ≤ L_ct b := Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by omega) de)
    dsimp [L_pair]; omega
  have hkey_bound (lam : ℕ) (ks : List Bool) (hks : ks ∈ (gen.eval (encUnary lam)).support) :
      ks.length ≤ L_key lam := by
    have h := hlenG (encUnary lam) ks hks
    simpa [encUnary_apply, L_key] using h
  have hpair_bound (lam : ℕ) (ks m ct : List Bool)
      (hks : ks ∈ (gen.eval (encUnary lam)).support) (hm : m.length = lam)
      (hct : ct ∈ (enc.eval (encPair encBits encBits (ek ks, m))).support) :
      (encPair encBits encBits (m, ct)).length ≤ L_pair lam := by
    have hk := hkey_bound lam ks hks
    have hek : (ek ks).length ≤ L_ek lam := by
      have h1 := hpbEk ks
      simp only [encBits, Function.Embedding.coe_refl, id_eq] at h1
      exact le_trans h1 (Nat.mul_le_mul_left cek (Nat.pow_le_pow_left (by omega) dek))
    have hct_len : ct.length ≤ L_ct lam := by
      have h1 := hlenE (encPair encBits encBits (ek ks, m)) ct hct
      have harg : (encPair encBits encBits (ek ks, m)).length + 1 ≤
          2 * L_ek lam + 1 + lam + 1 := by
        simp; omega
      exact le_trans h1 (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left harg de))
    simp [L_pair]; omega
  -- 1. KeyGen: pad `ks ← gen(1^λ)` to fixed length `2 * L_key lam + 1`.
  let padKeyFn (p : List Bool × List Bool) : List Bool := BitString.padWord (L_key p.1.length) p.2
  have hpadKey_pt : ComputableInPolyTime padKeyFn (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsPadWord
      (hL_key_pt.comp (ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.fst encBits encBits)))
      (ComputableInPolyTime.snd encBits encBits)
  let keyGen : ClassicalQPT := gen.postprocessWithInput padKeyFn hpadKey_pt
  have heval_keyGen (lam : ℕ) :
      keyGen.eval (encUnary lam) =
        (gen.eval (encUnary lam)).map (BitString.padWord (L_key lam)) := by
    rw [ClassicalQPT.eval_postprocessWithInput]
    congr 1; funext ks
    simp [padKeyFn, encUnary_apply]
  -- 2. StateGen: sample `m ← {0,1}^λ`, encrypt `ct ← enc(ek (unframe k), m)`, prepare basis state.
  let outW (n : ℕ) : ℕ := 2 * L_pair n + 1
  have houtW_pt : ComputableInPolyTime outW encUnary encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' hL_pair_pt).unary_add' (.const 1)
  let W_sg (n : ℕ) : ℕ :=
    max (outW n) (cwe * (2 * (cek * (n + 1) ^ dek) + 1 + n + 1) ^ dwe)
  have hW_sg_pt : ComputableInPolyTime W_sg encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    have hekB := (ComputableInPolyTime.const cek).unary_mul'
      ((ComputableInPolyTime.unary_pow dek).comp (hn.unary_add' (.const 1)))
    have harg :=
      ((((ComputableInPolyTime.const 2).unary_mul' hekB).unary_add' (.const 1)).unary_add'
        hn).unary_add' (.const 1)
    exact ComputableInPolyTime.unary_max.comp
      (houtW_pt.prod ((ComputableInPolyTime.const cwe).unary_mul'
        ((ComputableInPolyTime.unary_pow dwe).comp harg)))
  let sgProg (x : List Bool) : WordOracleComp DeviceOp Unit := do
    let m ← ProbOracleComp.sample (BitString.sampleList (unframe x).length)
    let inp := encPair encBits encBits (ek (unframe (dropFrame x)), m)
    let ct ← shiftProgram 0 (enc.width inp.length) (enc.program inp)
    resetRange 0 (W_sg x.length)
    let raw := BitString.padWord (L_pair x.length) (encPair encBits encBits (m, ct))
    if decide (raw.length = outW x.length) = true then
      prepareBits raw
    else
      pure ()
  have hsg_pt : IsOraclePPTOn (Operation := DeviceOp) encBits encUnit sgProg := by
    have hlam := ComputableInPolyTime.length_bits.comp ComputableInPolyTime.unframe
    have hs1 : IsOraclePPTOn (Operation := DeviceOp) encBits encBits
        (fun x => ProbOracleComp.sample (BitString.sampleList (unframe x).length)) :=
      (hlam.sampleList).isOraclePPTOn
    have hs2 : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encBits) encBits
        (fun p : List Bool × List Bool =>
          let inp := encPair encBits encBits (ek (unframe (dropFrame p.1)), p.2)
          shiftProgram 0 (enc.width inp.length) (enc.program inp)) := by
      have hx := ComputableInPolyTime.fst encBits encBits
      have hm := ComputableInPolyTime.snd encBits encBits
      have hek := hek_pt.comp (ComputableInPolyTime.unframe.comp
        (ComputableInPolyTime.dropFrame.comp hx))
      have hinp := ComputableInPolyTime.encoding_comp (hek.prod hm)
      exact isOraclePPTOn_shiftProgram enc.oraclePPT hinp (.const 0)
        (enc.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
    have hs3 : IsOraclePPTOn (Operation := DeviceOp) (encPair (encPair encBits encBits) encBits)
        encUnit (fun q : (List Bool × List Bool) × List Bool => resetRange 0 (W_sg q.1.1.length)) :=
      isOraclePPTOn_resetRange (.const 0)
        (hW_sg_pt.comp (ComputableInPolyTime.length_bits.comp
          ((ComputableInPolyTime.fst encBits encBits).comp
            (ComputableInPolyTime.fst (encPair encBits encBits) encBits))))
    have hs4 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair (encPair encBits encBits) encBits) encUnit) encUnit
        (fun r : ((List Bool × List Bool) × List Bool) × Unit =>
          let raw := BitString.padWord (L_pair r.1.1.1.length)
            (encPair encBits encBits (r.1.1.2, r.1.2))
          if decide (raw.length = outW r.1.1.1.length) = true then
            prepareBits raw
          else
            pure ()) := by
      have hr1 := ComputableInPolyTime.fst (encPair (encPair encBits encBits) encBits) encUnit
      have hxm := (ComputableInPolyTime.fst (encPair encBits encBits) encBits).comp hr1
      have hx := (ComputableInPolyTime.fst encBits encBits).comp hxm
      have hm := (ComputableInPolyTime.snd encBits encBits).comp hxm
      have hct := (ComputableInPolyTime.snd (encPair encBits encBits) encBits).comp hr1
      have hlenx := ComputableInPolyTime.length_bits.comp hx
      have hraw := ComputableInPolyTime.bitsPadWord (hL_pair_pt.comp hlenx)
        (ComputableInPolyTime.encoding_comp (hm.prod hct))
      have hcond : ComputableInPolyTime
          (fun r : ((List Bool × List Bool) × List Bool) × Unit =>
            decide ((BitString.padWord (L_pair r.1.1.1.length)
              (encPair encBits encBits (r.1.1.2, r.1.2))).length = outW r.1.1.1.length))
          (encPair (encPair (encPair encBits encBits) encBits) encUnit) encBool :=
        ComputableInPolyTime.of_enc_eq
          ((ComputableInPolyTime.length_bits.comp hraw).unary_beq (houtW_pt.comp hlenx))
          fun _ => by
            apply congrArg encBool; apply Bool.eq_iff_iff.mpr
            simp only [encPair_apply, encBits_apply, Function.comp_apply, beq_iff_eq]
            exact decide_eq_true_iff
      exact IsOraclePPTOn.cond hcond (isOraclePPTOn_prepareBits.preprocess hraw)
        (ComputableInPolyTime.const
          (encIn := encPair (encPair (encPair encBits encBits) encBits) encUnit)
          (encOut := encUnit) ()).isOraclePPTOn
    exact hs1.bind_with (hs2.bind_with (hs3.bind_with hs4))
  obtain ⟨stateGen, hout_sg, heval_sg⟩ := exists_quantumOutputQPT_ofOraclePPTOn W_sg outW
    hW_sg_pt houtW_pt (fun n => le_max_left _ _) sgProg hsg_pt
  have heval_stateGen (lam : ℕ) (k : List Bool) :
      let x := encPair encUnary encBits (lam, k)
      stateGen.eval x =
        (BitString.uniformList lam).bind fun m =>
          (enc.eval (encPair encBits encBits (ek (unframe k), m))).map fun ct =>
            let raw := BitString.padWord (L_pair x.length) (encPair encBits encBits (m, ct))
            if hlen : raw.length = 2 * L_pair x.length + 1 then
              (QuantumState.ofBits raw).cast (hlen.trans (congrFun hout_sg x.length).symm)
            else
              (QuantumState.zero (2 * L_pair x.length + 1)).cast
                (congrFun hout_sg x.length).symm := by
    intro x
    have hcast_cast : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (ρ : QuantumState a),
        (ρ.cast h1).cast h2 = ρ.cast (h1.trans h2) := by
      rintro a b c rfl rfl ρ; rfl
    have hsg_x : stateGen.eval x =
        (ProbOracleComp.runWith (qHandler (W_sg x.length)) (sgProg x)
          (zeroDevice (W_sg x.length))).map fun p =>
          ((deviceToQuantumState p.2).traceSuffix (le_max_left _ _)).cast
            (congrFun hout_sg x.length).symm := by
      have h1 := congrArg (PMF.map (QuantumState.cast (congrFun hout_sg x.length).symm))
        (heval_sg x)
      simp only [encBits_apply, PMF.map_comp] at h1
      have hid : (QuantumState.cast (congrFun hout_sg x.length).symm ∘
          QuantumState.cast (congrFun hout_sg x.length)) = id := by
        funext ρ; rw [Function.comp_apply, hcast_cast]; rfl
      rw [hid, PMF.map_id] at h1
      exact h1
    rw [hsg_x]
    dsimp only [sgProg]
    have hunf_x : unframe x = encUnary lam := unframe_encPair _ _ _ _
    have hdrop_x : dropFrame x = k := dropFrame_encPair_encBits _ _ _
    rw [hunf_x, hdrop_x, encUnary_apply, List.length_replicate,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      PMF.map_bind, PMF.bind_map]
    refine pmf_bind_congr_support _ _ _ fun m hm => ?_
    have hmlen : m.length = lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hm
      obtain ⟨v, -, rfl⟩ := hm; exact List.length_ofFn
    dsimp only [Function.comp_apply]
    have hlam_le : lam ≤ x.length := by simp [x, encUnary_apply]; omega
    have hsk_le : (unframe k).length ≤ x.length := by
      have h1 := length_unframe_le k
      have h2 : k.length ≤ x.length := by simp [x]
      omega
    have hek_le : (ek (unframe k)).length ≤ cek * (x.length + 1) ^ dek := by
      have h1 := hpbEk (unframe k)
      simp only [encBits, Function.Embedding.coe_refl, id_eq] at h1
      exact le_trans h1 (Nat.mul_le_mul_left cek (Nat.pow_le_pow_left (by omega) dek))
    have hw_enc : enc.width (encPair encBits encBits (ek (unframe k), m)).length ≤
      W_sg x.length := by
      have h1 := hpbWe (encPair encBits encBits (ek (unframe k), m)).length
      rw [encUnary_apply, List.length_replicate] at h1
      have harg : (encPair encBits encBits (ek (unframe k), m)).length + 1 ≤
          2 * (cek * (x.length + 1) ^ dek) + 1 + x.length + 1 := by
        simp; omega
      exact le_trans (le_trans h1 (Nat.mul_le_mul_left cwe (Nat.pow_le_pow_left harg dwe)))
        (le_max_right _ _)
    rw [ProbOracleComp.runWith_bind]
    have hdw : 0 + enc.width (encPair encBits encBits (ek (unframe k), m)).length ≤ W_sg x.length :=
      by omega
    rw [← productDevice_zero hdw, runWith_shiftProgram_product hdw, PMF.map_bind, PMF.bind_map,
      ClassicalQPT.eval_eq, PMF.map_comp, ← PMF.bind_pure_comp]
    congr 1; funext p
    dsimp only [Function.comp_apply]
    rw [ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind]
    set raw := BitString.padWord (L_pair x.length) (encPair encBits encBits (m, p.1))
    by_cases hlen : raw.length = 2 * L_pair x.length + 1
    · simp only [hlen, outW, decide_true, ↓reduceIte, ↓reduceDIte]
      have hraw_le : raw.length ≤ W_sg x.length := by
        rw [hlen]; exact le_max_left _ _
      rw [runWith_prepareBits_zeroDevice raw hraw_le, pmf_map_pure]
      rw [traceSuffix_deviceToQuantumState_toDevice hraw_le (le_max_left _ _) hlen
        (QuantumState.ofBits raw), hcast_cast]
    · simp only [hlen, outW, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
        ProbOracleComp.runWith_pure, pmf_map_pure]
      have hz_le : 2 * L_pair x.length + 1 ≤ W_sg x.length := le_max_left _ _
      have hz_dev : zeroDevice (W_sg x.length) =
          (QuantumState.zero (2 * L_pair x.length + 1)).toDevice hz_le := by
        apply DeviceState.ext
        · ext u v
          rw [zeroDevice_density, QuantumState.toDevice_density, QuantumState.embedPrefix_density,
            Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
            Matrix.kroneckerMap_apply]
          simp only [QuantumState.zero_density, pureState_apply, ket_apply]
          have h0 (z : Fin (W_sg x.length) → Bool) :
              ((QuantumState.splitPrefix hz_le z).1 = (fun _ => false) ∧
               (QuantumState.splitPrefix hz_le z).2 = (fun _ => false)) ↔
              (z = fun _ => false) := by
            constructor
            · rintro ⟨h1, h2⟩; funext i
              by_cases hi : i.val < 2 * L_pair x.length + 1
              · simpa [QuantumState.splitPrefix_apply] using congrFun h1 ⟨i.val, hi⟩
              · have := congrFun h2 ⟨i.val - (2 * L_pair x.length + 1), by omega⟩
                simp only [QuantumState.splitPrefix_apply] at this
                convert this using 2; ext; simp; omega
            · intro h; subst h; constructor <;> funext i <;> rfl
          by_cases hu : u.1 = fun _ => false <;> by_cases hv : v.1 = fun _ => false
          · have hu' := (h0 u.1).mpr hu; have hv' := (h0 v.1).mpr hv
            rw [hu'.1, hu'.2, hv'.1, hv'.2, hu, hv]; simp
          · have hu' := (h0 u.1).mpr hu
            have hv' := not_and_or.mp fun h => hv ((h0 v.1).mp h)
            rcases hv' with h1 | h2
            · rw [hu'.1, hu'.2, hu]; simp [hv, h1]
            · rw [hu'.1, hu'.2, hu]; simp [hv, h2]
          · have hu' := not_and_or.mp fun h => hu ((h0 u.1).mp h)
            rcases hu' with h1 | h2
            · simp [hu, h1]
            · simp [hu, h2]
          · have hu' := not_and_or.mp fun h => hu ((h0 u.1).mp h)
            rcases hu' with h1 | h2
            · simp [hu, h1]
            · simp [hu, h2]
        · rfl
      rw [hz_dev, traceSuffix_deviceToQuantumState_toDevice hz_le (le_max_left _ _) rfl
        (QuantumState.zero (2 * L_pair x.length + 1)), hcast_cast]
  -- 3. Ver: measure `[0, q)` to recover `w`, unpack `(m, ct)`, run `dec(dk (unframe k'), ct)`.
  let W_ver (n q : ℕ) : ℕ :=
    max q (cwd * (2 * (cdk * (n + 1) ^ ddk) + 1 + q + 1) ^ dwd)
  have hW_ver_pt : ComputableInPolyTime (fun p : ℕ × ℕ => W_ver p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hn := ComputableInPolyTime.fst encUnary encUnary
    have hq := ComputableInPolyTime.snd encUnary encUnary
    have hdkB := (ComputableInPolyTime.const cdk).unary_mul'
      ((ComputableInPolyTime.unary_pow ddk).comp (hn.unary_add' (.const 1)))
    have harg :=
      ((((ComputableInPolyTime.const 2).unary_mul' hdkB).unary_add' (.const 1)).unary_add'
        hq).unary_add' (.const 1)
    exact ComputableInPolyTime.unary_max.comp
      (hq.prod ((ComputableInPolyTime.const cwd).unary_mul'
        ((ComputableInPolyTime.unary_pow dwd).comp harg)))
  let verProg (p : List Bool × ℕ) : WordOracleComp DeviceOp (List Bool) := do
    let w ← measureRange 0 p.2
    resetRange 0 (W_ver p.1.length p.2)
    let mc := unframe w
    let m := unframe mc
    let ct := dropFrame mc
    if decide (ct.length ≤ p.2) = true then
      let inp := encPair encBits encBits (dk (unframe (dropFrame p.1)), ct)
      (fun m' => [m' == m]) <$> shiftProgram 0 (dec.width inp.length) (dec.program inp)
    else
      pure [false]
  have hver_pt : IsOraclePPTOn (Operation :=
    DeviceOp) (encPair encBits encUnary) encBits verProg := by
    have hs1 : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encBits
        (fun p : List Bool × ℕ => measureRange 0 p.2) :=
      isOraclePPTOn_measureRange (.const 0) (ComputableInPolyTime.snd encBits encUnary)
    have hs2 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair encBits encUnary) encBits) encUnit
        (fun q : (List Bool × ℕ) × List Bool => resetRange 0 (W_ver q.1.1.length q.1.2)) :=
      isOraclePPTOn_resetRange (.const 0)
        (hW_ver_pt.comp
          ((ComputableInPolyTime.length_bits.comp
            ((ComputableInPolyTime.fst encBits encUnary).comp
              (ComputableInPolyTime.fst (encPair encBits encUnary) encBits))).prod
            ((ComputableInPolyTime.snd encBits encUnary).comp
              (ComputableInPolyTime.fst (encPair encBits encUnary) encBits))))
    have hs3 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair (encPair encBits encUnary) encBits) encUnit) encBits
        (fun r : ((List Bool × ℕ) × List Bool) × Unit =>
          let mc := unframe r.1.2
          let m := unframe mc
          let ct := dropFrame mc
          if decide (ct.length ≤ r.1.1.2) = true then
            let inp := encPair encBits encBits (dk (unframe (dropFrame r.1.1.1)), ct)
            (fun m' => [m' == m]) <$> shiftProgram 0 (dec.width inp.length) (dec.program inp)
          else
            pure [false]) := by
      have hr1 := ComputableInPolyTime.fst (encPair (encPair encBits encUnary) encBits) encUnit
      have hp := (ComputableInPolyTime.fst (encPair encBits encUnary) encBits).comp hr1
      have hx := (ComputableInPolyTime.fst encBits encUnary).comp hp
      have hq := (ComputableInPolyTime.snd encBits encUnary).comp hp
      have hw := (ComputableInPolyTime.snd (encPair encBits encUnary) encBits).comp hr1
      have hmc := ComputableInPolyTime.unframe.comp hw
      have hm := ComputableInPolyTime.unframe.comp hmc
      have hct := ComputableInPolyTime.dropFrame.comp hmc
      have hcond : ComputableInPolyTime
          (fun r : ((List Bool × ℕ) × List Bool) × Unit =>
            decide ((dropFrame (unframe r.1.2)).length ≤ r.1.1.2))
          (encPair (encPair (encPair encBits encUnary) encBits) encUnit) encBool :=
        ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.unary_le.comp
            ((ComputableInPolyTime.length_bits.comp hct).prod hq))
          fun _ => by simp
      have hdk := hdk_pt.comp (ComputableInPolyTime.unframe.comp
        (ComputableInPolyTime.dropFrame.comp hx))
      have hinp := ComputableInPolyTime.encoding_comp (hdk.prod hct)
      have hsh := isOraclePPTOn_shiftProgram dec.oraclePPT hinp (.const 0)
        (dec.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
      have hpost : ComputableInPolyTime
          (fun s : (((List Bool × ℕ) × List Bool) × Unit) × List Bool =>
            [s.2 == unframe (unframe s.1.1.2)])
          (encPair (encPair (encPair (encPair encBits encUnary) encBits) encUnit) encBits)
          encBits := by
        have hs1' := ComputableInPolyTime.fst
          (encPair (encPair (encPair encBits encUnary) encBits) encUnit) encBits
        have hm' := ComputableInPolyTime.snd
          (encPair (encPair (encPair encBits encUnary) encBits) encUnit) encBits
        have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
        exact hsing.comp (hm'.beq (hm.comp hs1'))
      exact IsOraclePPTOn.cond hcond (hsh.map_with hpost)
        (ComputableInPolyTime.const
          (encIn := encPair (encPair (encPair encBits encUnary) encBits) encUnit)
          (encOut := encBits) ([false] : List Bool)).isOraclePPTOn
    exact hs1.bind_with (hs2.bind_with hs3)
  obtain ⟨ver, hver⟩ := exists_quantumInputQPT_ofOraclePPTOn W_ver hW_ver_pt
    (fun _ q => le_max_left _ _) verProg hver_pt
  simp only [encBits_apply] at hver
  have hevalBit_ver_ofBits (lam : ℕ) (k' w : List Bool) {q : ℕ} (hq : w.length = q) :
      ver.evalBit (encPair encUnary encBits (lam, k')) ((QuantumState.ofBits w).cast hq) =
        let mc := unframe w
        (dec.eval (encPair encBits encBits (dk (unframe k'), dropFrame mc))).map fun m' =>
          decide (m' = unframe mc) := by
    subst hq
    set x := encPair encUnary encBits (lam, k')
    have hcast_id : (QuantumState.ofBits w).cast rfl = QuantumState.ofBits w := rfl
    rw [hcast_id, QuantumInputQPT.evalBit_eq, hver x (QuantumState.ofBits w)]
    dsimp only [verProg]
    rw [ProbOracleComp.runWith_bind, runWith_measureRange_ofBits w (le_max_left _ _),
      PMF.pure_bind, ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind]
    have hct_le : (dropFrame (unframe w)).length ≤ w.length :=
      le_trans (length_dropFrame_le _) (length_unframe_le _)
    have hdrop_x : dropFrame x = k' := dropFrame_encPair_encBits _ _ _
    simp only [hct_le, decide_true, ↓reduceIte, hdrop_x]
    have hsk_le : (unframe k').length ≤ x.length := by
      have h1 := length_unframe_le k'
      have h2 : k'.length ≤ x.length := by simp [x]
      omega
    have hdk_le : (dk (unframe k')).length ≤ cdk * (x.length + 1) ^ ddk := by
      have h1 := hpbDk (unframe k')
      simp only [encBits, Function.Embedding.coe_refl, id_eq] at h1
      exact le_trans h1 (Nat.mul_le_mul_left cdk (Nat.pow_le_pow_left (by omega) ddk))
    have hw_dec : dec.width (encPair encBits encBits
        (dk (unframe k'), dropFrame (unframe w))).length ≤ W_ver x.length w.length := by
      have h1 := hpbWd (encPair encBits encBits (dk (unframe k'), dropFrame (unframe w))).length
      rw [encUnary_apply, List.length_replicate] at h1
      have harg : (encPair encBits encBits (dk (unframe k'), dropFrame (unframe w))).length + 1 ≤
          2 * (cdk * (x.length + 1) ^ ddk) + 1 + w.length + 1 := by
        simp; omega
      exact le_trans (le_trans h1 (Nat.mul_le_mul_left cwd (Nat.pow_le_pow_left harg dwd)))
        (le_max_right _ _)
    rw [ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
    have hcomp_eq :
        (((fun w' : List Bool => w'.headD false) ∘ Prod.fst) ∘
          Prod.map (fun m' : List Bool => [m' == unframe (unframe w)])
            (id : DeviceState (W_ver x.length w.length) Unit Unit → _)) =
        (fun m' : List Bool => decide (m' = unframe (unframe w))) ∘ Prod.fst := by
      funext ⟨m', _⟩
      exact Bool.eq_iff_iff.mpr (by simp [Function.comp_apply])
    rw [hcomp_eq, ← PMF.map_comp, runWith_shiftProgram_zero_classical_eval dec _ hw_dec]
  -- 4. Correctness via `exists_max_error_msg` and `hcorr`.
  have hcorrect : Negligible fun lam =>
      (((keyGen.eval (encUnary lam)).bind fun k =>
        (stateGen.eval (encPair encUnary encBits (lam, k))).bind fun ϕ =>
          (ver.evalBit (encPair encUnary encBits (lam, k)) ϕ).map not) true).toNNReal := by
    let err (lam : ℕ) (m : List Bool) : ℝ :=
      (((gen.eval (encUnary lam)).bind fun ks =>
        (enc.eval (encPair encBits encBits (ek ks, m))).bind fun ct =>
          (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
            decide (m' ≠ m)) true).toReal
    obtain ⟨msg, hmsg_len, hmsg_max⟩ := exists_max_error_msg err
    have hmsg_pb : PolynomiallyBounded (fun lam => (msg lam).length) := by
      refine polynomiallyBounded_iff_le.mpr ⟨1, 1, fun lam => ?_⟩
      rw [hmsg_len lam]; simp
    have hnegl_msg := hcorr msg hmsg_pb
    have hle_msg (lam : ℕ) :
        (((keyGen.eval (encUnary lam)).bind fun k =>
          (stateGen.eval (encPair encUnary encBits (lam, k))).bind fun ϕ =>
            (ver.evalBit (encPair encUnary encBits (lam, k)) ϕ).map not) true).toNNReal ≤
        (((gen.eval (encUnary lam)).bind fun ks =>
          (enc.eval (encPair encBits encBits (ek ks, msg lam))).bind fun ct =>
            (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
              decide (m' ≠ msg lam)) true).toNNReal := by
      have heq_lhs :
          ((keyGen.eval (encUnary lam)).bind fun k =>
            (stateGen.eval (encPair encUnary encBits (lam, k))).bind fun ϕ =>
              (ver.evalBit (encPair encUnary encBits (lam, k)) ϕ).map not) =
          (BitString.uniformList lam).bind fun m =>
            (gen.eval (encUnary lam)).bind fun ks =>
              (enc.eval (encPair encBits encBits (ek ks, m))).bind fun ct =>
                (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                  decide (m' ≠ m) := by
        rw [heval_keyGen lam, PMF.bind_map, PMF.bind_comm]
        refine pmf_bind_congr_support _ _ _ fun ks hks => ?_
        dsimp only [Function.comp_apply]
        rw [heval_stateGen lam (BitString.padWord (L_key lam) ks), unframe_padWord, PMF.bind_bind]
        refine pmf_bind_congr_support _ _ _ fun m hm => ?_
        have hmlen : m.length = lam := by
          rw [BitString.uniformList, PMF.mem_support_map_iff] at hm
          obtain ⟨v, -, rfl⟩ := hm; exact List.length_ofFn
        rw [PMF.bind_map]
        refine pmf_bind_congr_support _ _ _ fun ct hct => ?_
        dsimp only [Function.comp_apply]
        have hraw_len : (BitString.padWord
            (L_pair (encPair encUnary encBits (lam, BitString.padWord (L_key lam) ks)).length)
            (encPair encBits encBits (m, ct))).length =
            2 * L_pair (encPair encUnary encBits (lam, BitString.padWord (L_key lam) ks)).length
              + 1 := by
          apply BitString.length_padWord
          exact le_trans (hpair_bound lam ks m ct hks hmlen hct)
            (hL_pair_mono (by simp [encUnary_apply]; omega))
        rw [dite_eq_left hraw_len, hevalBit_ver_ofBits lam (BitString.padWord (L_key lam) ks)]
        dsimp only
        rw [unframe_padWord, unframe_padWord, unframe_encPair_encBits, dropFrame_encPair_encBits,
          PMF.map_comp]
        rfl
      rw [heq_lhs, ← NNReal.coe_le_coe]
      change (((BitString.uniformList lam).bind fun m =>
        (gen.eval (encUnary lam)).bind fun ks =>
          (enc.eval (encPair encBits encBits (ek ks, m))).bind fun ct =>
            (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
              decide (m' ≠ m)) true).toReal ≤ err lam (msg lam)
      rw [BitString.uniformList, PMF.bind_map, PMF.bind_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Function.comp_apply]
      rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
      calc ((2 ^ lam : ℕ) : ℝ)⁻¹ * ∑ m : BitString lam, err lam (List.ofFn m)
          ≤ ((2 ^ lam : ℕ) : ℝ)⁻¹ * ∑ _m : BitString lam, err lam (msg lam) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hmsg_max lam m) (by positivity)
        _ = err lam (msg lam) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
    intro deg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnegl_msg deg)
      (Filter.Eventually.of_forall fun _ => zero_le)
      (Filter.Eventually.of_forall fun lam => mul_le_mul_of_nonneg_left (hle_msg lam) zero_le)
  exact ⟨{
    L_key := L_key
    polyTime_L_key := hL_key_pt
    mono_L_key := hL_key_mono
    key_bound := hkey_bound
    L_pair := L_pair
    polyTime_L_pair := hL_pair_pt
    mono_L_pair := hL_pair_mono
    pair_bound := hpair_bound
    keyGen := keyGen
    eval_keyGen := heval_keyGen
    stateGen := stateGen
    outWidth_stateGen := fun n => congrFun hout_sg n
    eval_stateGen := heval_stateGen
    ver := ver
    evalBit_ver_ofBits := hevalBit_ver_ofBits
    correct := hcorrect
  }⟩

/-- Shared `finish` verifier for both `QCCCSKE` and `QCCCPKE` `MixedOWSG` one-wayness reductions:
given `ctStar` and `(lam, (pairs, mStar))`, builds the `t(λ)`-copy basis state, invokes `A`, and
checks `dec(dk (unframe k'), ctStar) = mStar`. -/
theorem exists_owsgFinishQPT (gen enc dec : ClassicalQPT) (ek dk : List Bool → List Bool)
    (hdk_pt : ComputableInPolyTime dk encBits encBits)
    (B : ClassicalOWSGBundle gen enc dec ek dk) (t : Polynomial ℕ) (A : QuantumInputQPT) :
    let encCh := encPair encUnary (encPair (encList (encPair encBits encBits)) encBits)
    let n_in (lam : ℕ) : ℕ := 2 * lam + 1 + (2 * B.L_key lam + 1)
    ∃ finish : QuantumInputQPT,
      ∀ (lam : ℕ) (pairs : List (List Bool × List Bool)) (mStar ctStar : List Bool),
        pairs.length = t.eval lam →
        (∀ p ∈ pairs, (encPair encBits encBits p).length ≤ B.L_pair (n_in lam)) →
        finish.evalBit (encPair encBits encBits (ctStar, encCh (lam, (pairs, mStar))))
          (QuantumState.zero 0) =
        let flat := (pairs.map fun p => BitString.padWord (B.L_pair (n_in lam))
          (encPair encBits encBits p)).flatten
        (A.eval (encUnary lam) (QuantumState.ofBits flat)).bind fun k' =>
          (dec.eval (encPair encBits encBits (dk (unframe k'), ctStar))).map fun m' =>
            decide (m' = mStar) := by
  intro encCh n_in
  let outW (n : ℕ) : ℕ := 2 * B.L_pair n + 1
  let decCh := Decoder.pair Decoder.unary
    (Decoder.pair (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)) Decoder.bits)
  obtain ⟨cA, dA, hlenA⟩ := A.exists_output_length_bound
  obtain ⟨cwA, dwA, hpbWA⟩ := exists_poly_bound A.polyTime_width
  obtain ⟨cdk, ddk, hpbDk⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp hdk_pt)
  obtain ⟨cwd, dwd, hpbWd⟩ := exists_poly_bound dec.polyTime_width
  have ht_pt : ComputableInPolyTime (fun n => t.eval n) encUnary encUnary :=
    computableInPolyTime_poly_eval t
  have hnin_pt : ComputableInPolyTime n_in encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    exact ((((ComputableInPolyTime.const 2).unary_mul' hn).unary_add' (.const 1)).unary_add'
      (((ComputableInPolyTime.const 2).unary_mul' B.polyTime_L_key).unary_add' (.const 1)))
  have houtW_pt : ComputableInPolyTime outW encUnary encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' B.polyTime_L_pair).unary_add' (.const 1)
  have hnin_mono : Monotone n_in := fun a b hab => by
    have := B.mono_L_key hab; dsimp [n_in]; omega
  have houtW_mono : Monotone outW := fun a b hab => by
    have := B.mono_L_pair hab; dsimp [outW]; omega
  let qBound (n : ℕ) : ℕ := t.eval n * outW (n_in n)
  let LA (n : ℕ) : ℕ := cA * (2 * n + 1 + qBound n + 1) ^ dA
  let W_fin (n q : ℕ) : ℕ :=
    max q (max (max (qBound n) (cwA * (2 * n + 1 + qBound n + 1) ^ dwA))
      (cwd * (2 * (cdk * (LA n + 1) ^ ddk) + 1 + n + 1) ^ dwd))
  have hqB_pt : ComputableInPolyTime qBound encUnary encUnary :=
    ht_pt.unary_mul' (houtW_pt.comp hnin_pt)
  have hLA_pt : ComputableInPolyTime LA encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    have harg :=
      ((((ComputableInPolyTime.const 2).unary_mul' hn).unary_add' (.const 1)).unary_add'
        hqB_pt).unary_add' (.const 1)
    exact (ComputableInPolyTime.const cA).unary_mul' ((ComputableInPolyTime.unary_pow dA).comp harg)
  have hW_fin_pt : ComputableInPolyTime (fun p : ℕ × ℕ => W_fin p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hn := ComputableInPolyTime.fst encUnary encUnary
    have hq := ComputableInPolyTime.snd encUnary encUnary
    have hqB := hqB_pt.comp hn
    have hLA := hLA_pt.comp hn
    have hargA :=
      ((((ComputableInPolyTime.const 2).unary_mul' hn).unary_add' (.const 1)).unary_add'
        hqB).unary_add' (.const 1)
    have hWA := (ComputableInPolyTime.const cwA).unary_mul'
      ((ComputableInPolyTime.unary_pow dwA).comp hargA)
    have hdkB := (ComputableInPolyTime.const cdk).unary_mul'
      ((ComputableInPolyTime.unary_pow ddk).comp (hLA.unary_add' (.const 1)))
    have hargD :=
      ((((ComputableInPolyTime.const 2).unary_mul' hdkB).unary_add' (.const 1)).unary_add'
        hn).unary_add' (.const 1)
    have hWD := (ComputableInPolyTime.const cwd).unary_mul'
      ((ComputableInPolyTime.unary_pow dwd).comp hargD)
    exact ComputableInPolyTime.unary_max.comp
      (hq.prod (ComputableInPolyTime.unary_max.comp
        ((ComputableInPolyTime.unary_max.comp (hqB.prod hWA)).prod hWD)))
  let mkFlat (x : List Bool) : List Bool :=
    let ch := decCh.decode (dropFrame x)
    let lam := if ch.1 ≤ x.length then ch.1 else x.length
    let bw := B.L_pair (n_in lam)
    let ow := outW (n_in lam)
    ((ch.2.1.take (t.eval lam)).map fun p =>
      let u := BitString.padWord bw (encPair encBits encBits p)
      if u.length = ow then u else List.replicate ow false).flatten
  have hmkFlat_pt : ComputableInPolyTime mkFlat encBits encBits := by
    have hch := decCh.computableInPolyTime.comp ComputableInPolyTime.dropFrame
    have hlam0 := (ComputableInPolyTime.fst encUnary _).comp hch
    have hrest := (ComputableInPolyTime.snd encUnary _).comp hch
    have hpairs := (ComputableInPolyTime.fst (encList (encPair encBits encBits)) encBits).comp hrest
    have hlenx := ComputableInPolyTime.length_bits
    have hle_lam : ComputableInPolyTime
        (fun x : List Bool => decide ((decCh.decode (dropFrame x)).1 ≤ x.length))
        encBits encBool :=
      ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.unary_le.comp (hlam0.prod hlenx))
        fun _ => by simp
    have hlam : ComputableInPolyTime
        (fun x : List Bool =>
          if (decCh.decode (dropFrame x)).1 ≤ x.length then (decCh.decode (dropFrame x)).1
          else x.length) encBits encUnary :=
      ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.ite' hle_lam hlam0 hlenx)
        fun _ => by simp
    have htake := ComputableInPolyTime.listTakeWithInput hpairs (ht_pt.comp hlam)
    have hfst := ComputableInPolyTime.fst encBits (encPair encBits encBits)
    have hsnd := ComputableInPolyTime.snd encBits (encPair encBits encBits)
    have hbw := B.polyTime_L_pair.comp (hnin_pt.comp (hlam.comp hfst))
    have how := houtW_pt.comp (hnin_pt.comp (hlam.comp hfst))
    have hu := ComputableInPolyTime.bitsPadWord hbw (ComputableInPolyTime.encoding_comp hsnd)
    have heq_u : ComputableInPolyTime
        (fun q : List Bool × (List Bool × List Bool) =>
          let lam := if (decCh.decode (dropFrame q.1)).1 ≤ q.1.length
            then (decCh.decode (dropFrame q.1)).1 else q.1.length
          decide ((BitString.padWord (B.L_pair (n_in lam)) (encPair encBits encBits q.2)).length =
            outW (n_in lam)))
        (encPair encBits (encPair encBits encBits)) encBool :=
      ComputableInPolyTime.of_enc_eq
        ((ComputableInPolyTime.length_bits.comp hu).unary_beq how)
        fun _ => by
          apply congrArg encBool; apply Bool.eq_iff_iff.mpr
          simp only [encPair_apply, encBits_apply, Function.comp_apply, beq_iff_eq]
          exact decide_eq_true_iff
    have hbody : ComputableInPolyTime
        (fun q : List Bool × (List Bool × List Bool) =>
          let lam := if (decCh.decode (dropFrame q.1)).1 ≤ q.1.length
            then (decCh.decode (dropFrame q.1)).1 else q.1.length
          let u := BitString.padWord (B.L_pair (n_in lam)) (encPair encBits encBits q.2)
          if u.length = outW (n_in lam) then u else List.replicate (outW (n_in lam)) false)
        (encPair encBits (encPair encBits encBits)) encBits :=
      ComputableInPolyTime.of_enc_eq
        (ComputableInPolyTime.ite' heq_u hu ((ComputableInPolyTime.bitsReplicate false).comp how))
        fun _ => by
          dsimp only
          exact congrArg encBits (if_congr decide_eq_true_iff.symm rfl rfl)
    exact ComputableInPolyTime.bitsFlatten (ComputableInPolyTime.mapWithInput htake hbody)
  let finProg (p : List Bool × ℕ) : WordOracleComp DeviceOp (List Bool) := do
    let x := p.1
    resetRange 0 (W_fin x.length p.2)
    let flat := mkFlat x
    prepareBits flat
    let ch := decCh.decode (dropFrame x)
    let lam := if ch.1 ≤ x.length then ch.1 else x.length
    let k' ← shiftProgram 0 (A.width lam flat.length) (A.program (encUnary lam, flat.length))
    resetRange 0 (W_fin x.length p.2)
    if decide (k'.length ≤ LA x.length) = true then
      let ctStar := unframe x
      let inp := encPair encBits encBits (dk (unframe k'), ctStar)
      (fun m' => [m' == ch.2.2]) <$> shiftProgram 0 (dec.width inp.length) (dec.program inp)
    else
      pure [false]
  have hfin_pt : IsOraclePPTOn (Operation :=
    DeviceOp) (encPair encBits encUnary) encBits finProg := by
    have hx := ComputableInPolyTime.fst encBits encUnary
    have hq := ComputableInPolyTime.snd encBits encUnary
    have hs1 : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encUnit
        (fun p : List Bool × ℕ => resetRange 0 (W_fin p.1.length p.2)) :=
      isOraclePPTOn_resetRange (.const 0)
        (hW_fin_pt.comp ((ComputableInPolyTime.length_bits.comp hx).prod hq))
    have hs2 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair encBits encUnary) encUnit) encUnit
        (fun q : (List Bool × ℕ) × Unit => prepareBits (mkFlat q.1.1)) :=
      isOraclePPTOn_prepareBits.preprocess
        (hmkFlat_pt.comp (hx.comp (ComputableInPolyTime.fst (encPair encBits encUnary) encUnit)))
    have hs3 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair (encPair encBits encUnary) encUnit) encUnit) encBits
        (fun r : ((List Bool × ℕ) × Unit) × Unit =>
          let x := r.1.1.1
          let flat := mkFlat x
          let lam0 := (decCh.decode (dropFrame x)).1
          let lam := if lam0 ≤ x.length then lam0 else x.length
          shiftProgram 0 (A.width lam flat.length) (A.program (encUnary lam, flat.length))) := by
      have hx' := hx.comp ((ComputableInPolyTime.fst (encPair encBits encUnary) encUnit).comp
        (ComputableInPolyTime.fst (encPair (encPair encBits encUnary) encUnit) encUnit))
      have hflat := hmkFlat_pt.comp hx'
      have hch := decCh.computableInPolyTime.comp (ComputableInPolyTime.dropFrame.comp hx')
      have hlam0 := (ComputableInPolyTime.fst encUnary _).comp hch
      have hlenx := ComputableInPolyTime.length_bits.comp hx'
      have hle_lam : ComputableInPolyTime
          (fun r : ((List Bool × ℕ) × Unit) × Unit =>
            decide ((decCh.decode (dropFrame r.1.1.1)).1 ≤ r.1.1.1.length))
          (encPair (encPair (encPair encBits encUnary) encUnit) encUnit) encBool :=
        ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.unary_le.comp (hlam0.prod hlenx))
          fun _ => by simp
      have hlam : ComputableInPolyTime
          (fun r : ((List Bool × ℕ) × Unit) × Unit =>
            if (decCh.decode (dropFrame r.1.1.1)).1 ≤ r.1.1.1.length
            then (decCh.decode (dropFrame r.1.1.1)).1 else r.1.1.1.length)
          (encPair (encPair (encPair encBits encUnary) encUnit) encUnit) encUnary :=
        ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.ite' hle_lam hlam0 hlenx)
          fun _ => by simp
      have hfl := ComputableInPolyTime.length_bits.comp hflat
      have hargA := (ComputableInPolyTime.encoding_comp hlam).prod hfl
      exact isOraclePPTOn_shiftProgram A.oraclePPT hargA (.const 0)
        (A.polyTime_width.comp (hlam.prod hfl))
    have hs4 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair (encPair (encPair encBits encUnary) encUnit) encUnit) encBits) encUnit
        (fun s : (((List Bool × ℕ) × Unit) × Unit) × List Bool =>
          resetRange 0 (W_fin s.1.1.1.1.length s.1.1.1.2)) := by
      have hp := ((ComputableInPolyTime.fst (encPair encBits encUnary) encUnit).comp
        (ComputableInPolyTime.fst (encPair (encPair encBits encUnary) encUnit) encUnit)).comp
        (ComputableInPolyTime.fst _ encBits)
      exact isOraclePPTOn_resetRange (.const 0)
        (hW_fin_pt.comp ((ComputableInPolyTime.length_bits.comp (hx.comp hp)).prod (hq.comp hp)))
    have hs5 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair (encPair (encPair (encPair encBits encUnary) encUnit) encUnit) encBits)
          encUnit) encBits
        (fun t0 : ((((List Bool × ℕ) × Unit) × Unit) × List Bool) × Unit =>
          let x := t0.1.1.1.1.1
          let k' := t0.1.2
          let mStar := (decCh.decode (dropFrame x)).2.2
          if decide (k'.length ≤ LA x.length) = true then
            let ctStar := unframe x
            let inp := encPair encBits encBits (dk (unframe k'), ctStar)
            (fun m' => [m' == mStar]) <$> shiftProgram 0 (dec.width inp.length) (dec.program inp)
          else
            pure [false]) := by
      let e3 := encPair (encPair (encPair encBits encUnary) encUnit) encUnit
      let e4 := encPair e3 encBits
      let e5 := encPair e4 encUnit
      have ht1 := ComputableInPolyTime.fst e4 encUnit
      have hk' := (ComputableInPolyTime.snd e3 encBits).comp ht1
      have hx' := hx.comp (((ComputableInPolyTime.fst (encPair encBits encUnary) encUnit).comp
        (ComputableInPolyTime.fst (encPair (encPair encBits encUnary) encUnit) encUnit)).comp
        ((ComputableInPolyTime.fst e3 encBits).comp ht1))
      have hlenx := ComputableInPolyTime.length_bits.comp hx'
      have hcond : ComputableInPolyTime
          (fun t0 : ((((List Bool × ℕ) × Unit) × Unit) × List Bool) × Unit =>
            decide (t0.1.2.length ≤ LA t0.1.1.1.1.1.length))
          e5 encBool :=
        ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.unary_le.comp
            ((ComputableInPolyTime.length_bits.comp hk').prod (hLA_pt.comp hlenx)))
          fun _ => by simp
      have hch := decCh.computableInPolyTime.comp (ComputableInPolyTime.dropFrame.comp hx')
      have hmStar := (ComputableInPolyTime.snd (encList (encPair encBits encBits)) encBits).comp
        ((ComputableInPolyTime.snd encUnary _).comp hch)
      have hdk := hdk_pt.comp (ComputableInPolyTime.unframe.comp hk')
      have hct := ComputableInPolyTime.unframe.comp hx'
      have hinp := ComputableInPolyTime.encoding_comp (hdk.prod hct)
      have hsh := isOraclePPTOn_shiftProgram dec.oraclePPT hinp (.const 0)
        (dec.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
      have hpost : ComputableInPolyTime
          (fun u : (((((List Bool × ℕ) × Unit) × Unit) × List Bool) × Unit) × List Bool =>
            [u.2 == (decCh.decode (dropFrame u.1.1.1.1.1.1)).2.2])
          (encPair e5 encBits) encBits := by
        have hu1 := ComputableInPolyTime.fst e5 encBits
        have hm' := ComputableInPolyTime.snd e5 encBits
        have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
        exact hsing.comp (hm'.beq (hmStar.comp hu1))
      exact IsOraclePPTOn.cond hcond (hsh.map_with hpost)
        (ComputableInPolyTime.const (encOut := encBits) ([false] : List Bool)).isOraclePPTOn
    exact hs1.bind_with (hs2.bind_with (hs3.bind_with (hs4.bind_with hs5)))
  obtain ⟨finish, hfin⟩ := exists_quantumInputQPT_ofOraclePPTOn W_fin hW_fin_pt
    (fun _ q => le_max_left _ _) finProg hfin_pt
  simp only [encBits_apply] at hfin
  refine ⟨finish, fun lam pairs mStar ctStar hpairs_len hpairs_b => ?_⟩
  set x := encPair encBits encBits (ctStar, encCh (lam, (pairs, mStar)))
  have hlam_le_x : lam ≤ x.length := by
    simp [x, encCh, encUnary_apply]; omega
  have hdec_x : decCh.1 (dropFrame x) = (lam, (pairs, mStar)) := by
    dsimp only [x]; rw [dropFrame_encPair_encBits]; exact decCh.decode_enc _
  have hflat_eq : mkFlat x = (pairs.map fun p =>
      BitString.padWord (B.L_pair (n_in lam)) (encPair encBits encBits p)).flatten := by
    dsimp only [mkFlat]
    rw [hdec_x]
    simp only [hlam_le_x, ↓reduceIte, ← hpairs_len, List.take_length]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hlen : (BitString.padWord (B.L_pair (n_in lam)) (encPair encBits encBits p)).length =
        outW (n_in lam) := BitString.length_padWord (hpairs_b p hp)
    exact ite_eq_left hlen
  set flat := (pairs.map fun p =>
    BitString.padWord (B.L_pair (n_in lam)) (encPair encBits encBits p)).flatten
  have hflat_len : flat.length = t.eval lam * outW (n_in lam) := by
    have h := BitString.length_flatten_padWord (B.L_pair (n_in lam))
      (pairs.map (encPair encBits encBits)) fun w hw => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
        exact hpairs_b p hp
    simp only [List.map_map, Function.comp_def, List.length_map, hpairs_len] at h
    exact h
  have hflat_le_qB : flat.length ≤ qBound x.length := by
    rw [hflat_len]
    exact Nat.mul_le_mul (poly_eval_mono t hlam_le_x) (houtW_mono (hnin_mono hlam_le_x))
  have hflat_le_W : flat.length ≤ W_fin x.length 0 :=
    le_trans hflat_le_qB
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hwA_le : A.width lam flat.length ≤ W_fin x.length 0 := by
    have h1 := hpbWA (lam, flat.length)
    have harg : (encPair encUnary encUnary (lam, flat.length)).length + 1 ≤
        2 * x.length + 1 + qBound x.length + 1 := by
      simp [encUnary_apply]; omega
    exact le_trans (le_trans h1 (Nat.mul_le_mul_left cwA (Nat.pow_le_pow_left harg dwA)))
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  rw [QuantumInputQPT.evalBit_eq, hfin x (QuantumState.zero 0)]
  dsimp only [finProg]
  rw [ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind,
    hflat_eq, ProbOracleComp.runWith_bind, runWith_prepareBits_zeroDevice flat hflat_le_W,
    PMF.pure_bind]
  rw [hdec_x, ite_eq_left hlam_le_x, ProbOracleComp.runWith_bind]
  have hdwA : 0 + A.width lam flat.length ≤ W_fin x.length 0 := by omega
  have hdevA : (QuantumState.ofBits flat).toDevice hflat_le_W =
      productDevice (off := 0) hdwA
        ((QuantumState.ofBits flat).toDevice (A.inWidth_le lam flat.length))
        (QuantumState.zero (W_fin x.length 0 - A.width lam flat.length)) :=
    toDevice_eq_productDevice_zero_aux (A.inWidth_le lam flat.length) hwA_le _
  have hlen_u : (encUnary lam).length = lam := by simp [encUnary_apply]
  rw [hdevA, runWith_shiftProgram_product hdwA, PMF.map_bind, PMF.map_bind, PMF.bind_map,
    QuantumInputQPT.eval_eq, hlen_u, PMF.bind_map]
  refine pmf_bind_congr_support _ _ _ fun r hr => ?_
  have hk'_mem : r.1 ∈ (A.eval (encUnary lam) (QuantumState.ofBits flat)).support := by
    rw [QuantumInputQPT.eval_eq, hlen_u, PMF.mem_support_map_iff]
    exact ⟨r, hr, rfl⟩
  have hk'_len : r.1.length ≤ LA x.length := by
    have h1 := hlenA (encUnary lam) (QuantumState.ofBits flat) r.1 hk'_mem
    have harg : (encPair encBits encUnary (encUnary lam, flat.length)).length + 1 ≤
        2 * x.length + 1 + qBound x.length + 1 := by
      simp [encUnary_apply]; omega
    exact le_trans h1 (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left harg dA))
  dsimp only [Function.comp_apply]
  rw [ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind]
  simp only [hk'_len, decide_true, ↓reduceIte]
  have hunf_x : unframe x = ctStar := unframe_encPair_encBits _ _ _
  rw [hunf_x]
  have hdk_le : (dk (unframe r.1)).length ≤ cdk * (LA x.length + 1) ^ ddk := by
    have h1 := hpbDk (unframe r.1)
    simp only [encBits, Function.Embedding.coe_refl, id_eq] at h1
    have h2 := length_unframe_le r.1
    exact le_trans h1 (Nat.mul_le_mul_left cdk (Nat.pow_le_pow_left (by omega) ddk))
  have hct_le : ctStar.length ≤ x.length := by simp [x]; omega
  have hwD_le : dec.width (encPair encBits encBits (dk (unframe r.1), ctStar)).length ≤
      W_fin x.length 0 := by
    have h1 := hpbWd (encPair encBits encBits (dk (unframe r.1), ctStar)).length
    rw [encUnary_apply, List.length_replicate] at h1
    have harg : (encPair encBits encBits (dk (unframe r.1), ctStar)).length + 1 ≤
        2 * (cdk * (LA x.length + 1) ^ ddk) + 1 + x.length + 1 := by
      simp; omega
    exact le_trans (le_trans h1 (Nat.mul_le_mul_left cwd (Nat.pow_le_pow_left harg dwd)))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
  have hcomp_eq :
      (((fun w' : List Bool => w'.headD false) ∘ Prod.fst) ∘
        Prod.map (fun m' : List Bool => [m' == mStar])
          (id : DeviceState (W_fin x.length 0) Unit Unit → _)) =
      (fun m' : List Bool => decide (m' = mStar)) ∘ Prod.fst := by
    funext ⟨m', _⟩
    exact Bool.eq_iff_iff.mpr (by simp [Function.comp_apply])
  rw [hcomp_eq, ← PMF.map_comp, runWith_shiftProgram_zero_classical_eval dec _ hwD_le]

/-- Sampler `PMF.iid` pushforward helper: `t` i.i.d. `(m, ct)` pairs correspond to `t` i.i.d.
`StateGen` copies under `QuantumState.tensorTuple`. -/
theorem iid_stateGen_tensorTuple_eq (gen enc dec : ClassicalQPT)
    (ek dk : List Bool → List Bool) (B : ClassicalOWSGBundle gen enc dec ek dk)
    (lam t : ℕ) (ks : List Bool) (hks : ks ∈ (gen.eval (encUnary lam)).support)
    (A : QuantumInputQPT) :
    let k := BitString.padWord (B.L_key lam) ks
    let n_in := 2 * lam + 1 + (2 * B.L_key lam + 1)
    let pairDist : PMF (List Bool × List Bool) :=
      (BitString.uniformList lam).bind fun m =>
        (enc.eval (encPair encBits encBits (ek ks, m))).map fun ct => (m, ct)
    (PMF.iid (B.stateGen.eval (encPair encUnary encBits (lam, k))) t).bind
      (fun copies => A.eval (encUnary lam) (QuantumState.tensorTuple copies)) =
    (PMF.iid pairDist t).bind fun pairs =>
      A.eval (encUnary lam) (QuantumState.ofBits
        (((List.ofFn pairs).map fun p => BitString.padWord (B.L_pair n_in)
          (encPair encBits encBits p)).flatten)) := by
  intro k n_in pairDist
  have hxk_len : (encPair encUnary encBits (lam, k)).length = n_in := by
    have hklen : k.length = 2 * B.L_key lam + 1 := BitString.length_padWord (B.key_bound lam ks hks)
    simp [n_in, encUnary_apply, hklen]
  let encState (p : List Bool × List Bool) :
      QuantumState (B.stateGen.outWidth (encPair encUnary encBits (lam, k)).length) :=
    let raw := BitString.padWord (B.L_pair n_in) (encPair encBits encBits p)
    if hlen : raw.length = 2 * B.L_pair n_in + 1 then
      (QuantumState.ofBits raw).cast (by rw [hlen, B.outWidth_stateGen, hxk_len])
    else
      (QuantumState.zero (2 * B.L_pair n_in + 1)).cast (by rw [B.outWidth_stateGen, hxk_len])
  have hsg_map : B.stateGen.eval (encPair encUnary encBits (lam, k)) = pairDist.map encState := by
    rw [B.eval_stateGen lam k, unframe_padWord]
    dsimp only [pairDist]
    rw [PMF.map_bind]
    congr 1; funext m
    rw [PMF.map_comp]
    congr 1; funext ct
    dsimp only [encState, Function.comp_apply]
    have hpt (n₁ n₂ : ℕ) (hn : n₁ = n₂)
        (h1 : 2 * B.L_pair n₁ + 1 = B.stateGen.outWidth n₁)
        (h2 : 2 * B.L_pair n₂ + 1 = B.stateGen.outWidth n₁) :
        (let raw := BitString.padWord (B.L_pair n₁) (encPair encBits encBits (m, ct))
         if hlen : raw.length = 2 * B.L_pair n₁ + 1 then
           (QuantumState.ofBits raw).cast (hlen.trans h1)
         else (QuantumState.zero (2 * B.L_pair n₁ + 1)).cast h1) =
        (let raw := BitString.padWord (B.L_pair n₂) (encPair encBits encBits (m, ct))
         if hlen : raw.length = 2 * B.L_pair n₂ + 1 then
           (QuantumState.ofBits raw).cast (hlen.trans h2)
         else (QuantumState.zero (2 * B.L_pair n₂ + 1)).cast h2) := by
      subst hn; rfl
    exact hpt (encPair encUnary encBits (lam, k)).length n_in hxk_len
      (B.outWidth_stateGen _).symm (by rw [B.outWidth_stateGen, hxk_len])
  have hiid_map : PMF.iid (pairDist.map encState) t =
      (PMF.iid pairDist t).map (fun pairs => fun i : Fin t => encState (pairs i)) := by
    classical
    have hgen : ∀ (k0 : ℕ) (μ : PMF (List Bool × List Bool)),
        PMF.iid (μ.map encState) k0 =
        (PMF.iid μ k0).map (fun pairs i => encState (pairs i)) := by
      intro k0 μ
      induction k0 with
      | zero =>
        ext f
        simp only [PMF.iid_apply, PMF.map_apply, Finset.univ_eq_empty, Finset.prod_empty]
        have hu : ∀ g : Fin 0 → List Bool × List Bool, g = Fin.elim0 := fun g =>
          funext fun i => Fin.elim0 i
        have hf : f = fun i => encState (Fin.elim0 i) := funext fun i => Fin.elim0 i
        rw [tsum_eq_single Fin.elim0 (fun b hb => False.elim (hb (hu b))), hf, ite_eq_left rfl]
      | succ k0 ih =>
        have hsucc {α : Type} (ν : PMF α) :
            PMF.iid ν (k0 + 1) = (PMF.iid ν k0).bind fun v =>
              ν.map fun y => Fin.snoc (α := fun _ => α) v y := by
          ext w
          rw [PMF.iid_apply, PMF.bind_apply, Fin.prod_univ_castSucc]
          have hinner (v : Fin k0 → α) :
              (ν.map fun y => Fin.snoc (α := fun _ => α) v y) w =
              if v = (fun i : Fin k0 => w i.castSucc) then ν (w (Fin.last k0)) else 0 := by
            rw [PMF.map_apply]
            by_cases hv : v = fun i : Fin k0 => w i.castSucc
            · subst hv
              have hsnoc : Fin.snoc (α := fun _ => α) (fun i : Fin k0 => w i.castSucc)
                  (w (Fin.last k0)) = w := by
                funext i
                refine Fin.lastCases ?_ ?_ i <;> simp
              rw [ite_eq_left rfl, tsum_eq_single (w (Fin.last k0))]
              · rw [hsnoc, ite_eq_left rfl]
              · intro y hy
                rw [ite_eq_right]
                intro heq
                have := congrFun heq (Fin.last k0)
                simp only [Fin.snoc_last] at this
                exact hy this.symm
            · rw [ite_eq_right hv, tsum_eq_zero_iff]
              intro y
              rw [ite_eq_right]
              intro heq
              apply hv; funext i
              have := congrFun heq i.castSucc
              simpa [Fin.snoc_castSucc] using this.symm
          simp_rw [hinner]
          rw [tsum_eq_single (fun i : Fin k0 => w i.castSucc)]
          · simp [PMF.iid_apply]
          · intro b hb; rw [ite_eq_right hb, mul_zero]
        rw [hsucc (μ.map encState), ih, PMF.bind_map, hsucc μ, PMF.map_bind]
        congr 1; funext v
        simp only [Function.comp_apply, PMF.map_comp]
        congr 1; funext y
        funext i
        dsimp only [Function.comp_def]
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last, Fin.snoc_last]
        · intro j; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hgen t pairDist
  rw [hsg_map, hiid_map, PMF.bind_map]
  refine pmf_bind_congr_support _ _ _ fun pairs hpairs => ?_
  dsimp only [Function.comp_apply]
  have hp_mem (i : Fin t) : pairs i ∈ pairDist.support := by
    rw [PMF.mem_support_iff, PMF.iid_apply] at hpairs
    rw [PMF.mem_support_iff]
    intro h0
    apply hpairs
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  have hp_len (i : Fin t) :
      (BitString.padWord (B.L_pair n_in) (encPair encBits encBits (pairs i))).length =
        B.stateGen.outWidth (encPair encUnary encBits (lam, k)).length := by
    have hm := hp_mem i
    simp only [pairDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
    obtain ⟨m, hm_supp, ct, hct_supp, hpeq⟩ := hm
    have hmlen : m.length = lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hm_supp
      obtain ⟨v, -, rfl⟩ := hm_supp; exact List.length_ofFn
    rw [← hpeq, B.outWidth_stateGen, hxk_len]
    apply BitString.length_padWord
    exact le_trans (B.pair_bound lam ks m ct hks hmlen hct_supp)
      (B.mono_L_pair (by dsimp [n_in]; omega))
  have hf_eq : (fun i : Fin t => encState (pairs i)) =
      fun i : Fin t =>
        (QuantumState.ofBits (BitString.padWord (B.L_pair n_in)
          (encPair encBits encBits (pairs i)))).cast (hp_len i) := by
    funext i
    have hli : (BitString.padWord (B.L_pair n_in) (encPair encBits encBits (pairs i))).length =
        2 * B.L_pair n_in + 1 := by
      rw [hp_len i, B.outWidth_stateGen, hxk_len]
    dsimp only [encState]
    rw [dite_eq_left hli]
  rw [hf_eq, tensorTuple_ofBits_eq_ofBits_flatten]
  have hof_map :
      List.ofFn (fun i : Fin t => BitString.padWord (B.L_pair n_in)
        (encPair encBits encBits (pairs i))) =
      (List.ofFn pairs).map fun p => BitString.padWord (B.L_pair n_in)
        (encPair encBits encBits p) := by
    simp [List.map_ofFn]; rfl
  have hcast_eval : ∀ {q₁ q₂ : ℕ} (h : q₁ = q₂) (ρ : QuantumState q₁),
      A.eval (encUnary lam) (ρ.cast h) = A.eval (encUnary lam) ρ := by
    intro q₁ q₂ h ρ; subst h; rfl
  rw [hcast_eval, hof_map]

end Papers.arxiv_2506_19542
