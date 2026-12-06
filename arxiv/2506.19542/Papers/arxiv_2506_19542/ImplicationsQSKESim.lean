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

public import Papers.arxiv_2506_19542.ImplicationsQSKEHelpers
import Papers.arxiv_2506_19542.ImplicationsHelpers
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind

/-!
# Adaptive IND-CPA Simulator for `(Q, Q, Q)`-iO `QSKE`

This module constructs the single-shot uniform `QuantumInputQPT` simulator `exists_qskeSimulator`
used in `Papers.arxiv_2506_19542.ImplicationsQSKE` (`thm:QQQ_QSKE`): given `ℓ(λ)` independent
quantum obfuscation states tensored on the front `q_in = ℓ(λ) · wObf(λ)` qubits, it faithfully
simulates the adaptive quantum-stateful `QSKEScheme.indCpaGame` of any polynomial-resource
adversary `A` by swapping fresh supply copies into the adversary's ciphertext slots on `true`
message bits and generating fresh `O.obf(Z_{m, s})` on disjoint scratch wires for `false` bits.

## Main results

* `exists_qskeSimulator`: constructs the single-shot adaptive IND-CPA simulator and proves its
  exact `PMF` semantics on `PMF.iid μ (ℓ.eval lam)`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Quantum
open Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

private theorem toDevice_cast_tensor {q₁ q₂ q₃ M : ℕ} (h : q₁ = q₂) (hM : q₂ + q₃ ≤ M)
    (ρ₁ : QuantumState q₁) (ρ₃ : QuantumState q₃) :
    ((ρ₁.cast h).tensor ρ₃).toDevice hM = (ρ₁.tensor ρ₃).toDevice (h ▸ hM) := by subst h; rfl

private theorem toDevice_tensor_cast {q₁ q₂ q₃ M : ℕ} (h : q₂ = q₃) (hM : q₁ + q₃ ≤ M)
    (ρ₁ : QuantumState q₁) (ρ₂ : QuantumState q₂) :
    (ρ₁.tensor (ρ₂.cast h)).toDevice hM = (ρ₁.tensor ρ₂).toDevice (h ▸ hM) := by subst h; rfl

private theorem quantumState_cast_cast {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (ρ : QuantumState a) : (ρ.cast h1).cast h2 = ρ.cast (h1.trans h2) := by subst h1; subst h2; rfl

private theorem tensor_assoc_cast {q₁ q₂ q₃ : ℕ} (a : QuantumState q₁) (b : QuantumState q₂)
    (c : QuantumState q₃) :
    ((a.tensor b).tensor c).cast (Nat.add_assoc q₁ q₂ q₃) = a.tensor (b.tensor c) := by
  ext u v
  simp only [QuantumState.cast_density, QuantumState.tensor_density, Matrix.reindex_apply,
    Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  have h1 (x : Fin (q₁ + (q₂ + q₃)) → Bool) : (QuantumState.splitAdd q₁ q₂
      (QuantumState.splitAdd (q₁ + q₂) q₃ (x ∘ Fin.cast (Nat.add_assoc q₁ q₂ q₃))).1).1 =
      (QuantumState.splitAdd q₁ (q₂ + q₃) x).1 :=
    funext fun i => congrArg x (Fin.ext (by simp))
  have h2 (x : Fin (q₁ + (q₂ + q₃)) → Bool) : (QuantumState.splitAdd q₁ q₂
      (QuantumState.splitAdd (q₁ + q₂) q₃ (x ∘ Fin.cast (Nat.add_assoc q₁ q₂ q₃))).1).2 =
      (QuantumState.splitAdd q₂ q₃ (QuantumState.splitAdd q₁ (q₂ + q₃) x).2).1 :=
    funext fun i => congrArg x (Fin.ext (by simp))
  have h3 (x : Fin (q₁ + (q₂ + q₃)) → Bool) :
      (QuantumState.splitAdd (q₁ + q₂) q₃ (x ∘ Fin.cast (Nat.add_assoc q₁ q₂ q₃))).2 =
      (QuantumState.splitAdd q₂ q₃ (QuantumState.splitAdd q₁ (q₂ + q₃) x).2).2 :=
    funext fun i => congrArg x (Fin.ext (by simp; omega))
  rw [h1 u, h1 v, h2 u, h2 v, h3 u, h3 v, mul_assoc]

private theorem toDevice_four_cast {q₁ q₂ q₃ q₄ q23 q34 M : ℕ}
    (h23 : q₂ + q₃ = q23) (h34 : q₃ + q₄ = q34)
    (hM1 : q₁ + (q23 + q₄) ≤ M) (hM2 : q₁ + (q₂ + q34) ≤ M)
    (a : QuantumState q₁) (b : QuantumState q₂) (c : QuantumState q₃) (d : QuantumState q₄) :
    (a.tensor (((b.tensor c).cast h23).tensor d)).toDevice hM1 =
    (a.tensor (b.tensor ((c.tensor d).cast h34))).toDevice hM2 := by
  subst h23; subst h34; simp only [QuantumState.cast_rfl]
  rw [← tensor_assoc_cast b c d, toDevice_tensor_cast (Nat.add_assoc q₂ q₃ q₄)]

private theorem iterate_succ_front {ι : Type*} {spec : OracleSpec ι} {α : Type*}
    (f : α → OracleComp spec α) (n : ℕ) (a : α) :
    OracleComp.iterate (n + 1) f a = f a >>= OracleComp.iterate n f := by
  induction n generalizing a with
  | zero =>
    rw [OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind,
      show OracleComp.iterate 0 f = pure from funext (OracleComp.iterate_zero f), bind_pure]
  | succ n ihn => rw [OracleComp.iterate_succ, ihn a, bind_assoc]; rfl

private theorem toDevice_tensor_zero_right {q M : ℕ} (hM : q + 0 ≤ M) (ρ : QuantumState q) :
    (ρ.tensor (QuantumState.zero 0)).toDevice hM = ρ.toDevice (by omega) := by
  have h3 : (ρ.tensor (QuantumState.zero 0)).embedPrefix hM = ρ.embedPrefix (by omega) := by
    ext u v
    simp only [QuantumState.embedPrefix_density, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, QuantumState.tensor_density,
      QuantumState.zero_density, pureState_apply, ket_apply,
      show ∀ z : Fin 0 → Bool, z = fun _ => false from fun z => funext fun i => Fin.elim0 i,
      ↓reduceIte, star_one, mul_one]; congr 1
  exact DeviceState.ext (by ext p r; simp only [QuantumState.toDevice_density, h3])
    (Subsingleton.elim _ _)

private theorem pmf_iid_succ_eq {α : Type*} (μ : PMF α) (n : ℕ) :
    PMF.iid μ (n + 1) = μ.bind fun hd => (PMF.iid μ n).map (Fin.cons hd) := rfl

private theorem pmf_iid_congr_eq {α : Type*} (μ : PMF α) {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    PMF.iid μ n₁ = (PMF.iid μ n₂).map (fun f => f ∘ Fin.cast h) := by
  subst h; exact (PMF.map_id _).symm

private theorem padSupply_congr {w u₁ u₂ n₁ n₂ : ℕ} (hu : u₁ = u₂) (hn : n₁ = n₂)
    (g : Fin n₂ → QuantumState w) :
    padSupply u₁ (g ∘ Fin.cast hn) = (padSupply u₂ g).cast (by subst hu; subst hn; rfl) := by
  subst hu; subst hn; rfl

private theorem traceSuffix_cast_eq {w₁ w₂ wS : ℕ} (hw : w₁ = w₂) (h1 : w₁ ≤ wS) (h2 : w₂ ≤ wS)
    (ρ : QuantumState wS) : (ρ.traceSuffix h1).cast hw = ρ.traceSuffix h2 := by subst hw; rfl

/-- Single-shot `QuantumInputQPT` simulator for `thm_QQQ_QSKE`: given `encUnary lam` and
`tensorTuple f` for `ℓ(lam)` quantum obfuscations on `ℓ(lam) * O.outWidth lam (m lam) (s lam)`
qubits, simulates the full adaptive `QSKEScheme.indCpaGame A lam b` where each ciphertext of message
`msg` is slot-packed into `N * slotW N` qubits (`N = 2 * (2 * lam + 1 + m lam) + 1 + msg.length`).
-/
theorem exists_qskeSimulator (O : QuantumEncObf)
    (m s slotW : ℕ → ℕ)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hs_pt : ComputableInPolyTime s encUnary encUnary)
    (hslotW_pt : ComputableInPolyTime slotW encUnary encUnary)
    (hs_pos : ∀ lam, 1 ≤ s lam)
    (hslotW_mono : ∀ {a c : ℕ}, a ≤ c → slotW a ≤ slotW c)
    (hwObf_le_slotW : ∀ lam n, lam ≤ n → O.outWidth lam (m lam) (s lam) ≤ slotW n)
    (A : QSKEIndCpaAdversary)
    (pMsg pCls pQ : Polynomial ℕ)
    (hres : ∀ (lam Lc Wq : ℕ),
      (∀ t ≤ A.q₁ lam, ∀ cls q,
        IndCpaReachPre false A.queryStep lam Lc Wq t cls q →
          cls.length ≤ pCls.eval (lam + Lc + Wq) ∧ q ≤ pQ.eval (lam + Lc + Wq) ∧
          (t < A.q₁ lam → ∀ (ρ : QuantumState q) out ρ',
            (out, ρ') ∈ (A.queryStep.eval cls ρ).support →
              (unframe out).length ≤ pMsg.eval lam)) ∧
      (∀ cls q, IndCpaReachPre false A.queryStep lam Lc Wq (A.q₁ lam) cls q →
        ∀ (ρ : QuantumState q) chOut ρc,
          (chOut, ρc) ∈ (A.chooseChallenge.eval cls ρ).support →
          (unframe chOut).length = (unframe (dropFrame chOut)).length →
          (unframe chOut).length ≤ pMsg.eval lam) ∧
      (∀ t ≤ A.q₂ lam, ∀ cls q,
        IndCpaReachPost false A.q₁ A.queryStep A.chooseChallenge lam Lc Wq t cls q →
          cls.length ≤ pCls.eval (lam + Lc + Wq) ∧ q ≤ pQ.eval (lam + Lc + Wq) ∧
          (t < A.q₂ lam → ∀ (ρ : QuantumState q) out ρ',
            (out, ρ') ∈ (A.queryStep.eval cls ρ).support →
              (unframe out).length ≤ pMsg.eval lam)))
    (ℓ : Polynomial ℕ)
    (hℓ : ∀ lam, (A.q₁ lam + 1 + A.q₂ lam) * pMsg.eval lam ≤ ℓ.eval lam)
    (b : Bool) :
    ∃ B : QuantumInputQPT, ∀ (lam : ℕ)
      (μ : PMF (QuantumState (O.outWidth lam (m lam) (s lam)))),
      ((PMF.iid μ (ℓ.eval lam)).bind fun f =>
        B.evalBit (encUnary lam) (QuantumState.tensorTuple f)) =
      let wObf := O.outWidth lam (m lam) (s lam)
      let μZ : PMF (QuantumState wObf) :=
        (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).map
          (QuantumState.cast (by rw [size_zeroCircuit (hs_pos lam)]))
      let ctN (msgLen : ℕ) : ℕ := 2 * (2 * lam + 1 + m lam) + 1 + msgLen
      let encSim (msg : List Bool) : PMF (QuantumState (ctN msg.length * slotW (ctN msg.length))) :=
        (sampleBitList μ μZ msg).map fun os =>
          if hlen : os.length ≤ ctN msg.length then
            (packSlots (hwObf_le_slotW lam (ctN msg.length) (by dsimp only [ctN]; omega))
              os).embedPrefix (Nat.mul_le_mul_right _ hlen)
          else QuantumState.zero _
      let stepSim (st : List Bool × (q : ℕ) × QuantumState q) :
          PMF (List Bool × (q : ℕ) × QuantumState q) :=
        (A.queryStep.eval st.1 st.2.2).bind fun ⟨out, ρ'⟩ =>
          (encSim (unframe out)).map fun ct => (dropFrame out, ⟨_, ρ'.tensor ct⟩)
      (bindIterate (A.q₁ lam) stepSim (encUnary lam, ⟨0, QuantumState.zero 0⟩)).bind fun st1 =>
        (A.chooseChallenge.eval st1.1 st1.2.2).bind fun ⟨chOut, ρc⟩ =>
          let m₀ := unframe chOut
          let rest := dropFrame chOut
          let m₁ := unframe rest
          let cls' := dropFrame rest
          if m₀.length = m₁.length then
            (encSim (if b then m₁ else m₀)).bind fun ctStar =>
              (bindIterate (A.q₂ lam) stepSim (cls', ⟨_, ρc.tensor ctStar⟩)).bind fun st2 =>
                A.finish.evalBit st2.1 st2.2.2
          else PMF.pure false := by
  let wObf (lam : ℕ) : ℕ := O.outWidth lam (m lam) (s lam)
  have hwObf_pt : ComputableInPolyTime wObf encUnary encUnary :=
    O.polyTime_outWidth.comp (((ComputableInPolyTime.id' (encIn := encUnary)).prod hm_pt).prod
      hs_pt)
  let ctN (lam msgLen : ℕ) : ℕ := 2 * (2 * lam + 1 + m lam) + 1 + msgLen
  let ctW (lam msgLen : ℕ) : ℕ := ctN lam msgLen * slotW (ctN lam msgLen)
  let Nmax (lam : ℕ) : ℕ := ctN lam (pMsg.eval lam)
  let Wq (lam : ℕ) : ℕ := Nmax lam * slotW (Nmax lam)
  let clsB (lam : ℕ) : ℕ := pCls.eval (lam + Wq lam)
  let qB (lam : ℕ) : ℕ := pQ.eval (lam + Wq lam)
  have hctN_pt : ComputableInPolyTime (fun p : ℕ × ℕ => ctN p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hlam := ComputableInPolyTime.fst encUnary encUnary
    have hml := ComputableInPolyTime.snd encUnary encUnary
    exact ((((ComputableInPolyTime.const 2).unary_mul'
      ((((ComputableInPolyTime.const 2).unary_mul' hlam).unary_add' (.const 1)).unary_add'
        (hm_pt.comp hlam))).unary_add' (.const 1)).unary_add' hml)
  have hctW_pt : ComputableInPolyTime (fun p : ℕ × ℕ => ctW p.1 p.2)
      (encPair encUnary encUnary) encUnary :=
    hctN_pt.unary_mul' (hslotW_pt.comp hctN_pt)
  have hNmax_pt : ComputableInPolyTime Nmax encUnary encUnary :=
    hctN_pt.comp ((ComputableInPolyTime.id' (encIn := encUnary)).prod
      (computableInPolyTime_poly_eval pMsg))
  have hWq_pt : ComputableInPolyTime Wq encUnary encUnary :=
    hNmax_pt.unary_mul' (hslotW_pt.comp hNmax_pt)
  have hclsB_pt : ComputableInPolyTime clsB encUnary encUnary :=
    (computableInPolyTime_poly_eval pCls).comp
      ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' hWq_pt)
  have hqB_pt : ComputableInPolyTime qB encUnary encUnary :=
    (computableInPolyTime_poly_eval pQ).comp
      ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' hWq_pt)
  obtain ⟨c1, d1, hpb1⟩ := exists_poly_bound A.queryStep.polyTime_width
  obtain ⟨c2, d2, hpb2⟩ := exists_poly_bound A.chooseChallenge.polyTime_width
  obtain ⟨c3, d3, hpb3⟩ := exists_poly_bound A.finish.polyTime_width
  have hzr_pt : ComputableInPolyTime
      (fun lam : ℕ => (⟨m lam, zeroCircuit (m lam) (s lam)⟩ : BoolCircuit))
      encUnary (Boolean.encCircuit 1) :=
    computableInPolyTime_zeroCircuit.comp (hm_pt.prod hs_pt)
  have hWobf_base : ComputableInPolyTime
      (fun lam => O.width lam (m lam) (zeroCircuit (m lam) (s lam)).size)
      encUnary encUnary :=
    O.polyTime_width.comp
      (((ComputableInPolyTime.id' (encIn := encUnary)).prod hm_pt).prod
        (computableInPolyTime_circuit_size.comp hzr_pt))
  obtain ⟨cO, dO, hpbO⟩ := exists_poly_bound hWobf_base
  let argAdv (lam : ℕ) : ℕ := 2 * clsB lam + 1 + qB lam + 1
  let W_adv (lam : ℕ) : ℕ :=
    max (qB lam + Wq lam) (c1 * (argAdv lam) ^ d1 + c2 * (argAdv lam) ^ d2 + c3 * (argAdv lam) ^ d3)
  let W_obf (lam : ℕ) : ℕ := cO * (lam + 1) ^ dO
  let W_sim (n q_in : ℕ) : ℕ := q_in + W_adv n + W_obf n
  have hargAdv_pt : ComputableInPolyTime argAdv encUnary encUnary :=
    ((((ComputableInPolyTime.const 2).unary_mul' hclsB_pt).unary_add' (.const 1)).unary_add'
      hqB_pt).unary_add' (.const 1)
  have hWadv_pt : ComputableInPolyTime W_adv encUnary encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((hqB_pt.unary_add' hWq_pt).prod
        ((((ComputableInPolyTime.const c1).unary_mul'
            ((ComputableInPolyTime.unary_pow d1).comp hargAdv_pt)).unary_add'
          ((ComputableInPolyTime.const c2).unary_mul'
            ((ComputableInPolyTime.unary_pow d2).comp hargAdv_pt))).unary_add'
          ((ComputableInPolyTime.const c3).unary_mul'
            ((ComputableInPolyTime.unary_pow d3).comp hargAdv_pt))))
  have hWobf_pt : ComputableInPolyTime W_obf encUnary encUnary :=
    (ComputableInPolyTime.const cO).unary_mul'
      ((ComputableInPolyTime.unary_pow dO).comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))
  have hWsim_pt : ComputableInPolyTime (fun p : ℕ × ℕ => W_sim p.1 p.2)
      (encPair encUnary encUnary) encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).unary_add'
      (hWadv_pt.comp (ComputableInPolyTime.fst encUnary encUnary))).unary_add'
      (hWobf_pt.comp (ComputableInPolyTime.fst encUnary encUnary))
  have hw_bound {f : ℕ → ℕ → ℕ} {c d : ℕ}
      (hf : ∀ p : ℕ × ℕ, f p.1 p.2 ≤ c * ((encPair encUnary encUnary p).length + 1) ^ d)
      (lam clsLen q : ℕ) (hcls : clsLen ≤ clsB lam) (hq : q ≤ qB lam) :
      f clsLen q ≤ c * (argAdv lam) ^ d := by
    have hp := hf (clsLen, q)
    simp only [encUnary_apply, List.length_replicate, length_encPair] at hp
    exact hp.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by dsimp only [argAdv]; omega) d))
  have hw_qs_le (lam clsLen q : ℕ) (hcls : clsLen ≤ clsB lam) (hq : q ≤ qB lam) :
      A.queryStep.width clsLen q ≤ W_adv lam := by
    have := hw_bound hpb1 lam clsLen q hcls hq; dsimp only [W_adv]; omega
  have hw_ch_le (lam clsLen q : ℕ) (hcls : clsLen ≤ clsB lam) (hq : q ≤ qB lam) :
      A.chooseChallenge.width clsLen q ≤ W_adv lam := by
    have := hw_bound hpb2 lam clsLen q hcls hq; dsimp only [W_adv]; omega
  have hw_fin_le (lam clsLen q : ℕ) (hcls : clsLen ≤ clsB lam) (hq : q ≤ qB lam) :
      A.finish.width clsLen q ≤ W_adv lam := by
    have := hw_bound hpb3 lam clsLen q hcls hq; dsimp only [W_adv]; omega
  have hw_obf_le (lam : ℕ) :
      O.width lam (m lam) (zeroCircuit (m lam) (s lam)).size ≤ W_obf lam := by
    have hp := hpbO lam
    simpa only [encUnary_apply, List.length_replicate] using hp
  have hctW_le_Wq (lam msgLen : ℕ) (hml : msgLen ≤ pMsg.eval lam) :
      ctW lam msgLen ≤ Wq lam := by
    have hN : ctN lam msgLen ≤ Nmax lam := by dsimp only [ctN, Nmax]; omega
    exact Nat.mul_le_mul hN (hslotW_mono hN)
  -- Quantum bit-by-bit ciphertext-slot encryption sub-program.
  let eEncSt := encPair encUnary encUnary
  let encBitStep (lam q_in q_base slotWN : ℕ) (msg : List Bool) (st : ℕ × ℕ) :
      WordOracleComp DeviceOp (ℕ × ℕ) :=
    if msg.getD st.1 false then do
      swapBlock (st.2 * wObf lam) (q_in + q_base + st.1 * slotWN) (wObf lam)
      pure (st.1 + 1, st.2 + 1)
    else do
      let Z : BoolCircuit := ⟨m lam, zeroCircuit (m lam) (s lam)⟩
      shiftProgram (q_in + W_adv lam) (O.width lam Z.1 Z.2.size) (O.program (lam, Z))
      swapBlock (q_in + q_base + st.1 * slotWN) (q_in + W_adv lam) (wObf lam)
      resetRange (q_in + W_adv lam) (W_obf lam)
      pure (st.1 + 1, st.2)
  let encMsgProg (lam q_in q_base used : ℕ) (msg : List Bool) : WordOracleComp DeviceOp ℕ :=
    let N := ctN lam msg.length
    Prod.snd <$> OracleComp.iterate (min msg.length (pMsg.eval lam))
      (encBitStep lam q_in q_base (slotW N) msg) (0, used)
  let eEncIn := encPair (encPair encUnary encUnary)
    (encPair (encPair encUnary encUnary) encBits)
  have hencMsg_pt : IsOraclePPTOn (Operation := DeviceOp) eEncIn encUnary
      (fun p : (ℕ × ℕ) × ((ℕ × ℕ) × List Bool) =>
        encMsgProg p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) := by
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary)
      (encPair (encPair encUnary encUnary) encBits)
    have hp2 := ComputableInPolyTime.snd (encPair encUnary encUnary)
      (encPair (encPair encUnary encUnary) encBits)
    have hlam := (ComputableInPolyTime.fst encUnary encUnary).comp hp1
    have hqin := (ComputableInPolyTime.snd encUnary encUnary).comp hp1
    have hp21 := (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).comp hp2
    have hqbase := (ComputableInPolyTime.fst encUnary encUnary).comp hp21
    have hused0 := (ComputableInPolyTime.snd encUnary encUnary).comp hp21
    have hmsg := (ComputableInPolyTime.snd (encPair encUnary encUnary) encBits).comp hp2
    have hmsgLen := ComputableInPolyTime.length_bits.comp hmsg
    have hslotWN := hslotW_pt.comp (hctN_pt.comp (hlam.prod hmsgLen))
    have hcount : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ((ℕ × ℕ) × List Bool) => min p.2.2.length (pMsg.eval p.1.1))
        eEncIn encUnary := by
      have h2 := (computableInPolyTime_poly_eval pMsg).comp hlam
      exact poly_congr (ComputableInPolyTime.ite' (hmsgLen.unary_le' h2) hmsgLen h2) fun p => by
        by_cases h : p.2.2.length ≤ pMsg.eval p.1.1
        · simp [h]
        · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]
    have hstep_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair eEncIn eEncSt) eEncSt
        (fun q => encBitStep q.1.1.1 q.1.1.2 q.1.2.1.1 (slotW (ctN q.1.1.1 q.1.2.2.length))
          q.1.2.2 q.2) := by
      have hq1 := ComputableInPolyTime.fst eEncIn eEncSt
      have hst := ComputableInPolyTime.snd eEncIn eEncSt
      have hidx := (ComputableInPolyTime.fst encUnary encUnary).comp hst
      have hused := (ComputableInPolyTime.snd encUnary encUnary).comp hst
      have hlamQ := hlam.comp hq1
      have hqinQ := hqin.comp hq1
      have hqbaseQ := hqbase.comp hq1
      have hmsgQ := hmsg.comp hq1
      have hslotQ := hslotWN.comp hq1
      have hwQ := hwObf_pt.comp hlamQ
      have hdstQ := (hqinQ.unary_add' hqbaseQ).unary_add' (hidx.unary_mul' hslotQ)
      have hcond := ComputableInPolyTime.bitsGetDWithInput hmsgQ hidx false
      have hbrT : IsOraclePPTOn (Operation := DeviceOp) (encPair eEncIn eEncSt) eEncSt
          (fun q => do
            swapBlock (q.2.2 * wObf q.1.1.1)
              (q.1.1.2 + q.1.2.1.1 + q.2.1 * slotW (ctN q.1.1.1 q.1.2.2.length))
              (wObf q.1.1.1)
            pure (q.2.1 + 1, q.2.2 + 1)) := by
        have hsw := isOraclePPTOn_swapBlock (hused.unary_mul' hwQ) hdstQ hwQ
        have hfin : ComputableInPolyTime
            (fun r : (((ℕ × ℕ) × ((ℕ × ℕ) × List Bool)) × (ℕ × ℕ)) × Unit =>
              (r.1.2.1 + 1, r.1.2.2 + 1))
            (encPair (encPair eEncIn eEncSt) encUnit) eEncSt := by
          have hr1 := ComputableInPolyTime.fst (encPair eEncIn eEncSt) encUnit
          exact ((hidx.comp hr1).unary_add' (.const 1)).prod
            ((hused.comp hr1).unary_add' (.const 1))
        exact hsw.bind_with hfin.isOraclePPTOn
      have hbrF : IsOraclePPTOn (Operation := DeviceOp) (encPair eEncIn eEncSt) eEncSt
          (fun q => do
            let Z : BoolCircuit := ⟨m q.1.1.1, zeroCircuit (m q.1.1.1) (s q.1.1.1)⟩
            shiftProgram (q.1.1.2 + W_adv q.1.1.1) (O.width q.1.1.1 Z.1 Z.2.size)
              (O.program (q.1.1.1, Z))
            swapBlock (q.1.1.2 + q.1.2.1.1 + q.2.1 * slotW (ctN q.1.1.1 q.1.2.2.length))
              (q.1.1.2 + W_adv q.1.1.1) (wObf q.1.1.1)
            resetRange (q.1.1.2 + W_adv q.1.1.1) (W_obf q.1.1.1)
            pure (q.2.1 + 1, q.2.2)) := by
        have hoffQ := hqinQ.unary_add' (hWadv_pt.comp hlamQ)
        have h1 := isOraclePPTOn_shiftProgram O.oraclePPT (hlamQ.prod (hzr_pt.comp hlamQ))
          hoffQ (hWobf_base.comp hlamQ)
        let e1 := encPair (encPair eEncIn eEncSt) encUnit
        have h1p := ComputableInPolyTime.fst (encPair eEncIn eEncSt) encUnit
        have h2 := isOraclePPTOn_swapBlock (hdstQ.comp h1p) (hoffQ.comp h1p) (hwQ.comp h1p)
        let e2 := encPair e1 encUnit
        have h2p := ComputableInPolyTime.fst e1 encUnit
        have h3 := isOraclePPTOn_resetRange (hoffQ.comp (h1p.comp h2p))
          (hWobf_pt.comp (hlamQ.comp (h1p.comp h2p)))
        have h4 : ComputableInPolyTime
            (fun r : (((((ℕ × ℕ) × ((ℕ × ℕ) × List Bool)) × (ℕ × ℕ)) × Unit) × Unit) × Unit =>
              (r.1.1.1.2.1 + 1, r.1.1.1.2.2))
            (encPair e2 encUnit) eEncSt := by
          have hr1 := ComputableInPolyTime.fst e2 encUnit
          exact ((hidx.comp (h1p.comp (h2p.comp hr1))).unary_add' (.const 1)).prod
            (hused.comp (h1p.comp (h2p.comp hr1)))
        exact h1.bind_with (h2.bind_with (h3.bind_with h4.isOraclePPTOn))
      exact IsOraclePPTOn.cond hcond hbrT hbrF
    let invE (p : (ℕ × ℕ) × ((ℕ × ℕ) × List Bool)) (i : ℕ) (st : ℕ × ℕ) : Prop :=
      st.1 = i ∧ st.2 ≤ p.2.1.2 + i
    have hinvE_step : ∀ p i st, i < min p.2.2.length (pMsg.eval p.1.1) → invE p i st →
        ∀ next ∈ OracleComp.support
          (encBitStep p.1.1 p.1.2 p.2.1.1 (slotW (ctN p.1.1 p.2.2.length)) p.2.2 st),
          invE p (i + 1) next := by
      intro p i st _ ⟨h1, h2⟩ next hnext
      dsimp only [encBitStep] at hnext
      by_cases hb : p.2.2.getD st.1 false = true
      · simp only [hb, ↓reduceIte] at hnext
        obtain ⟨_, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        have heq := OracleComp.eq_of_mem_supportWith_pure hnext; subst heq
        exact ⟨by omega, by omega⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnext
        obtain ⟨_, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        have heq := OracleComp.eq_of_mem_supportWith_pure hnext; subst heq
        exact ⟨by omega, by omega⟩
    let szE (p : (ℕ × ℕ) × ((ℕ × ℕ) × List Bool)) : ℕ :=
      2 * p.2.2.length + 1 + (p.2.1.2 + p.2.2.length)
    have hszE_pb : PolyBounded (fun p => (eEncIn p).length) szE :=
      ((((ComputableInPolyTime.const 2).unary_mul' hmsgLen).unary_add' (.const 1)).unary_add'
        (hused0.unary_add' hmsgLen)).polyBounded
    have hiter := (IsOraclePPTOn.iterateWith_spec (Operation := DeviceOp)
      (input := eEncIn) (stateEncoding := eEncSt)
      (count := fun p => min p.2.2.length (pMsg.eval p.1.1))
      (initial := fun p => (0, p.2.1.2))
      (step := fun p st => encBitStep p.1.1 p.1.2 p.2.1.1
        (slotW (ctN p.1.1 p.2.2.length)) p.2.2 st)
      hcount ((ComputableInPolyTime.const 0).prod hused0) hstep_pt invE
      (fun _ => ⟨rfl, by omega⟩) hinvE_step hszE_pb
      (fun p i st hi ⟨h1, h2⟩ => by
        have him : i ≤ p.2.2.length := le_trans hi (Nat.min_le_left _ _)
        simp only [eEncSt, length_encPair, encUnary_apply, List.length_replicate, szE]
        omega)).1
    exact hiter.map (ComputableInPolyTime.snd encUnary encUnary)
  -- Exact execution semantics of `encMsgProg` on `(padSupply used g).tensor ρ_A`.
  have hencMsg_eval : ∀ {β : Type} (lam tot used remLen q_A : ℕ)
      (htot : used + remLen = tot)
      (msg : List Bool) (hmsg : msg.length ≤ pMsg.eval lam)
      (hqA_ct : q_A + ctW lam msg.length ≤ W_adv lam)
      (hrem : msg.length ≤ remLen)
      (μ : PMF (QuantumState (wObf lam)))
      (ρ_A : QuantumState q_A)
      (cont : ℕ → WordOracleComp DeviceOp β),
      let q_in := tot * wObf lam
      let M := W_sim lam q_in
      let μZ : PMF (QuantumState (wObf lam)) :=
        (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).map
          (QuantumState.cast (by rw [size_zeroCircuit (hs_pos lam)]))
      let used' := used + msg.count true
      let remLen' := remLen - msg.count true
      ((PMF.iid μ remLen).bind fun g =>
        (ProbOracleComp.runWith (qHandler M)
          (do let u ← encMsgProg lam q_in q_A used msg; cont u)
          ((((padSupply used g).cast (by rw [htot])).tensor ρ_A).toDevice
            (by dsimp only [M, W_sim]; omega))).map Prod.fst) =
      ((sampleBitList μ μZ msg).map fun os =>
        if hlen : os.length ≤ ctN lam msg.length then
          (packSlots (hwObf_le_slotW lam (ctN lam msg.length) (by dsimp only [ctN]; omega))
            os).embedPrefix (Nat.mul_le_mul_right _ hlen)
        else QuantumState.zero _).bind fun ct =>
        (PMF.iid μ remLen').bind fun g' =>
          (ProbOracleComp.runWith (qHandler M) (cont used')
            ((((padSupply used' g').cast (show (used' + remLen') * wObf lam = q_in by
                have hc : msg.count true ≤ msg.length := List.count_le_length
                dsimp only [q_in, used', remLen']; congr 1; omega)).tensor
              (ρ_A.tensor ct)).toDevice
              (by dsimp only [M, W_sim, ctW] at hqA_ct ⊢; omega))).map Prod.fst := by
    intro β lam tot used remLen q_A htot msg hmsg hqA_ct hrem μ ρ_A cont
    set q_in := tot * wObf lam
    set M := W_sim lam q_in
    set slotWN := slotW (ctN lam msg.length)
    set μZ : PMF (QuantumState (wObf lam)) :=
      (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).map
        (QuantumState.cast (by rw [size_zeroCircuit (hs_pos lam)]))
    have hw_slot : wObf lam ≤ slotWN :=
      hwObf_le_slotW lam (ctN lam msg.length) (by dsimp only [ctN]; omega)
    let packFixed (k : ℕ) (os : List (QuantumState (wObf lam))) : QuantumState (k * slotWN) :=
      if h : os.length = k then (packSlots hw_slot os).cast (by rw [h])
      else QuantumState.zero (k * slotWN)
    have hpf_cons : ∀ {k : ℕ} (σ : QuantumState (wObf lam))
        (os : List (QuantumState (wObf lam))), os.length = k →
        packFixed (k + 1) (σ :: os) =
          ((σ.embedPrefix hw_slot).tensor (packFixed k os)).cast
            (by rw [Nat.succ_mul, Nat.add_comm]) := by
      intro k σ os hos_len
      dsimp only [packFixed]
      rw [dite_eq_left (by simp [hos_len]), dite_eq_left hos_len, packSlots_cons,
        quantumState_cast_cast]
      have hcast_t : ∀ {a b c : ℕ} (h : a = b) (h1 : slotWN + b = c) (h2 : slotWN + a = c)
          (x : QuantumState slotWN) (y : QuantumState a),
          (x.tensor (y.cast h)).cast h1 = (x.tensor y).cast h2 := by
        intro a b c h h1 h2 x y; subst h; subst h2; rfl
      exact (hcast_t (by rw [hos_len]) _ _ (σ.embedPrefix hw_slot) (packSlots hw_slot os)).symm
    have hfront : ∀ k idx u r (hur : u + r = tot) (hk : idx + k ≤ msg.length) (hr : k ≤ r)
        (ρ_acc : QuantumState (q_A + idx * slotWN))
        (kcont : ℕ → WordOracleComp DeviceOp β),
        let seg := (msg.drop idx).take k
        ((PMF.iid μ r).bind fun g =>
          (ProbOracleComp.runWith (qHandler M)
            (do
              let st ← OracleComp.iterate k (encBitStep lam q_in q_A slotWN msg) (idx, u)
              kcont st.2)
            ((((padSupply u g).cast (by rw [hur])).tensor ρ_acc).toDevice
              (by
                have h1 : idx * slotWN ≤ ctW lam msg.length :=
                  Nat.mul_le_mul_right _ (by dsimp only [ctN]; omega)
                dsimp only [M, W_sim]; omega))).map Prod.fst) =
        (sampleBitList μ μZ seg).bind fun os =>
          (PMF.iid μ (r - seg.count true)).bind fun g' =>
            (ProbOracleComp.runWith (qHandler M) (kcont (u + seg.count true))
              ((((padSupply (u + seg.count true) g').cast
                  (show (u + seg.count true + (r - seg.count true)) * wObf lam = q_in by
                    have hc : seg.count true ≤ seg.length := List.count_le_length
                    have hsl : seg.length ≤ k := List.length_take_le _ _
                    dsimp only [q_in]; congr 1; omega)).tensor
                (ρ_acc.tensor (packFixed k os))).toDevice
                (by
                  have h1 : (idx + k) * slotWN ≤ ctW lam msg.length :=
                    Nat.mul_le_mul_right _ (by dsimp only [ctN]; omega)
                  have h2 : idx * slotWN + k * slotWN = (idx + k) * slotWN :=
                    (Nat.add_mul idx k slotWN).symm
                  dsimp only [M, W_sim]; omega))).map Prod.fst := by
      intro k
      induction k with
      | zero =>
        intro idx u r hur hk hr ρ_acc kcont
        simp only [OracleComp.iterate_zero, pure_bind, List.take_zero, sampleBitList_nil,
          PMF.pure_bind, List.count_nil, Nat.sub_zero, Nat.add_zero]
        congr 1; funext g
        congr 1; congr 1
        have hpf : packFixed 0 [] = (QuantumState.zero 0).cast (by simp) := by
          simp only [packFixed, List.length_nil, ↓reduceDIte, packSlots_nil, quantumState_cast_cast]
        rw [hpf, ← toDevice_tensor_assoc, toDevice_tensor_cast (by simp),
          toDevice_tensor_zero_right]
        have h1 : idx * slotWN ≤ ctW lam msg.length :=
          Nat.mul_le_mul_right _ (by dsimp only [ctN]; omega)
        dsimp only [M, W_sim]; omega
      | succ k ih =>
        intro idx u r hur hk hr ρ_acc kcont
        dsimp only
        have hdrop_take : (msg.drop idx).take (k + 1) =
            msg.getD idx false :: (msg.drop (idx + 1)).take k := by
          have hlt : idx < msg.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simp only [Option.getD_some]
          rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
        have hidx_slot : q_A + idx * slotWN + slotWN ≤ W_adv lam := by
          have h1 : (idx + 1) * slotWN ≤ ctW lam msg.length :=
            Nat.mul_le_mul_right _ (by dsimp only [ctN]; omega)
          have h2 : idx * slotWN + slotWN = (idx + 1) * slotWN := by ring
          omega
        by_cases hb : msg.getD idx false = true
        · have hcnt : ((msg.drop idx).take (k + 1)).count true =
              1 + ((msg.drop (idx + 1)).take k).count true := by
            rw [hdrop_take, List.count_cons, hb]; simp [Nat.add_comm]
          have hr_eq : r = (r - 1) + 1 := by omega
          rw [pmf_iid_congr_eq μ hr_eq, pmf_iid_succ_eq μ (r - 1), PMF.map_bind, PMF.bind_bind]
          have hsamp : sampleBitList μ μZ ((msg.drop idx).take (k + 1)) =
              μ.bind fun hd =>
                (sampleBitList μ μZ ((msg.drop (idx + 1)).take k)).map (hd :: ·) := by
            rw [hdrop_take, sampleBitList_cons, ite_eq_left hb]
          rw [hsamp, PMF.bind_bind]
          congr 1; funext hd
          rw [PMF.map_comp, PMF.bind_map]
          have hstep_t (tl : Fin (r - 1) → QuantumState (wObf lam)) :
              (ProbOracleComp.runWith (qHandler M)
                (do
                  let st ← OracleComp.iterate (k + 1) (encBitStep lam q_in q_A slotWN msg) (idx, u)
                  kcont st.2)
                ((((padSupply u ((Fin.cons hd tl) ∘ Fin.cast hr_eq)).cast (by rw [hur])).tensor
                  ρ_acc).toDevice (by dsimp only [M, W_sim]; omega))).map Prod.fst =
              (ProbOracleComp.runWith (qHandler M)
                (do
                  let st ← OracleComp.iterate k (encBitStep lam q_in q_A slotWN msg)
                    (idx + 1, u + 1)
                  kcont st.2)
                ((((padSupply (u + 1) tl).cast (show (u + 1 + (r - 1)) * wObf lam = q_in by
                    dsimp only [q_in]; congr 1; omega)).tensor
                  ((ρ_acc.tensor (hd.embedPrefix hw_slot)).cast
                    (show q_A + idx * slotWN + slotWN = q_A + (idx + 1) * slotWN by
                      ring))).toDevice
                  (by rw [Nat.add_mul, Nat.one_mul]; dsimp only [M, W_sim]; omega))).map
                Prod.fst := by
            rw [iterate_succ_front]
            have hstep_def : encBitStep lam q_in q_A slotWN msg (idx, u) = (do
                swapBlock (u * wObf lam) (q_in + q_A + idx * slotWN) (wObf lam)
                pure (idx + 1, u + 1)) := by
              dsimp only [encBitStep]; rw [ite_eq_left hb]
            rw [hstep_def]
            simp only [bind_assoc, pure_bind]
            have hsw_ha : u * wObf lam + wObf lam ≤ M := by
              have : (u + 1) * wObf lam ≤ tot * wObf lam := Nat.mul_le_mul_right _ (by omega)
              dsimp only [q_in, M, W_sim] at *; nlinarith
            have hsw_hb : q_in + q_A + idx * slotWN + wObf lam ≤ M := by
              dsimp only [M, W_sim]; omega
            have hsw_hd : u * wObf lam + wObf lam ≤ q_in + q_A + idx * slotWN ∨
                q_in + q_A + idx * slotWN + wObf lam ≤ u * wObf lam := Or.inl (by
              have : (u + 1) * wObf lam ≤ tot * wObf lam := Nat.mul_le_mul_right _ (by omega)
              dsimp only [q_in]; nlinarith)
            rw [ProbOracleComp.runWith_bind,
              runWith_swapBlock (m := M) (u * wObf lam) (q_in + q_A + idx * slotWN) (wObf lam)
                hsw_ha hsw_hb hsw_hd, PMF.pure_bind]
            congr 1; congr 1
            have htot_eq : (u + ((r - 1) + 1)) * wObf lam = q_in := by
              dsimp only [q_in]; congr 1; omega
            rw [padSupply_congr rfl hr_eq, quantumState_cast_cast, toDevice_cast_tensor htot_eq]
            have hsw := permDevice_swapBlock_supply_to_adv
              (w := wObf lam) (used := u) (remLen := r - 1) (pos := q_A + idx * slotWN) (M := M)
              (by dsimp only [M, W_sim]; rw [htot_eq]; omega) hd tl ρ_acc
            have hpos_eq : (u + ((r - 1) + 1)) * wObf lam + (q_A + idx * slotWN) =
                q_in + q_A + idx * slotWN := by rw [htot_eq]; omega
            have hsw' : permDevice (blockSwapEquiv (u * wObf lam) (q_in + q_A + idx * slotWN)
                (wObf lam) hsw_ha hsw_hb hsw_hd)
                (((padSupply u (Fin.cons hd tl)).tensor ρ_acc).toDevice
                  (by dsimp only [M, W_sim]; rw [htot_eq]; omega)) =
                (((padSupply (u + 1) tl).cast (show (u + 1 + (r - 1)) * wObf lam =
                    (u + ((r - 1) + 1)) * wObf lam by ring)).tensor (ρ_acc.tensor hd)).toDevice
                  (by dsimp only [M, W_sim]; rw [htot_eq]; omega) := by
              convert hsw using 2; simp [hpos_eq]
            rw [hsw', ← toDevice_tensor_assoc (by dsimp only [M, W_sim]; rw [htot_eq]; omega),
              ← toDevice_tensor_embedPrefix hw_slot,
              toDevice_tensor_assoc (by dsimp only [M, W_sim]; rw [htot_eq]; omega),
              ← toDevice_tensor_cast (show q_A + idx * slotWN + slotWN =
                q_A + (idx + 1) * slotWN by ring),
              toDevice_cast_tensor, toDevice_cast_tensor]
            · rw [Nat.add_mul idx 1 slotWN, Nat.one_mul]; dsimp only [M, W_sim]; rw [htot_eq]; omega
            · dsimp only [M, W_sim]; rw [htot_eq]; omega
          refine Eq.trans (congrArg (PMF.bind (PMF.iid μ (r - 1))) (funext hstep_t)) ?_
          rw [ih (idx + 1) (u + 1) (r - 1) (by omega) (by omega) (by omega)
            ((ρ_acc.tensor (hd.embedPrefix hw_slot)).cast (by ring)) kcont, PMF.bind_map]
          refine pmf_bind_congr_support _ _ _ fun os hos => ?_
          have hos_len : os.length = k := by
            have := length_of_mem_support_sampleBitList hos
            rw [List.length_take, List.length_drop] at this; omega
          have hsub_eq : r - 1 - ((msg.drop (idx + 1)).take k).count true =
              r - ((msg.drop idx).take (k + 1)).count true := by omega
          have hadd_eq : u + 1 + ((msg.drop (idx + 1)).take k).count true =
              u + ((msg.drop idx).take (k + 1)).count true := by omega
          rw [pmf_iid_congr_eq μ hsub_eq, PMF.bind_map]
          congr 1; funext g'
          dsimp only [Function.comp_apply]
          rw [congrArg kcont hadd_eq]
          congr 1; congr 1
          rw [padSupply_congr hadd_eq hsub_eq, quantumState_cast_cast, hpf_cons hd os hos_len]
          exact toDevice_four_cast _ _ _ _ _ _ _ _
        · have hb' : msg.getD idx false = false := Bool.eq_false_iff.mpr hb
          have hcnt : ((msg.drop idx).take (k + 1)).count true =
              ((msg.drop (idx + 1)).take k).count true := by
            rw [hdrop_take, List.count_cons, hb']; simp
          have hsamp : sampleBitList μ μZ ((msg.drop idx).take (k + 1)) =
              μZ.bind fun σ =>
                (sampleBitList μ μZ ((msg.drop (idx + 1)).take k)).map (σ :: ·) := by
            rw [hdrop_take, sampleBitList_cons, ite_eq_right hb]
          rw [hsamp, PMF.bind_bind]
          have hstep_f (g : Fin r → QuantumState (wObf lam)) :
              (ProbOracleComp.runWith (qHandler M)
                (do
                  let st ← OracleComp.iterate (k + 1) (encBitStep lam q_in q_A slotWN msg) (idx, u)
                  kcont st.2)
                ((((padSupply u g).cast (by rw [hur])).tensor ρ_acc).toDevice
                  (by dsimp only [M, W_sim]; omega))).map Prod.fst =
              μZ.bind fun σ =>
                (ProbOracleComp.runWith (qHandler M)
                  (do
                    let st ← OracleComp.iterate k (encBitStep lam q_in q_A slotWN msg) (idx + 1, u)
                    kcont st.2)
                  ((((padSupply u g).cast (by rw [hur])).tensor
                    ((ρ_acc.tensor (σ.embedPrefix hw_slot)).cast
                      (show q_A + idx * slotWN + slotWN = q_A + (idx + 1) * slotWN by
                        ring))).toDevice
                    (by rw [Nat.add_mul, Nat.one_mul]; dsimp only [M, W_sim]; omega))).map
                  Prod.fst := by
            rw [iterate_succ_front]
            have hstep_def : encBitStep lam q_in q_A slotWN msg (idx, u) = (do
                shiftProgram (q_in + W_adv lam)
                  (O.width lam (m lam) (zeroCircuit (m lam) (s lam)).size)
                  (O.program (lam, ⟨m lam, zeroCircuit (m lam) (s lam)⟩))
                swapBlock (q_in + q_A + idx * slotWN) (q_in + W_adv lam) (wObf lam)
                resetRange (q_in + W_adv lam) (W_obf lam)
                pure (idx + 1, u)) := by
              dsimp only [encBitStep]; rw [ite_eq_right hb]
            rw [hstep_def]
            simp only [bind_assoc, pure_bind]
            have hsz_z : (zeroCircuit (m lam) (s lam)).size = s lam :=
              size_zeroCircuit (hs_pos lam)
            have hM_sub : M - (q_in + W_adv lam) = W_obf lam := by dsimp only [M, W_sim]; omega
            have hrun := runWith_shiftProgram_swap_reset_bind
              (q := q_in + (q_A + idx * slotWN))
              (w := wObf lam)
              (wS := O.width lam (m lam) (zeroCircuit (m lam) (s lam)).size)
              (off := q_in + W_adv lam) (M := M)
              (by omega)
              (by dsimp only [wObf]; rw [hsz_z]; exact O.outWidth_le lam (m lam) _)
              (by have := hw_obf_le lam; dsimp only [M, W_sim]; omega)
              (O.program (lam, ⟨m lam, zeroCircuit (m lam) (s lam)⟩))
              (do
                let st ← OracleComp.iterate k (encBitStep lam q_in q_A slotWN msg) (idx + 1, u)
                kcont st.2)
              (((padSupply u g).cast (by rw [hur])).tensor ρ_acc)
            have hpos_eq : q_in + q_A + idx * slotWN = q_in + (q_A + idx * slotWN) := by omega
            rw [hM_sub] at hrun
            rw [hpos_eq, hrun]
            have hμZ_eq :
                ((ProbOracleComp.runWith (qHandler (O.width lam (m lam)
                  (zeroCircuit (m lam) (s lam)).size))
                  (O.program (lam, ⟨m lam, zeroCircuit (m lam) (s lam)⟩))
                  (zeroDevice _)).map
                  fun p => (deviceToQuantumState p.2).traceSuffix
                    (by dsimp only [wObf]; rw [hsz_z]; exact O.outWidth_le lam (m lam) _)) =
                μZ := by
              dsimp only [μZ]
              rw [QuantumEncObf.obfEval_eq, PMF.map_comp]
              congr 1; funext p
              exact (traceSuffix_cast_eq (by rw [hsz_z]) _ _ _).symm
            rw [hμZ_eq]
            congr 1; funext σ
            congr 1; congr 1
            rw [← toDevice_tensor_embedPrefix hw_slot,
              toDevice_tensor_assoc (by dsimp only [M, W_sim]; omega),
              ← toDevice_tensor_cast (show q_A + idx * slotWN + slotWN =
                q_A + (idx + 1) * slotWN by ring)]
            dsimp only [M, W_sim]; omega
          simp_rw [hstep_f]
          rw [PMF.bind_comm]
          refine pmf_bind_congr_support _ _ _ fun σ _ => ?_
          rw [ih (idx + 1) u r hur (by omega) (by omega)
            ((ρ_acc.tensor (σ.embedPrefix hw_slot)).cast (by ring)) kcont, PMF.bind_map]
          refine pmf_bind_congr_support _ _ _ fun os hos => ?_
          have hos_len : os.length = k := by
            have := length_of_mem_support_sampleBitList hos
            rw [List.length_take, List.length_drop] at this; omega
          have hsub_eq : r - ((msg.drop (idx + 1)).take k).count true =
              r - ((msg.drop idx).take (k + 1)).count true := by omega
          have hadd_eq : u + ((msg.drop (idx + 1)).take k).count true =
              u + ((msg.drop idx).take (k + 1)).count true := by omega
          rw [pmf_iid_congr_eq μ hsub_eq, PMF.bind_map]
          congr 1; funext g'; dsimp only [Function.comp_apply]
          rw [congrArg kcont hadd_eq]; congr 1; congr 1
          rw [padSupply_congr hadd_eq hsub_eq, quantumState_cast_cast, hpf_cons σ os hos_len]
          exact toDevice_four_cast _ _ _ _ _ _ _ _
    dsimp only [encMsgProg]; rw [Nat.min_eq_left hmsg]
    have h1 := hfront msg.length 0 used remLen htot (by omega) hrem (ρ_A.cast (by simp)) cont
    simp only [List.drop_zero, List.take_length] at h1
    have hmap_bind (g : Fin remLen → QuantumState (wObf lam)) :
        (ProbOracleComp.runWith (qHandler M)
          (do let u ← Prod.snd <$> OracleComp.iterate msg.length
                (encBitStep lam q_in q_A slotWN msg) (0, used); cont u)
          ((((padSupply used g).cast (by rw [htot])).tensor ρ_A).toDevice
            (by dsimp only [M, W_sim]; omega))).map Prod.fst =
        (ProbOracleComp.runWith (qHandler M)
          (do let st ← OracleComp.iterate msg.length
                (encBitStep lam q_in q_A slotWN msg) (0, used); cont st.2)
          ((((padSupply used g).cast (by rw [htot])).tensor
            (ρ_A.cast (show q_A = q_A + 0 * slotWN by simp))).toDevice
            (by dsimp only [M, W_sim]; omega))).map Prod.fst := by
      rw [map_eq_pure_bind, bind_assoc]; simp only [pure_bind]; rw [toDevice_tensor_cast (by simp)]
    refine Eq.trans (congrArg (PMF.bind (PMF.iid μ remLen)) (funext hmap_bind)) ?_
    rw [h1, PMF.bind_map]
    refine pmf_bind_congr_support _ _ _ fun os hos => ?_
    have hos_len : os.length = msg.length := length_of_mem_support_sampleBitList hos
    have hos_le : os.length ≤ ctN lam msg.length := by dsimp only [ctN]; omega
    have hseg : (msg.drop 0).take msg.length = msg := by simp
    dsimp only [Function.comp_apply]; rw [dite_eq_left hos_le, pmf_iid_congr_eq μ (show remLen -
      ((msg.drop 0).take msg.length).count true = remLen - msg.count true by rw [hseg]),
      PMF.bind_map]; congr 1; funext g'; dsimp only [Function.comp_apply]; congr 1; congr 1
    have hpf_eq : packFixed msg.length os = (packSlots hw_slot os).cast (by rw [hos_len]) := by
      dsimp only [packFixed]; rw [dite_eq_left hos_len]
    have hct : ∀ {a b c d : ℕ} (ha : a = b) (hc : c = d) (x : QuantumState a) (y : QuantumState c),
        (x.cast ha).tensor (y.cast hc) = (x.tensor y).cast (by rw [ha, hc]) := by
      rintro _ _ _ _ rfl rfl _ _; rfl
    have hml : msg.length * slotWN ≤ ctW lam msg.length :=
      Nat.mul_le_mul_right _ (by dsimp only [ctN]; omega)
    rw [padSupply_congr (by rw [hseg]) (by rw [hseg]), quantumState_cast_cast, hpf_eq,
      hct _ _ ρ_A (packSlots hw_slot os), toDevice_tensor_cast,
      ← toDevice_tensor_assoc (by rw [hos_len]; dsimp only [M, W_sim] at hqA_ct ⊢; omega),
      ← toDevice_tensor_embedPrefix (Nat.mul_le_mul_right _ hos_le),
      toDevice_tensor_assoc (by dsimp only [M, W_sim, ctW, slotWN] at hqA_ct ⊢; omega)]
    dsimp only [M, W_sim, ctW, slotWN] at hqA_ct ⊢; omega
  -- Core adaptive simulator program on `(x, q_in)` with `lam = x.length`.
  let eLoopSt := encPair encBits (encPair encUnary encUnary)
  let simOracleStep (lam q_in : ℕ) (st : List Bool × (ℕ × ℕ)) :
      WordOracleComp DeviceOp (List Bool × (ℕ × ℕ)) :=
    if st.1.length ≤ clsB lam ∧ st.2.1 ≤ qB lam then do
      let out ← shiftProgram q_in (A.queryStep.width st.1.length st.2.1)
        (A.queryStep.program (st.1, st.2.1))
      let q' := A.queryStep.outWidth st.1.length st.2.1
      resetRange (q_in + q') (W_adv lam + W_obf lam - q')
      let msg := unframe out
      let used' ← encMsgProg lam q_in q' st.2.2 msg
      pure (dropFrame out, (q' + ctW lam (min msg.length (pMsg.eval lam)), used'))
    else
      pure st
  let simProg (p : List Bool × ℕ) : WordOracleComp DeviceOp (List Bool) :=
    let lam := p.1.length
    let q_in := p.2
    do
      let st1 ← OracleComp.iterate (A.q₁ lam) (simOracleStep lam q_in) (encUnary lam, (0, 0))
      if st1.1.length ≤ clsB lam ∧ st1.2.1 ≤ qB lam then do
        let chOut ← shiftProgram q_in (A.chooseChallenge.width st1.1.length st1.2.1)
          (A.chooseChallenge.program (st1.1, st1.2.1))
        let qc := A.chooseChallenge.outWidth st1.1.length st1.2.1
        resetRange (q_in + qc) (W_adv lam + W_obf lam - qc)
        let m₀ := unframe chOut
        let rest := dropFrame chOut
        let m₁ := unframe rest
        let cls' := dropFrame rest
        if m₀.length = m₁.length then do
          let msg := if b then m₁ else m₀
          let used1 ← encMsgProg lam q_in qc st1.2.2 msg
          let st2 ← OracleComp.iterate (A.q₂ lam) (simOracleStep lam q_in)
            (cls', (qc + ctW lam (min msg.length (pMsg.eval lam)), used1))
          if st2.1.length ≤ clsB lam ∧ st2.2.1 ≤ qB lam then
            shiftProgram q_in (A.finish.width st2.1.length st2.2.1)
              (A.finish.program (st2.1, st2.2.1))
          else pure [false]
        else pure [false]
      else pure [false]
  -- Strict oracle-PPT proof for `simOracleStep`, `iterate`, and `simProg`.
  have hshiftQs_pt : IsOraclePPTOn (Operation := DeviceOp)
      (encPair encUnary (encPair encBits encUnary)) encBits
      (fun p : ℕ × (List Bool × ℕ) =>
        shiftProgram p.1 (A.queryStep.width p.2.1.length p.2.2) (A.queryStep.program p.2)) :=
    isOraclePPTOn_shiftProgram A.queryStep.oraclePPT
      (ComputableInPolyTime.snd encUnary (encPair encBits encUnary))
      (ComputableInPolyTime.fst encUnary (encPair encBits encUnary))
      (A.queryStep.polyTime_width.comp
        ((ComputableInPolyTime.length_bits.comp
            ((ComputableInPolyTime.fst encBits encUnary).comp
              (ComputableInPolyTime.snd encUnary (encPair encBits encUnary)))).prod
          ((ComputableInPolyTime.snd encBits encUnary).comp
            (ComputableInPolyTime.snd encUnary (encPair encBits encUnary)))))
  obtain ⟨cqs, dqs, hlenQs⟩ := hshiftQs_pt.length_le
  obtain ⟨cqw, dqw, hpbQw⟩ := exists_poly_bound A.queryStep.polyTime_outWidth
  have hsimOracleStep_pt : IsOraclePPTOn (Operation := DeviceOp)
      (encPair (encPair encUnary encUnary) eLoopSt) eLoopSt
      (fun p => simOracleStep p.1.1 p.1.2 p.2) := by
    let eLQ := encPair encUnary encUnary
    have hlq := ComputableInPolyTime.fst eLQ eLoopSt
    have hlam := (ComputableInPolyTime.fst encUnary encUnary).comp hlq
    have hqin := (ComputableInPolyTime.snd encUnary encUnary).comp hlq
    have hst := ComputableInPolyTime.snd eLQ eLoopSt
    have hcls := (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp hst
    have hst2 := (ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hst
    have hq := (ComputableInPolyTime.fst encUnary encUnary).comp hst2
    have hused := (ComputableInPolyTime.snd encUnary encUnary).comp hst2
    have hcond : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (List Bool × (ℕ × ℕ)) =>
          decide (p.2.1.length ≤ clsB p.1.1 ∧ p.2.2.1 ≤ qB p.1.1))
        (encPair eLQ eLoopSt) encBool :=
      ((ComputableInPolyTime.length_bits.comp hcls).unary_le' (hclsB_pt.comp hlam)).bool_and'
        (hq.unary_le' (hqB_pt.comp hlam))
    have hthen : IsOraclePPTOn (Operation := DeviceOp) (encPair eLQ eLoopSt) eLoopSt
        (fun p => do
          let out ← shiftProgram p.1.2 (A.queryStep.width p.2.1.length p.2.2.1)
            (A.queryStep.program (p.2.1, p.2.2.1))
          let q' := A.queryStep.outWidth p.2.1.length p.2.2.1
          resetRange (p.1.2 + q') (W_adv p.1.1 + W_obf p.1.1 - q')
          let msg := unframe out
          let used' ← encMsgProg p.1.1 p.1.2 q' p.2.2.2 msg
          pure (dropFrame out, (q' + ctW p.1.1 (min msg.length (pMsg.eval p.1.1)), used'))) := by
      have h1 := isOraclePPTOn_shiftProgram A.queryStep.oraclePPT (hcls.prod hq) hqin
        (A.queryStep.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hcls).prod hq))
      let e1 := encPair (encPair eLQ eLoopSt) encBits
      have h1p := ComputableInPolyTime.fst (encPair eLQ eLoopSt) encBits
      have hq'1 : ComputableInPolyTime
          (fun r : ((ℕ × ℕ) × (List Bool × (ℕ × ℕ))) × List Bool =>
            A.queryStep.outWidth r.1.2.1.length r.1.2.2.1) e1 encUnary :=
        A.queryStep.polyTime_outWidth.comp
          ((ComputableInPolyTime.length_bits.comp (hcls.comp h1p)).prod (hq.comp h1p))
      have h2 : IsOraclePPTOn (Operation := DeviceOp) e1 encUnit
          (fun r => resetRange (r.1.1.2 + A.queryStep.outWidth r.1.2.1.length r.1.2.2.1)
            (W_adv r.1.1.1 + W_obf r.1.1.1 - A.queryStep.outWidth r.1.2.1.length r.1.2.2.1)) :=
        isOraclePPTOn_resetRange ((hqin.comp h1p).unary_add' hq'1)
          (((hWadv_pt.comp (hlam.comp h1p)).unary_add' (hWobf_pt.comp (hlam.comp h1p))).unary_sub'
            hq'1)
      let e2 := encPair e1 encUnit
      have h2p := ComputableInPolyTime.fst e1 encUnit
      have hout2 := (ComputableInPolyTime.snd (encPair eLQ eLoopSt) encBits).comp h2p
      have h3 : IsOraclePPTOn (Operation := DeviceOp) e2 encUnary
          (fun r => encMsgProg r.1.1.1.1 r.1.1.1.2
            (A.queryStep.outWidth r.1.1.2.1.length r.1.1.2.2.1) r.1.1.2.2.2 (unframe r.1.2)) :=
        hencMsg_pt.preprocess
          (((hlam.comp (h1p.comp h2p)).prod (hqin.comp (h1p.comp h2p))).prod
            (((hq'1.comp h2p).prod (hused.comp (h1p.comp h2p))).prod
              (ComputableInPolyTime.unframe.comp hout2)))
      have h4 : ComputableInPolyTime
          (fun r : ((((ℕ × ℕ) × (List Bool × (ℕ × ℕ))) × List Bool) × Unit) × ℕ =>
            (dropFrame r.1.1.2,
              (A.queryStep.outWidth r.1.1.1.2.1.length r.1.1.1.2.2.1 +
                ctW r.1.1.1.1.1 (min (unframe r.1.1.2).length (pMsg.eval r.1.1.1.1.1)), r.2)))
          (encPair e2 encUnary) eLoopSt := by
        have hr1 := ComputableInPolyTime.fst e2 encUnary
        have hused' := ComputableInPolyTime.snd e2 encUnary
        have hlam4 := hlam.comp (h1p.comp (h2p.comp hr1))
        have hout4 := hout2.comp hr1
        have hml4 := ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.unframe.comp hout4)
        have hpmsg4 := (computableInPolyTime_poly_eval pMsg).comp hlam4
        have hmin4 : ComputableInPolyTime
            (fun r : ((((ℕ × ℕ) × (List Bool × (ℕ × ℕ))) × List Bool) × Unit) × ℕ =>
              min (unframe r.1.1.2).length (pMsg.eval r.1.1.1.1.1))
            (encPair e2 encUnary) encUnary :=
          poly_congr (ComputableInPolyTime.ite' (hml4.unary_le' hpmsg4) hml4 hpmsg4) fun r => by
            by_cases h : (unframe r.1.1.2).length ≤ pMsg.eval r.1.1.1.1.1
            · simp [h]
            · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]
        exact (ComputableInPolyTime.dropFrame.comp hout4).prod
          (((hq'1.comp (h2p.comp hr1)).unary_add' (hctW_pt.comp (hlam4.prod hmin4))).prod hused')
      exact h1.bind_with (h2.bind_with (h3.bind_with h4.isOraclePPTOn))
    exact (IsOraclePPTOn.cond hcond hthen hst.isOraclePPTOn).congr fun a => by
      dsimp only [simOracleStep]; simp
  have hiter_sim_pt : ∀ {α : Type} {encA : α ↪ List Bool}
      (lamOf : α → ℕ) (hlamOf : ComputableInPolyTime lamOf encA encUnary)
      (qinOf : α → ℕ) (hqinOf : ComputableInPolyTime qinOf encA encUnary)
      (cnt : α → ℕ) (hcnt : ComputableInPolyTime cnt encA encUnary)
      (initS : α → List Bool × (ℕ × ℕ))
      (hinitS : ComputableInPolyTime initS encA eLoopSt),
      IsOraclePPTOn (Operation := DeviceOp) encA eLoopSt
        (fun a => OracleComp.iterate (cnt a) (simOracleStep (lamOf a) (qinOf a)) (initS a)) := by
    intro α encA lamOf hlamOf qinOf hqinOf cnt hcnt initS hinitS
    let outB (lam q_in : ℕ) : ℕ := cqs * (2 * q_in + 1 + (2 * clsB lam + 1 + qB lam) + 1) ^ dqs
    let qNextB (lam : ℕ) : ℕ := cqw * (2 * clsB lam + 1 + qB lam + 1) ^ dqw + Wq lam
    let clsStepB (a : α) : ℕ := max (initS a).1.length (outB (lamOf a) (qinOf a))
    let qStepB (a : α) : ℕ := max (initS a).2.1 (qNextB (lamOf a))
    let invL (a : α) (i : ℕ) (st : List Bool × (ℕ × ℕ)) : Prop :=
      st.1.length ≤ clsStepB a ∧ st.2.1 ≤ qStepB a ∧
        st.2.2 ≤ (initS a).2.2 + i * pMsg.eval (lamOf a)
    have hinvL_step : ∀ a i st, i < cnt a → invL a i st →
        ∀ next ∈ OracleComp.support (simOracleStep (lamOf a) (qinOf a) st),
          invL a (i + 1) next := by
      intro a i st _ ⟨h1, h2, h3⟩ next hnext
      dsimp only [simOracleStep] at hnext
      by_cases hcond : st.1.length ≤ clsB (lamOf a) ∧ st.2.1 ≤ qB (lamOf a)
      · rw [ite_eq_left hcond] at hnext
        obtain ⟨out, hout, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨used', hused', hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        have heq := OracleComp.eq_of_mem_supportWith_pure hnext; subst heq
        have hout_len : out.length ≤ outB (lamOf a) (qinOf a) := by
          obtain ⟨State, oracle, s0, s1, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hout
          rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
          have hlo := hlenQs (qinOf a, (st.1, st.2.1)) State oracle s0 s1 out hrun
          simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate] at hlo
          exact hlo.trans (Nat.mul_le_mul_left cqs (Nat.pow_le_pow_left (by omega) dqs))
        have hq'_le : A.queryStep.outWidth st.1.length st.2.1 +
            ctW (lamOf a) (min (unframe out).length (pMsg.eval (lamOf a))) ≤ qNextB (lamOf a) := by
          have hp := hpbQw (st.1.length, st.2.1)
          simp only [length_encPair, encUnary_apply, List.length_replicate] at hp
          have hq1 := hp.trans (Nat.mul_le_mul_left cqw (Nat.pow_le_pow_left
            (show 2 * st.1.length + 1 + st.2.1 + 1 ≤
              2 * clsB (lamOf a) + 1 + qB (lamOf a) + 1 by omega) dqw))
          have hct1 := hctW_le_Wq (lamOf a) (min (unframe out).length (pMsg.eval (lamOf a)))
            (Nat.min_le_right _ _)
          dsimp only [qNextB]; omega
        have hused'_le : used' ≤ st.2.2 + pMsg.eval (lamOf a) := by
          dsimp only [encMsgProg] at hused'
          obtain ⟨stE, hstE, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hused'
          have hli : ∀ k (stE' : ℕ × ℕ),
              stE' ∈ OracleComp.support (OracleComp.iterate k
                (encBitStep (lamOf a) (qinOf a) (A.queryStep.outWidth st.1.length st.2.1)
                  (slotW (ctN (lamOf a) (unframe out).length)) (unframe out)) (0, st.2.2)) →
              stE'.2 ≤ st.2.2 + k := fun k => by
            induction k with
            | zero =>
              intro stE' h0; rw [OracleComp.iterate_zero] at h0
              have := OracleComp.eq_of_mem_supportWith_pure h0; subst this; omega
            | succ k ih =>
              intro stE' hk
              obtain ⟨prev, hprev, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp
                (OracleComp.iterate_succ .. ▸ hk)
              have hp := ih prev hprev; dsimp only [encBitStep] at hst'
              split_ifs at hst'
              · obtain ⟨_, -, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst'
                have := OracleComp.eq_of_mem_supportWith_pure hst'; subst this; omega
              · obtain ⟨_, -, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst'
                obtain ⟨_, -, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst'
                obtain ⟨_, -, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst'
                have := OracleComp.eq_of_mem_supportWith_pure hst'; subst this; omega
          exact le_trans (hli _ stE hstE) (Nat.add_le_add_left (Nat.min_le_right _ _) _)
        refine ⟨le_trans (length_dropFrame_le out) (le_trans hout_len (le_max_right _ _)),
          le_trans hq'_le (le_max_right _ _), ?_⟩
        dsimp only; rw [Nat.succ_mul]; omega
      · rw [ite_eq_right hcond] at hnext
        have heq := OracleComp.eq_of_mem_supportWith_pure hnext; subst heq
        refine ⟨h1, h2, ?_⟩
        rw [Nat.succ_mul]; omega
    let szL (a : α) : ℕ :=
      2 * clsStepB a + 1 + (2 * qStepB a + 1 + ((initS a).2.2 + cnt a * pMsg.eval (lamOf a)))
    have hszL_pb : PolyBounded (fun a => (encA a).length) szL := by
      have hinit_cls := ComputableInPolyTime.length_bits.comp
        ((ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp hinitS)
      have hinit_q := (ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hinitS)
      have hinit_u := (ComputableInPolyTime.snd encUnary encUnary).comp
        ((ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hinitS)
      have hargL := (((((ComputableInPolyTime.const 2).unary_mul' hqinOf).unary_add'
          (.const 1)).unary_add'
        ((((ComputableInPolyTime.const 2).unary_mul' (hclsB_pt.comp hlamOf)).unary_add'
          (.const 1)).unary_add' (hqB_pt.comp hlamOf))).unary_add' (.const 1))
      have houtB_pt := (ComputableInPolyTime.const cqs).unary_mul'
        ((ComputableInPolyTime.unary_pow dqs).comp hargL)
      have hargQ := ((((ComputableInPolyTime.const 2).unary_mul'
          (hclsB_pt.comp hlamOf)).unary_add' (.const 1)).unary_add'
        (hqB_pt.comp hlamOf)).unary_add' (.const 1)
      have hqNB_pt := ((ComputableInPolyTime.const cqw).unary_mul'
        ((ComputableInPolyTime.unary_pow dqw).comp hargQ)).unary_add' (hWq_pt.comp hlamOf)
      have hclsSB_pt := ComputableInPolyTime.unary_max.comp (hinit_cls.prod houtB_pt)
      have hqSB_pt := ComputableInPolyTime.unary_max.comp (hinit_q.prod hqNB_pt)
      have huB_pt := hinit_u.unary_add' (hcnt.unary_mul'
        ((computableInPolyTime_poly_eval pMsg).comp hlamOf))
      have hsz_pt : ComputableInPolyTime szL encA encUnary :=
        (((ComputableInPolyTime.const 2).unary_mul' hclsSB_pt).unary_add' (.const 1)).unary_add'
          ((((ComputableInPolyTime.const 2).unary_mul' hqSB_pt).unary_add' (.const 1)).unary_add'
            huB_pt)
      exact hsz_pt.polyBounded
    have hstep_in : IsOraclePPTOn (Operation := DeviceOp) (encPair encA eLoopSt) eLoopSt
        (fun p => simOracleStep (lamOf p.1) (qinOf p.1) p.2) :=
      hsimOracleStep_pt.preprocess
        (((hlamOf.comp (ComputableInPolyTime.fst encA eLoopSt)).prod
          (hqinOf.comp (ComputableInPolyTime.fst encA eLoopSt))).prod
          (ComputableInPolyTime.snd encA eLoopSt))
    exact (IsOraclePPTOn.iterateWith_spec (Operation := DeviceOp)
      (input := encA) (stateEncoding := eLoopSt)
      (count := cnt) (initial := initS)
      (step := fun a st => simOracleStep (lamOf a) (qinOf a) st)
      hcnt hinitS hstep_in invL
      (fun _ => ⟨le_max_left _ _, le_max_left _ _, by simp⟩) hinvL_step hszL_pb
      (fun a i st hi ⟨h1, h2, h3⟩ => by
        simp only [eLoopSt, length_encPair, encBits_apply, encUnary_apply, List.length_replicate,
          szL]
        have hmul : i * pMsg.eval (lamOf a) ≤ cnt a * pMsg.eval (lamOf a) :=
          Nat.mul_le_mul_right _ hi
        omega)).1
  have hsimProg_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encBits
      simProg := by
    let e0 := encPair encBits encUnary
    have hx0 := ComputableInPolyTime.fst encBits encUnary
    have hlam0 := ComputableInPolyTime.length_bits.comp hx0
    have hqin0 := ComputableInPolyTime.snd encBits encUnary
    have h1 := hiter_sim_pt (encA := e0) (fun p => p.1.length) hlam0 (fun p => p.2) hqin0
      (fun p => A.q₁ p.1.length) (A.polyTime_q₁.comp hlam0)
      (fun p => (encUnary p.1.length, (0, 0)))
      ((ComputableInPolyTime.encoding_comp hlam0).prod (.const (0, 0)))
    let e1 := encPair e0 eLoopSt
    have hp1 := ComputableInPolyTime.fst e0 eLoopSt
    have hst1 := ComputableInPolyTime.snd e0 eLoopSt
    have hlam1 := hlam0.comp hp1
    have hqin1 := hqin0.comp hp1
    have hcls1 := (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp hst1
    have hst12 := (ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hst1
    have hq1 := (ComputableInPolyTime.fst encUnary encUnary).comp hst12
    have hused1 := (ComputableInPolyTime.snd encUnary encUnary).comp hst12
    have hcond1 : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × (List Bool × (ℕ × ℕ)) =>
          decide (p.2.1.length ≤ clsB p.1.1.length ∧ p.2.2.1 ≤ qB p.1.1.length)) e1 encBool :=
      ((ComputableInPolyTime.length_bits.comp hcls1).unary_le' (hclsB_pt.comp hlam1)).bool_and'
        (hq1.unary_le' (hqB_pt.comp hlam1))
    have hch_step : IsOraclePPTOn (Operation := DeviceOp) e1 encBits
        (fun p => shiftProgram p.1.2 (A.chooseChallenge.width p.2.1.length p.2.2.1)
          (A.chooseChallenge.program (p.2.1, p.2.2.1))) :=
      isOraclePPTOn_shiftProgram A.chooseChallenge.oraclePPT (hcls1.prod hq1) hqin1
        (A.chooseChallenge.polyTime_width.comp
          ((ComputableInPolyTime.length_bits.comp hcls1).prod hq1))
    let e2 := encPair e1 encBits
    have h21 := ComputableInPolyTime.fst e1 encBits
    have hchOut := ComputableInPolyTime.snd e1 encBits
    have hqc2 : ComputableInPolyTime
        (fun p : ((List Bool × ℕ) × (List Bool × (ℕ × ℕ))) × List Bool =>
          A.chooseChallenge.outWidth p.1.2.1.length p.1.2.2.1) e2 encUnary :=
      A.chooseChallenge.polyTime_outWidth.comp
        ((ComputableInPolyTime.length_bits.comp (hcls1.comp h21)).prod (hq1.comp h21))
    have hreset_ch : IsOraclePPTOn (Operation := DeviceOp) e2 encUnit
        (fun p => resetRange (p.1.1.2 + A.chooseChallenge.outWidth p.1.2.1.length p.1.2.2.1)
          (W_adv p.1.1.1.length + W_obf p.1.1.1.length -
            A.chooseChallenge.outWidth p.1.2.1.length p.1.2.2.1)) :=
      isOraclePPTOn_resetRange ((hqin1.comp h21).unary_add' hqc2)
        (((hWadv_pt.comp (hlam1.comp h21)).unary_add' (hWobf_pt.comp (hlam1.comp h21))).unary_sub'
          hqc2)
    let e3 := encPair e2 encUnit
    have h31 := ComputableInPolyTime.fst e2 encUnit
    have hch3 := hchOut.comp h31
    have hm0_3 := ComputableInPolyTime.unframe.comp hch3
    have hrest3 := ComputableInPolyTime.dropFrame.comp hch3
    have hm1_3 := ComputableInPolyTime.unframe.comp hrest3
    have hcls'3 := ComputableInPolyTime.dropFrame.comp hrest3
    have hcond_eq : ComputableInPolyTime
        (fun p : (((List Bool × ℕ) × (List Bool × (ℕ × ℕ))) × List Bool) × Unit =>
          decide ((unframe p.1.2).length = (unframe (dropFrame p.1.2)).length)) e3 encBool :=
      ComputableInPolyTime.beq
        (ComputableInPolyTime.length_bits.comp hm0_3)
        (ComputableInPolyTime.length_bits.comp hm1_3)
    have hmsg3 : ComputableInPolyTime
        (fun p : (((List Bool × ℕ) × (List Bool × (ℕ × ℕ))) × List Bool) × Unit =>
          if b then unframe (dropFrame p.1.2) else unframe p.1.2) e3 encBits := by
      cases b <;> [exact hm0_3; exact hm1_3]
    have henc_ch : IsOraclePPTOn (Operation := DeviceOp) e3 encUnary
        (fun p => encMsgProg p.1.1.1.1.length p.1.1.1.2
          (A.chooseChallenge.outWidth p.1.1.2.1.length p.1.1.2.2.1) p.1.1.2.2.2
          (if b then unframe (dropFrame p.1.2) else unframe p.1.2)) :=
      hencMsg_pt.preprocess
        (((hlam1.comp (h21.comp h31)).prod (hqin1.comp (h21.comp h31))).prod
          (((hqc2.comp h31).prod (hused1.comp (h21.comp h31))).prod hmsg3))
    let e4 := encPair e3 encUnary
    have h41 := ComputableInPolyTime.fst e3 encUnary
    have hused4 := ComputableInPolyTime.snd e3 encUnary
    have hlam4 := hlam1.comp (h21.comp (h31.comp h41))
    have hqin4 := hqin1.comp (h21.comp (h31.comp h41))
    have hmsg4 := hmsg3.comp h41
    have hml4 := ComputableInPolyTime.length_bits.comp hmsg4
    have hpmsg4 := (computableInPolyTime_poly_eval pMsg).comp hlam4
    have hmin4 : ComputableInPolyTime
        (fun p : ((((List Bool × ℕ) × (List Bool × (ℕ × ℕ))) × List Bool) × Unit) × ℕ =>
          min (if b then unframe (dropFrame p.1.1.2) else unframe p.1.1.2).length
            (pMsg.eval p.1.1.1.1.1.length)) e4 encUnary :=
      poly_congr (ComputableInPolyTime.ite' (hml4.unary_le' hpmsg4) hml4 hpmsg4) fun p => by
        by_cases h : (if b then unframe (dropFrame p.1.1.2) else unframe p.1.1.2).length ≤
            pMsg.eval p.1.1.1.1.1.length
        · simp [h]
        · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]
    have hq2_loop := hiter_sim_pt (encA := e4)
      (fun p => p.1.1.1.1.1.length) hlam4 (fun p => p.1.1.1.1.2) hqin4
      (fun p => A.q₂ p.1.1.1.1.1.length) (A.polyTime_q₂.comp hlam4)
      (fun p => (dropFrame (dropFrame p.1.1.2),
        (A.chooseChallenge.outWidth p.1.1.1.2.1.length p.1.1.1.2.2.1 +
          ctW p.1.1.1.1.1.length
            (min (if b then unframe (dropFrame p.1.1.2) else unframe p.1.1.2).length
              (pMsg.eval p.1.1.1.1.1.length)), p.2)))
      ((hcls'3.comp h41).prod
        (((hqc2.comp (h31.comp h41)).unary_add' (hctW_pt.comp (hlam4.prod hmin4))).prod hused4))
    let e5 := encPair e4 eLoopSt
    have h51 := ComputableInPolyTime.fst e4 eLoopSt
    have hst2 := ComputableInPolyTime.snd e4 eLoopSt
    have hcls2 := (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp hst2
    have hq2 := (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hst2)
    have hlam5 := hlam4.comp h51
    have hqin5 := hqin4.comp h51
    have hcond2 : ComputableInPolyTime
        (fun p : _ => decide (p.2.1.length ≤ clsB p.1.1.1.1.1.1.length ∧
          p.2.2.1 ≤ qB p.1.1.1.1.1.1.length)) e5 encBool :=
      ((ComputableInPolyTime.length_bits.comp hcls2).unary_le' (hclsB_pt.comp hlam5)).bool_and'
        (hq2.unary_le' (hqB_pt.comp hlam5))
    let finBr (lam q_in : ℕ) (st2 : List Bool × (ℕ × ℕ)) : WordOracleComp DeviceOp (List Bool) :=
      if st2.1.length ≤ clsB lam ∧ st2.2.1 ≤ qB lam then
        shiftProgram q_in (A.finish.width st2.1.length st2.2.1) (A.finish.program (st2.1, st2.2.1))
      else pure [false]
    let postCh (lam q_in qc : ℕ) (chOut : List Bool) (used1 : ℕ) :
        WordOracleComp DeviceOp (List Bool) := do
      let msg := if b then unframe (dropFrame chOut) else unframe chOut
      let st2 ← OracleComp.iterate (A.q₂ lam) (simOracleStep lam q_in)
        (dropFrame (dropFrame chOut), (qc + ctW lam (min msg.length (pMsg.eval lam)), used1))
      finBr lam q_in st2
    let eqBr (lam q_in qc used0 : ℕ) (chOut : List Bool) : WordOracleComp DeviceOp (List Bool) :=
      if decide ((unframe chOut).length = (unframe (dropFrame chOut)).length) = true then do
        let msg := if b then unframe (dropFrame chOut) else unframe chOut
        let used1 ← encMsgProg lam q_in qc used0 msg
        postCh lam q_in qc chOut used1
      else pure [false]
    have hfin_prog : IsOraclePPTOn (Operation := DeviceOp) e5 encBits
        (fun p => finBr p.1.1.1.1.1.1.length p.1.1.1.1.1.2 p.2) :=
      (IsOraclePPTOn.cond hcond2
        (isOraclePPTOn_shiftProgram A.finish.oraclePPT (hcls2.prod hq2) hqin5
          (A.finish.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hcls2).prod hq2)))
        (ComputableInPolyTime.const [false]).isOraclePPTOn).congr fun p => by simp [finBr]
    have hq2_fin := hq2_loop.bind_with (second := fun p st2 =>
      finBr p.1.1.1.1.1.length p.1.1.1.1.2 st2) hfin_prog
    have heq_branch := IsOraclePPTOn.cond hcond_eq
      (henc_ch.bind_with (second := fun p used1 =>
        postCh p.1.1.1.1.length p.1.1.1.2 (A.chooseChallenge.outWidth p.1.1.2.1.length
          p.1.1.2.2.1) p.1.2 used1) hq2_fin)
      (ComputableInPolyTime.const [false]).isOraclePPTOn
    have hreset_eq := hreset_ch.bind_with (second := fun p _ =>
      eqBr p.1.1.1.length p.1.1.2 (A.chooseChallenge.outWidth p.1.2.1.length p.1.2.2.1)
        p.1.2.2.2 p.2) heq_branch
    have hch_branch := IsOraclePPTOn.cond hcond1
      (hch_step.bind_with (second := fun p chOut => do
        let qc := A.chooseChallenge.outWidth p.2.1.length p.2.2.1
        resetRange (p.1.2 + qc) (W_adv p.1.1.length + W_obf p.1.1.length - qc)
        eqBr p.1.1.length p.1.2 qc p.2.2.2 chOut) hreset_eq)
      (ComputableInPolyTime.const [false]).isOraclePPTOn
    exact (h1.bind_with (second := fun p st1 =>
      if decide (st1.1.length ≤ clsB p.1.length ∧ st1.2.1 ≤ qB p.1.length) = true then do
        let chOut ← shiftProgram p.2 (A.chooseChallenge.width st1.1.length st1.2.1)
          (A.chooseChallenge.program (st1.1, st1.2.1))
        let qc := A.chooseChallenge.outWidth st1.1.length st1.2.1
        resetRange (p.2 + qc) (W_adv p.1.length + W_obf p.1.length - qc)
        eqBr p.1.length p.2 qc st1.2.2 chOut
      else pure [false]) hch_branch).congr fun p => by
        dsimp only [simProg, eqBr, postCh, finBr]; simp
  refine ⟨⟨W_sim, simProg, hWsim_pt, fun n q_in => by dsimp only [W_sim]; omega, hsimProg_pt⟩,
    fun lam μ => ?_⟩
  set tot := ℓ.eval lam
  set q_in := tot * wObf lam
  set M := W_sim lam q_in
  set μZ : PMF (QuantumState (wObf lam)) :=
    (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).map
      (QuantumState.cast (by rw [size_zeroCircuit (hs_pos lam)]))
  let encSim (msg : List Bool) : PMF (QuantumState (ctW lam msg.length)) :=
    (sampleBitList μ μZ msg).map fun os =>
      if hlen : os.length ≤ ctN lam msg.length then
        (packSlots (hwObf_le_slotW lam (ctN lam msg.length) (by dsimp only [ctN]; omega))
          os).embedPrefix (Nat.mul_le_mul_right _ hlen)
      else QuantumState.zero _
  let stepSim (st : List Bool × (q : ℕ) × QuantumState q) :
      PMF (List Bool × (q : ℕ) × QuantumState q) :=
    (A.queryStep.eval st.1 st.2.2).bind fun ⟨out, ρ'⟩ =>
      (encSim (unframe out)).map fun ct => (dropFrame out, ⟨_, ρ'.tensor ct⟩)
  -- Loop simulation induction over `k` adaptive oracle steps.
  have hloop_sim : ∀ {β : Type} (tMax : ℕ) (invR : ℕ → List Bool → ℕ → Prop)
      (hinv_bound : ∀ t ≤ tMax, ∀ cls q, invR t cls q →
        cls.length ≤ clsB lam ∧ q ≤ qB lam ∧
        (t < tMax → ∀ (ρ : QuantumState q) out ρ', (out, ρ') ∈ (A.queryStep.eval cls ρ).support →
          (unframe out).length ≤ pMsg.eval lam ∧
          ∀ wct, wct ≤ Wq lam →
            invR (t + 1) (dropFrame out) (A.queryStep.outWidth cls.length q + wct)))
      (k t0 remMin used remLen : ℕ) (htot : used + remLen = tot) (htk : t0 + k ≤ tMax)
      (hrem : k * pMsg.eval lam + remMin ≤ remLen)
      (cls0 : List Bool) {q0 : ℕ} (ρ0 : QuantumState q0) (h0 : invR t0 cls0 q0)
      (cont : List Bool → (q : ℕ) → QuantumState q → PMF β)
      (progCont : List Bool × (ℕ × ℕ) → WordOracleComp DeviceOp β)
      (hcont : ∀ cls q (ρ : QuantumState q) u' r' (hu'r' : u' + r' = tot), remMin ≤ r' →
        (hinv : invR (t0 + k) cls q) →
        ((PMF.iid μ r').bind fun g' =>
          (ProbOracleComp.runWith (qHandler M) (progCont (cls, (q, u')))
            ((((padSupply u' g').cast (by rw [hu'r'])).tensor ρ).toDevice
              (by
                have hq_le := (hinv_bound (t0 + k) htk cls q hinv).2.1
                dsimp only [M, W_sim, W_adv, q_in, wObf]; omega))).map Prod.fst) = cont cls q ρ),
      ((PMF.iid μ remLen).bind fun g =>
        (ProbOracleComp.runWith (qHandler M)
          (do
            let st ← OracleComp.iterate k (simOracleStep lam q_in) (cls0, (q0, used))
            progCont st)
          ((((padSupply used g).cast (by rw [htot])).tensor ρ0).toDevice
            (by
              have hq_le := (hinv_bound t0 (by omega) cls0 q0 h0).2.1
              dsimp only [M, W_sim, W_adv, q_in, wObf]; omega))).map Prod.fst) =
      (bindIterate k stepSim (cls0, ⟨q0, ρ0⟩)).bind fun st => cont st.1 st.2.1 st.2.2 := by
    intro β tMax invR hinv_bound k
    induction k with
    | zero =>
      intro t0 remMin used remLen htot _ hrem cls0 q0 ρ0 h0 cont progCont hcont
      simp only [OracleComp.iterate_zero, pure_bind, bindIterate_zero, PMF.pure_bind]
      exact hcont cls0 q0 ρ0 used remLen htot (by simpa using hrem) h0
    | succ k ih =>
      intro t0 remMin used remLen htot htk hrem cls0 q0 ρ0 h0 cont progCont hcont
      have hbind_front : ∀ n (a : List Bool × (q : ℕ) × QuantumState q),
          bindIterate (n + 1) stepSim a = (stepSim a).bind (bindIterate n stepSim) := by
        intro n
        induction n with
        | zero =>
          intro a; rw [bindIterate_succ, bindIterate_zero, PMF.pure_bind]
          exact (PMF.bind_pure _).symm
        | succ n ihn =>
          intro a; rw [bindIterate_succ, ihn a, PMF.bind_bind]; rfl
      obtain ⟨hcls0, hq0, hstep0⟩ := hinv_bound t0 (by omega) cls0 q0 h0
      have hw0 : q_in + A.queryStep.width cls0.length q0 ≤ M := by
        have := hw_qs_le lam cls0.length q0 hcls0 hq0; dsimp only [M, W_sim]; omega
      rw [hbind_front k]
      have hstep_run (g : Fin remLen → QuantumState (wObf lam)) :
          (ProbOracleComp.runWith (qHandler M)
            (do let st ← OracleComp.iterate (k + 1) (simOracleStep lam q_in) (cls0, (q0, used))
                progCont st)
            ((((padSupply used g).cast (by rw [htot])).tensor ρ0).toDevice (by
              have := A.queryStep.inWidth_le cls0.length q0
              dsimp only [M, W_sim] at hw0 ⊢; omega))).map Prod.fst =
          (A.queryStep.eval cls0 ρ0).bind fun ⟨out, ρ'⟩ =>
            (ProbOracleComp.runWith (qHandler M)
              (do let q' := A.queryStep.outWidth cls0.length q0
                  let used' ← encMsgProg lam q_in q' used (unframe out)
                  let st ← OracleComp.iterate k (simOracleStep lam q_in)
                    (dropFrame out, (q' + ctW lam (min (unframe out).length (pMsg.eval lam)),
                      used'))
                  progCont st)
              ((((padSupply used g).cast (by rw [htot])).tensor ρ').toDevice (by
                have := A.queryStep.outWidth_le cls0.length q0
                dsimp only [M, W_sim] at hw0 ⊢; omega))).map Prod.fst := by
        rw [iterate_succ_front]
        dsimp only [simOracleStep]
        rw [ite_eq_left ⟨hcls0, hq0⟩]
        simp only [bind_assoc]
        have hM_sub : M - (q_in + A.queryStep.outWidth cls0.length q0) =
            W_adv lam + W_obf lam - A.queryStep.outWidth cls0.length q0 := by
          dsimp only [M, W_sim]; omega
        rw [← hM_sub]
        exact runWith_channel_at_offset_reset_bind A.queryStep cls0 hw0 _
          ((padSupply used g).cast (by rw [htot])) ρ0
      simp_rw [hstep_run]
      rw [PMF.bind_comm]
      dsimp only [stepSim]
      conv_rhs => rw [PMF.bind_bind, PMF.bind_bind]
      refine pmf_bind_congr_support _ _ _ fun ⟨out, ρ'⟩ hmem => ?_
      obtain ⟨hmsg_le, hnext_inv⟩ := hstep0 (by omega) ρ0 out ρ' hmem
      have hct_le_Wq : ctW lam (unframe out).length ≤ Wq lam :=
        hctW_le_Wq lam (unframe out).length hmsg_le
      have hnext := hnext_inv (ctW lam (unframe out).length) hct_le_Wq
      have hq'_ct_le_qB : A.queryStep.outWidth cls0.length q0 + ctW lam (unframe out).length ≤
          qB lam := (hinv_bound (t0 + 1) (by omega) _ _ hnext).2.1
      have hq'_ct_Wadv : A.queryStep.outWidth cls0.length q0 + ctW lam (unframe out).length ≤
          W_adv lam := by dsimp only [W_adv]; omega
      have hrem_msg : (unframe out).length ≤ remLen := by rw [Nat.succ_mul] at hrem; omega
      rw [Nat.min_eq_left hmsg_le]
      rw [hencMsg_eval lam tot used remLen (A.queryStep.outWidth cls0.length q0) htot
        (unframe out) hmsg_le hq'_ct_Wadv hrem_msg μ ρ'
        (fun used' => do
          let st ← OracleComp.iterate k (simOracleStep lam q_in)
            (dropFrame out,
              (A.queryStep.outWidth cls0.length q0 + ctW lam (unframe out).length, used'))
          progCont st)]
      conv_rhs => rw [PMF.bind_map]
      refine pmf_bind_congr_support _ _ _ fun ct _ => ?_
      have hc_le : (unframe out).count true ≤ (unframe out).length := List.count_le_length
      have htot' : used + (unframe out).count true + (remLen - (unframe out).count true) = tot := by
        omega
      have hrem_next : k * pMsg.eval lam + remMin ≤ remLen - (unframe out).count true := by
        rw [Nat.succ_mul] at hrem; omega
      exact ih (t0 + 1) remMin (used + (unframe out).count true) (remLen - (unframe out).count true)
        htot' (by omega) hrem_next (dropFrame out) (ρ'.tensor ct) hnext cont progCont
        (fun cls q ρ u' r' hu'r' hmin hinv' =>
          hcont cls q ρ u' r' hu'r' hmin (by rwa [show t0 + (k + 1) = t0 + 1 + k by omega]))
  obtain ⟨hpre_res, hch_res, hpost_res⟩ := hres lam 0 (Wq lam)
  simp only [Nat.add_zero] at hpre_res hch_res hpost_res
  have hpre_bnd := fun t ht cls q (hr : IndCpaReachPre false A.queryStep lam 0 (Wq lam) t cls q) =>
    let ⟨h1, h2, h3⟩ := hpre_res t ht cls q hr
    And.intro h1 (And.intro h2 fun hlt ρ out ρ' hmem => And.intro (h3 hlt ρ out ρ' hmem)
      fun wct hwct => IndCpaReachPre.step (isCls := false) hr hmem [] wct hwct)
  have hpost_bnd := fun t ht cls q
      (hr : IndCpaReachPost false A.q₁ A.queryStep A.chooseChallenge lam 0 (Wq lam) t cls q) =>
    let ⟨h1, h2, h3⟩ := hpost_res t ht cls q hr
    And.intro h1 (And.intro h2 fun hlt ρ out ρ' hmem => And.intro (h3 hlt ρ out ρ' hmem)
      fun wct hwct => IndCpaReachPost.step (isCls := false) hr hmem [] wct hwct)
  have hinit_dev (f : Fin tot → QuantumState (wObf lam)) :
      (QuantumState.tensorTuple f).toDevice (by dsimp only [M, W_sim, q_in, wObf]; omega : q_in ≤
        M) =
      (((padSupply 0 f).cast (by simp [q_in])).tensor (QuantumState.zero 0)).toDevice
        (by dsimp only [M, W_sim]; omega : q_in + 0 ≤ M) := by
    rw [toDevice_tensor_zero_right, padSupply_zero, quantumState_cast_cast]
    exact (toDevice_cast rfl _ _).symm
  -- First compute the raw `List Bool` output PMF, then map `headD false`.
  have hmain_raw :
      ((PMF.iid μ tot).bind fun f =>
        (ProbOracleComp.runWith (qHandler M) (simProg (encUnary lam, q_in))
          ((QuantumState.tensorTuple f).toDevice (by dsimp only [M, W_sim, q_in, wObf]; omega))).map
          Prod.fst) =
      (bindIterate (A.q₁ lam) stepSim (encUnary lam, ⟨0, QuantumState.zero 0⟩)).bind fun st1 =>
        (A.chooseChallenge.eval st1.1 st1.2.2).bind fun ⟨chOut, ρc⟩ =>
          let m₀ := unframe chOut
          let rest := dropFrame chOut
          let m₁ := unframe rest
          let cls' := dropFrame rest
          if m₀.length = m₁.length then
            (encSim (if b then m₁ else m₀)).bind fun ctStar =>
              (bindIterate (A.q₂ lam) stepSim (cls', ⟨_, ρc.tensor ctStar⟩)).bind fun st2 =>
                A.finish.eval st2.1 st2.2.2
          else PMF.pure [false] := by
    simp_rw [hinit_dev]
    have hlam_len : (encUnary lam).length = lam := by simp [encUnary_apply]
    dsimp only [simProg]
    simp_rw [hlam_len]
    refine hloop_sim (A.q₁ lam) (IndCpaReachPre false A.queryStep lam 0 (Wq lam)) hpre_bnd
      (A.q₁ lam) 0 (pMsg.eval lam + A.q₂ lam * pMsg.eval lam) 0 tot (by omega) (by omega)
      (by have := hℓ lam; dsimp only [tot]; nlinarith)
      (encUnary lam) (QuantumState.zero 0) IndCpaReachPre.zero
      (fun cls1 q1 ρ1 =>
        (A.chooseChallenge.eval cls1 ρ1).bind fun ⟨chOut, ρc⟩ =>
          let m₀ := unframe chOut
          let rest := dropFrame chOut
          let m₁ := unframe rest
          let cls' := dropFrame rest
          if m₀.length = m₁.length then
            (encSim (if b then m₁ else m₀)).bind fun ctStar =>
              (bindIterate (A.q₂ lam) stepSim (cls', ⟨_, ρc.tensor ctStar⟩)).bind fun st2 =>
                A.finish.eval st2.1 st2.2.2
          else PMF.pure [false])
      (fun st1 =>
        if st1.1.length ≤ clsB lam ∧ st1.2.1 ≤ qB lam then do
          let chOut ← shiftProgram q_in (A.chooseChallenge.width st1.1.length st1.2.1)
            (A.chooseChallenge.program (st1.1, st1.2.1))
          let qc := A.chooseChallenge.outWidth st1.1.length st1.2.1
          resetRange (q_in + qc) (W_adv lam + W_obf lam - qc)
          let m₀ := unframe chOut
          let rest := dropFrame chOut
          let m₁ := unframe rest
          let cls' := dropFrame rest
          if m₀.length = m₁.length then do
            let msg := if b then m₁ else m₀
            let used1 ← encMsgProg lam q_in qc st1.2.2 msg
            let st2 ← OracleComp.iterate (A.q₂ lam) (simOracleStep lam q_in)
              (cls', (qc + ctW lam (min msg.length (pMsg.eval lam)), used1))
            if st2.1.length ≤ clsB lam ∧ st2.2.1 ≤ qB lam then
              shiftProgram q_in (A.finish.width st2.1.length st2.2.1)
                (A.finish.program (st2.1, st2.2.1))
            else pure [false]
          else pure [false]
        else pure [false]) ?_
    intro cls1 q1 ρ1 u1 r1 hu1r1 hmin1 hreach1
    simp only [Nat.zero_add] at hreach1
    obtain ⟨hcls1, hq1, _⟩ := hpre_res (A.q₁ lam) le_rfl cls1 q1 hreach1
    have hw_ch : q_in + A.chooseChallenge.width cls1.length q1 ≤ M := by
      have := hw_ch_le lam cls1.length q1 hcls1 hq1; dsimp only [M, W_sim]; omega
    let qc1 := A.chooseChallenge.outWidth cls1.length q1
    let chCont (chOut : List Bool) : WordOracleComp DeviceOp (List Bool) :=
      if (unframe chOut).length = (unframe (dropFrame chOut)).length then do
        let msg := if b then unframe (dropFrame chOut) else unframe chOut
        let used1 ← encMsgProg lam q_in qc1 u1 msg
        let st2 ← OracleComp.iterate (A.q₂ lam) (simOracleStep lam q_in)
          (dropFrame (dropFrame chOut), (qc1 + ctW lam (min msg.length (pMsg.eval lam)), used1))
        if st2.1.length ≤ clsB lam ∧ st2.2.1 ≤ qB lam then
          shiftProgram q_in (A.finish.width st2.1.length st2.2.1) (A.finish.program (st2.1,
            st2.2.1))
        else pure [false]
      else pure [false]
    have hch_step_eq (g1 : Fin r1 → QuantumState (wObf lam)) :
        (ProbOracleComp.runWith (qHandler M)
          (if cls1.length ≤ clsB lam ∧ q1 ≤ qB lam then do
            let chOut ← shiftProgram q_in (A.chooseChallenge.width cls1.length q1)
              (A.chooseChallenge.program (cls1, q1))
            resetRange (q_in + qc1) (W_adv lam + W_obf lam - qc1)
            chCont chOut
          else pure [false])
          ((((padSupply u1 g1).cast (by rw [hu1r1])).tensor ρ1).toDevice (by
            have := A.chooseChallenge.inWidth_le cls1.length q1
            dsimp only [M, W_sim] at hw_ch ⊢; omega))).map Prod.fst =
        (A.chooseChallenge.eval cls1 ρ1).bind fun ⟨chOut, ρc⟩ =>
          (ProbOracleComp.runWith (qHandler M) (chCont chOut)
            ((((padSupply u1 g1).cast (by rw [hu1r1])).tensor ρc).toDevice (by
              have := A.chooseChallenge.outWidth_le cls1.length q1
              dsimp only [M, W_sim] at hw_ch ⊢; omega))).map Prod.fst := by
      rw [ite_eq_left ⟨hcls1, hq1⟩]
      have hM_sub : M - (q_in + qc1) = W_adv lam + W_obf lam - qc1 := by
        dsimp only [M, W_sim]; omega
      rw [← hM_sub]
      exact runWith_channel_at_offset_reset_bind A.chooseChallenge cls1 hw_ch chCont
        ((padSupply u1 g1).cast (by rw [hu1r1])) ρ1
    refine Eq.trans (congrArg (PMF.bind _) (funext hch_step_eq)) ?_
    rw [PMF.bind_comm]
    refine pmf_bind_congr_support _ _ _ fun ⟨chOut, ρc⟩ hch_mem => ?_
    dsimp only [chCont, qc1]
    by_cases heq_len : (unframe chOut).length = (unframe (dropFrame chOut)).length
    · simp only [heq_len, ↓reduceIte]
      have hm0_le : (unframe chOut).length ≤ pMsg.eval lam :=
        hch_res cls1 q1 hreach1 ρ1 chOut ρc hch_mem heq_len
      set msg := if b then unframe (dropFrame chOut) else unframe chOut
      have hmsg_le : msg.length ≤ pMsg.eval lam := by
        dsimp only [msg]; cases b <;> simp [← heq_len, hm0_le]
      have hctStar_Wq : ctW lam msg.length ≤ Wq lam := hctW_le_Wq lam msg.length hmsg_le
      have hpost0 : IndCpaReachPost false A.q₁ A.queryStep A.chooseChallenge lam 0 (Wq lam) 0
          (dropFrame (dropFrame chOut))
          (A.chooseChallenge.outWidth cls1.length q1 + ctW lam msg.length) := by
        simpa using IndCpaReachPost.challenge (isCls := false) hreach1 hch_mem heq_len []
          (ctW lam msg.length) (by simpa using hctStar_Wq)
      have hqc_ct_qB : A.chooseChallenge.outWidth cls1.length q1 + ctW lam msg.length ≤ qB lam :=
        (hpost_res 0 (Nat.zero_le _) _ _ hpost0).2.1
      have hqc_ct_Wadv : A.chooseChallenge.outWidth cls1.length q1 + ctW lam msg.length ≤
          W_adv lam := by dsimp only [W_adv]; omega
      rw [Nat.min_eq_left hmsg_le]
      rw [hencMsg_eval lam tot u1 r1 (A.chooseChallenge.outWidth cls1.length q1) hu1r1
        msg hmsg_le hqc_ct_Wadv (by omega) μ ρc
        (fun used1 => do
          let st2 ← OracleComp.iterate (A.q₂ lam) (simOracleStep lam q_in)
            (dropFrame (dropFrame chOut),
              (A.chooseChallenge.outWidth cls1.length q1 + ctW lam msg.length, used1))
          if st2.1.length ≤ clsB lam ∧ st2.2.1 ≤ qB lam then
            shiftProgram q_in (A.finish.width st2.1.length st2.2.1)
              (A.finish.program (st2.1, st2.2.1))
          else pure [false])]
      refine pmf_bind_congr_support _ _ _ fun ctStar _ => ?_
      have hc_le : msg.count true ≤ msg.length := List.count_le_length
      refine hloop_sim (A.q₂ lam)
        (IndCpaReachPost false A.q₁ A.queryStep A.chooseChallenge lam 0 (Wq lam)) hpost_bnd
        (A.q₂ lam) 0 0 (u1 + msg.count true) (r1 - msg.count true) (by omega) (by omega)
        (by omega) (dropFrame (dropFrame chOut)) (ρc.tensor ctStar) hpost0
        (fun cls2 _ ρ2 => A.finish.eval cls2 ρ2)
        (fun st2 =>
          if st2.1.length ≤ clsB lam ∧ st2.2.1 ≤ qB lam then
            shiftProgram q_in (A.finish.width st2.1.length st2.2.1)
              (A.finish.program (st2.1, st2.2.1))
          else pure [false]) ?_
      intro cls2 q2 ρ2 u2 r2 hu2r2 _ hreach2
      simp only [Nat.zero_add] at hreach2
      obtain ⟨hcls2, hq2, _⟩ := hpost_res (A.q₂ lam) le_rfl cls2 q2 hreach2
      have hw_fin : q_in + A.finish.width cls2.length q2 ≤ M := by
        have := hw_fin_le lam cls2.length q2 hcls2 hq2; dsimp only [M, W_sim]; omega
      refine (pmf_bind_congr_support _ _ (fun _ => A.finish.eval cls2 ρ2) fun g2 _ => ?_).trans
        (PMF.bind_const _ _)
      rw [ite_eq_left ⟨hcls2, hq2⟩]
      exact runWith_quantumInput_at_offset A.finish cls2 hw_fin
        ((padSupply u2 g2).cast (by rw [hu2r2])) ρ2
    · simp only [heq_len, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_map_pure]
      exact PMF.bind_const _ _
  let simQPT : QuantumInputQPT :=
    ⟨W_sim, simProg, hWsim_pt, fun _ _ => by dsimp only [W_sim]; omega, hsimProg_pt⟩
  have hlhs_eq :
      ((PMF.iid μ tot).bind fun f => simQPT.evalBit (encUnary lam) (QuantumState.tensorTuple f)) =
      ((PMF.iid μ tot).bind fun f =>
        (ProbOracleComp.runWith (qHandler M) (simProg (encUnary lam, q_in))
          ((QuantumState.tensorTuple f).toDevice (by dsimp only [M, W_sim, q_in, wObf]; omega))).map
          Prod.fst).map (fun w => w.headD false) := by
    rw [PMF.map_bind]; congr 1; funext f; rw [QuantumInputQPT.evalBit_eq, QuantumInputQPT.eval_eq]
    have hlen : (encUnary lam).length = lam := by simp [encUnary_apply]
    generalize (encUnary lam).length = n at hlen ⊢; subst hlen; rfl
  rw [hlhs_eq, hmain_raw, PMF.map_bind]
  congr 1; funext st1; rw [PMF.map_bind]; congr 1; funext ⟨chOut, ρc⟩
  by_cases heq_len : (unframe chOut).length = (unframe (dropFrame chOut)).length
  · simp only [heq_len, ↓reduceIte, PMF.map_bind]
    congr 1; funext ctStar; congr 1; funext st2; exact (QuantumInputQPT.evalBit_eq _ _ _).symm
  · simp only [heq_len, ↓reduceIte, pmf_map_pure, List.headD_cons]

end Papers.arxiv_2506_19542
