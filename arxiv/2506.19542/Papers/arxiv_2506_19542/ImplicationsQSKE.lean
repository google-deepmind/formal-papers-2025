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
public import Papers.arxiv_2506_19542.QSKEToOWSG
public import Papers.arxiv_2506_19542.QSKEToEFI
import Papers.arxiv_2506_19542.ClassicalQPTLoop
import Papers.arxiv_2506_19542.ImplicationsHelpers
import Papers.arxiv_2506_19542.ImplicationsQSKEBank
import Papers.arxiv_2506_19542.ImplicationsQSKEHelpers
import Papers.arxiv_2506_19542.ImplicationsQSKESim
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind

/-!
# Implications of `(Q, Q, Q)`-iO (`thm:QQQ_QSKE` and `cor:QQQ_OWSG_EFI`)

This module proves Section 5.1 (`implication.tex:6-90`) of Morimae, Shirakawa, and Yamakawa
(`arXiv:2506.19542`): assuming `NP ⊈ i.o.BQP` and the existence of `(Q, Q, Q)`-iO for classical
circuits, there exists an adaptive IND-CPA secure quantum symmetric-key encryption scheme (`QSKE`),
and consequently both mixed-state one-way state generators (`MixedOWSG`) and EFI pairs (`EFIPair`).

## Main results

* `thm_QQQ_QSKE` (Theorem `thm:QQQ_QSKE`): `NP ⊈ i.o.BQP` and `(Q, Q, Q)`-iO imply `Nonempty QSKE`.
* `cor_QQQ_OWSG_EFI` (Corollary `cor:QQQ_OWSG_EFI`): `NP ⊈ i.o.BQP` and `(Q, Q, Q)`-iO imply
  `Nonempty MixedOWSG ∧ Nonempty EFIPair`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Quantum
open Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

/-! ### Device-State Helpers for Encryption and Decryption -/

private theorem traceSuffix_embedPrefix_self {q M : ℕ} (hqM : q ≤ M) (ρ : QuantumState q) :
    (ρ.embedPrefix hqM).traceSuffix hqM = ρ := by
  ext u v
  rw [QuantumState.traceSuffix_density, partialTraceRight_apply]
  simp only [QuantumState.embedPrefix_density, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply,
    ket_apply]
  rw [Finset.sum_eq_single (fun _ : Fin (M - q) => false)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem quantumState_cast_cast {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (ρ : QuantumState a) : (ρ.cast h1).cast h2 = ρ.cast (h1.trans h2) := by
  subst h1; subst h2; rfl

private theorem traceSuffix_cast_eq' {w₁ w₂ wS : ℕ} (hw : w₁ = w₂) (h1 : w₁ ≤ wS) (h2 : w₂ ≤ wS)
    (ρ : QuantumState wS) :
    (ρ.traceSuffix h1).cast hw = ρ.traceSuffix h2 := by
  subst hw; rfl

private theorem toDevice_cast_tensor {q₁ q₁' q₂ M : ℕ} (hq : q₁ = q₁')
    (h1 : q₁ + q₂ ≤ M) (h2 : q₁' + q₂ ≤ M) (ρ₁ : QuantumState q₁) (ρ₂ : QuantumState q₂) :
    ((ρ₁.cast hq).tensor ρ₂).toDevice h2 = (ρ₁.tensor ρ₂).toDevice h1 := by
  subst hq; rfl

private theorem embedPrefix_packSlots_cast {w : ℕ} {slotW : ℕ → ℕ} {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    (os : List (QuantumState w)) (hw₁ : w ≤ slotW N₁) (hw₂ : w ≤ slotW N₂)
    (h₁ : os.length ≤ N₁) (h₂ : os.length ≤ N₂) :
    ((packSlots hw₁ os).embedPrefix (Nat.mul_le_mul_right _ h₁)).cast (by rw [hN]) =
    (packSlots hw₂ os).embedPrefix (Nat.mul_le_mul_right _ h₂) := by
  subst hN; rfl

private theorem packSlots_snoc {w slotW : ℕ} (hw : w ≤ slotW) (os : List (QuantumState w))
    (σ : QuantumState w) :
    packSlots hw (os ++ [σ]) =
      ((packSlots hw os).tensor (σ.embedPrefix hw)).cast
        (by simp [List.length_append, Nat.add_mul]) := by
  rw [packSlots_append, packSlots_cons, packSlots_nil]
  ext u v
  rw [QuantumState.cast_density, QuantumState.cast_density, QuantumState.tensor_density,
    QuantumState.tensor_density]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, QuantumState.cast_density, QuantumState.tensor_density,
    QuantumState.zero_density, pureState_apply, ket_apply]
  have h0 (z : Fin 0 → Bool) : z = fun _ => false := funext fun i => Fin.elim0 i
  simp only [h0, ↓reduceIte, star_one, mul_one]
  congr 1

private theorem toDevice_zero_zero (M : ℕ) :
    (QuantumState.zero 0).toDevice (Nat.zero_le M) = zeroDevice M := by
  apply DeviceState.ext
  · ext u v; rw [QuantumState.toDevice_density, zeroDevice_density, QuantumState.embedPrefix_zero]
  · exact Subsingleton.elim _ _

private theorem zero_tensor_cast {q : ℕ} (ρ : QuantumState q) :
    ((QuantumState.zero 0).tensor ρ).cast (Nat.zero_add q) = ρ := by
  ext u v
  rw [QuantumState.cast_density, QuantumState.tensor_density, QuantumState.zero_density]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, pureState_apply, ket_apply]
  have h0 (z : Fin 0 → Bool) : z = fun _ => false := funext fun i => Fin.elim0 i
  simp only [h0, ↓reduceIte, star_one, one_mul]
  congr 1 <;> (funext i; dsimp [QuantumState.splitAdd_apply]; congr 1; apply Fin.ext; simp)

private theorem embedPrefix_packSlots_eq_zero_tensor {w slotW N : ℕ} (hw : w ≤ slotW)
    (os : List (QuantumState w)) (hlen : os.length ≤ N) :
    ((packSlots hw os).embedPrefix (Nat.mul_le_mul_right _ hlen)).toDevice le_rfl =
      ((QuantumState.zero 0).tensor (packSlots hw os)).toDevice
        (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ hlen) := by
  rw [toDevice_embedPrefix]
  conv_lhs => rw [← zero_tensor_cast (packSlots hw os)]
  rw [toDevice_cast]

/-! ### Slot-Packed `QSKE` Encryption and Decryption QPT Algorithms -/

/-- Build the `QSKEScheme` encryption `QuantumOutputQPT` obfuscating `P_{k, s(lam)}` on `true`
bits and `Z_{m(lam), s(lam)}` on `false` bits and packing them into `N * slotW N` qubits. -/
private theorem exists_qskeEncQPT (O : QuantumEncObf)
    (m s slotW : ℕ → ℕ)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hs_pt : ComputableInPolyTime s encUnary encUnary)
    (hslotW_pt : ComputableInPolyTime slotW encUnary encUnary)
    (hs_ge : ∀ lam, sMin (m lam) ≤ s lam)
    (hs_pos : ∀ lam, 1 ≤ s lam)
    (hwObf_le_slotW : ∀ lam n, lam ≤ n → O.outWidth lam (m lam) (s lam) ≤ slotW n) :
    ∃ (enc : QuantumOutputQPT) (hout : ∀ n, enc.outWidth n = n * slotW n),
      ∀ (lam : ℕ) (k : BitString (m lam)) (msg : List Bool),
        let x := encPair encBits encBits (encPair encUnary encBits (lam, List.ofFn k), msg)
        let wObf := O.outWidth lam (m lam) (s lam)
        let μP : PMF (QuantumState wObf) :=
          (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).map
            (QuantumState.cast (by rw [size_pointCircuitBit k (hs_ge lam)]))
        let μZ : PMF (QuantumState wObf) :=
          (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).map
            (QuantumState.cast (by rw [size_zeroCircuit (hs_pos lam)]))
        (enc.eval x).map (QuantumState.cast (hout x.length)) =
          (sampleBitList μP μZ msg).map fun os =>
            if hlen : os.length ≤ x.length then
              (packSlots (hwObf_le_slotW lam x.length (by
                simp only [x, length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
                omega)) os).embedPrefix (Nat.mul_le_mul_right _ hlen)
            else QuantumState.zero (x.length * slotW x.length) := by
  let decSk : Decoder (encPair encUnary encBits) := Decoder.unary.pair Decoder.bits
  let circOf (lam : ℕ) (k : List Bool) (b : Bool) : BoolCircuit :=
    if b then ⟨k.length, pointCircuit k (s lam)⟩ else ⟨m lam, zeroCircuit (m lam) (s lam)⟩
  have hcirc_pt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Bool => circOf p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBool) (Boolean.encCircuit 1) := by
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encBits) encBool
    have hlam := (ComputableInPolyTime.fst encUnary encBits).comp hp1
    have hk := (ComputableInPolyTime.snd encUnary encBits).comp hp1
    have hb := ComputableInPolyTime.snd (encPair encUnary encBits) encBool
    have hpt := computableInPolyTime_pointCircuit.comp (hk.prod (hs_pt.comp hlam))
    have hzr := computableInPolyTime_zeroCircuit.comp ((hm_pt.comp hlam).prod (hs_pt.comp hlam))
    exact ComputableInPolyTime.ite' hb hpt hzr
  have hcircX_pt : ComputableInPolyTime
      (fun q : List Bool × ℕ =>
        let sk := decSk.decode (unframe q.1)
        circOf sk.1 sk.2 ((dropFrame q.1).getD q.2 false))
      (encPair encBits encUnary) (Boolean.encCircuit 1) := by
    have hx := ComputableInPolyTime.fst encBits encUnary
    have hidx := ComputableInPolyTime.snd encBits encUnary
    have hsk := decSk.computableInPolyTime.comp (ComputableInPolyTime.unframe.comp hx)
    have hb := ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.dropFrame.comp hx)
      hidx false
    exact hcirc_pt.comp (hsk.prod hb)
  have hlamX_pt : ComputableInPolyTime
      (fun q : List Bool × ℕ => (decSk.decode (unframe q.1)).1)
      (encPair encBits encUnary) encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      (decSk.computableInPolyTime.comp
        (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.fst encBits encUnary)))
  have hwStep_pt : ComputableInPolyTime
      (fun q : List Bool × ℕ =>
        let sk := decSk.decode (unframe q.1)
        let C := circOf sk.1 sk.2 ((dropFrame q.1).getD q.2 false)
        O.width sk.1 C.1 C.2.size)
      (encPair encBits encUnary) encUnary :=
    O.polyTime_width.comp
      ((hlamX_pt.prod (computableInPolyTime_circuit_inLen.comp hcircX_pt)).prod
        (computableInPolyTime_circuit_size.comp hcircX_pt))
  have houtStep_pt : ComputableInPolyTime
      (fun q : List Bool × ℕ =>
        let sk := decSk.decode (unframe q.1)
        let C := circOf sk.1 sk.2 ((dropFrame q.1).getD q.2 false)
        O.outWidth sk.1 C.1 C.2.size)
      (encPair encBits encUnary) encUnary :=
    O.polyTime_outWidth.comp
      ((hlamX_pt.prod (computableInPolyTime_circuit_inLen.comp hcircX_pt)).prod
        (computableInPolyTime_circuit_size.comp hcircX_pt))
  obtain ⟨cw, dw, hpbW⟩ := exists_poly_bound hwStep_pt
  let outW (n : ℕ) : ℕ := n * slotW n
  let W_obf (n : ℕ) : ℕ := cw * (3 * n + 2) ^ dw
  let W_tot (n : ℕ) : ℕ := outW n + n * W_obf n
  have houtW_pt : ComputableInPolyTime outW encUnary encUnary :=
    (ComputableInPolyTime.id' (encIn := encUnary)).unary_mul' hslotW_pt
  have hWobf_pt : ComputableInPolyTime W_obf encUnary encUnary :=
    (ComputableInPolyTime.const cw).unary_mul'
      ((ComputableInPolyTime.unary_pow dw).comp
        (((ComputableInPolyTime.const 3).unary_mul'
          (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 2)))
  have hWtot_pt : ComputableInPolyTime W_tot encUnary encUnary :=
    houtW_pt.unary_add' ((ComputableInPolyTime.id' (encIn := encUnary)).unary_mul' hWobf_pt)
  let encStep (x : List Bool) (idx : ℕ) : WordOracleComp DeviceOp ℕ := do
    let sk := decSk.decode (unframe x)
    let C := circOf sk.1 sk.2 ((dropFrame x).getD idx false)
    let off := outW x.length + idx * W_obf x.length
    shiftProgram off (O.width sk.1 C.1 C.2.size) (O.program (sk.1, C))
    swapBlock (idx * slotW x.length) off (O.outWidth sk.1 C.1 C.2.size)
    pure (idx + 1)
  let encProg (x : List Bool) : WordOracleComp DeviceOp Unit :=
    (fun _ => ()) <$> OracleComp.iterate (dropFrame x).length (encStep x) 0
  have hencProg_pt : IsOraclePPTOn (Operation := DeviceOp) encBits encUnit encProg := by
    have hstep_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encUnary
        (fun q : List Bool × ℕ => encStep q.1 q.2) := by
      have hx := ComputableInPolyTime.fst encBits encUnary
      have hidx := ComputableInPolyTime.snd encBits encUnary
      have hxlen := ComputableInPolyTime.length_bits.comp hx
      have hoff := (houtW_pt.comp hxlen).unary_add' (hidx.unary_mul' (hWobf_pt.comp hxlen))
      have h1 := isOraclePPTOn_shiftProgram O.oraclePPT (hlamX_pt.prod hcircX_pt) hoff hwStep_pt
      let e1 := encPair (encPair encBits encUnary) encUnit
      have h1p := ComputableInPolyTime.fst (encPair encBits encUnary) encUnit
      have h2 := isOraclePPTOn_swapBlock
        ((hidx.comp h1p).unary_mul' (hslotW_pt.comp (hxlen.comp h1p)))
        (hoff.comp h1p) (houtStep_pt.comp h1p)
      have h3 : ComputableInPolyTime
          (fun r : ((List Bool × ℕ) × Unit) × Unit => r.1.1.2 + 1)
          (encPair e1 encUnit) encUnary :=
        (hidx.comp (h1p.comp (ComputableInPolyTime.fst e1 encUnit))).unary_add' (.const 1)
      exact h1.bind_with (h2.bind_with h3.isOraclePPTOn)
    have hiter := (IsOraclePPTOn.iterateWith_spec (Operation := DeviceOp)
      (input := encBits) (stateEncoding := encUnary)
      (count := fun x => (dropFrame x).length) (initial := fun _ => 0)
      (step := encStep)
      (ComputableInPolyTime.length_bits.comp ComputableInPolyTime.dropFrame) (.const 0)
      hstep_pt (fun _ i st => st = i) (fun _ => rfl)
      (fun x i st _ hst next hnext => by
        obtain ⟨_, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        rw [OracleComp.eq_of_mem_supportWith_pure hnext, hst])
      ComputableInPolyTime.length_bits.polyBounded
      (fun x i st hi hst => by
        have := length_dropFrame_le x; simp only [encUnary_apply, List.length_replicate]; omega)).1
    exact hiter.map (.const ())
  let enc : QuantumOutputQPT :=
    { width := W_tot
      outWidth := outW
      program := encProg
      polyTime_width := hWtot_pt
      polyTime_outWidth := houtW_pt
      outWidth_le := fun n => Nat.le_add_right _ _
      oraclePPT := hencProg_pt }
  refine ⟨enc, fun _ => rfl, fun lam k msg => ?_⟩
  set x := encPair encBits encBits (encPair encUnary encBits (lam, List.ofFn k), msg)
  set wObf := O.outWidth lam (m lam) (s lam)
  set slotWN := slotW x.length
  have hlam_le_x : lam ≤ x.length := by
    simp only [x, length_encPair, encBits_apply, encUnary_apply, List.length_replicate]; omega
  have hw_slot : wObf ≤ slotWN := hwObf_le_slotW lam x.length hlam_le_x
  have hsk_dec : decSk.decode (unframe x) = (lam, List.ofFn k) := by
    rw [unframe_encPair_encBits]; exact decSk.decode_enc _
  have hmsg_dec : dropFrame x = msg := dropFrame_encPair encBits encBits _ _
  have hmsg_le_x : msg.length ≤ x.length := by
    have := length_dropFrame_le x; rwa [hmsg_dec] at this
  set μP : PMF (QuantumState wObf) :=
    (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).map
      (QuantumState.cast (by rw [size_pointCircuitBit k (hs_ge lam)]))
  set μZ : PMF (QuantumState wObf) :=
    (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).map
      (QuantumState.cast (by rw [size_zeroCircuit (hs_pos lam)]))
  have hfront_enc : ∀ n r, OracleComp.iterate (n + 1) (encStep x) r =
      encStep x r >>= OracleComp.iterate n (encStep x) := by
    intro n; induction n with
    | zero =>
      intro r; rw [OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind,
        show OracleComp.iterate 0 (encStep x) = pure from funext (OracleComp.iterate_zero _),
        bind_pure]
    | succ n ihn => intro r; rw [OracleComp.iterate_succ, ihn r, bind_assoc]; rfl
  have hloop : ∀ kRem r (hkr : r + kRem ≤ msg.length) (os : List (QuantumState wObf))
      (hos : os.length = r) (ρ : QuantumState (outW x.length + r * W_obf x.length))
      (htrace : ρ.traceSuffix (Nat.le_add_right _ _) =
        (packSlots hw_slot os).embedPrefix (Nat.mul_le_mul_right _ (by omega)))
      (hzero : ∀ u v, (∃ j : Fin (outW x.length + r * W_obf x.length),
        r * slotWN ≤ j.val ∧ j.val < outW x.length ∧ (u j = true ∨ v j = true)) →
        ρ.density u v = 0),
      (ProbOracleComp.runWith (qHandler (W_tot x.length))
        (OracleComp.iterate kRem (encStep x) r)
        (ρ.toDevice (by
          have h1 : r * W_obf x.length ≤ x.length * W_obf x.length :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [W_tot]; omega))).map
          (fun p => (deviceToQuantumState p.2).traceSuffix (Nat.le_add_right _ _)) =
      (sampleBitList μP μZ ((msg.drop r).take kRem)).map fun os2 =>
        if hlen : (os ++ os2).length ≤ x.length then
          (packSlots hw_slot (os ++ os2)).embedPrefix (Nat.mul_le_mul_right _ hlen)
        else QuantumState.zero (outW x.length) := by
    intro kRem
    induction kRem with
    | zero =>
      intro r hkr os hos ρ htrace _
      have hle : os.length ≤ x.length := by omega
      have hr_le : outW x.length + r * W_obf x.length ≤ W_tot x.length := by
        have := Nat.mul_le_mul_right (W_obf x.length) (show r ≤ x.length by omega)
        dsimp only [W_tot]; omega
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, pmf_map_pure,
        List.take_zero, sampleBitList_nil, List.append_nil, dite_eq_left hle]
      have h1 : (deviceToQuantumState (ρ.toDevice hr_le)).traceSuffix (Nat.le_add_right _ _) =
          ρ.traceSuffix (Nat.le_add_right _ _) := by
        rw [← traceSuffix_traceSuffix (Nat.le_add_right _ _) hr_le,
          deviceToQuantumState_toDevice, traceSuffix_embedPrefix_self]
      rw [h1, htrace]
      congr 1
      have hnil : ∀ {l₁ l₂ : List (QuantumState wObf)} (heq : l₁ = l₂)
          (h1 : l₁.length ≤ x.length) (h2 : l₂.length ≤ x.length),
          (packSlots hw_slot l₁).embedPrefix (Nat.mul_le_mul_right _ h1) =
          (packSlots hw_slot l₂).embedPrefix (Nat.mul_le_mul_right _ h2) := by
        rintro _ _ rfl _ _; rfl
      exact hnil (List.append_nil os).symm (by omega) (by simp; omega)
    | succ kRem ih =>
      intro r hkr os hos ρ htrace hzero
      have hr_lt : r < msg.length := by omega
      have hdrop_take : (msg.drop r).take (kRem + 1) =
          msg[r] :: (msg.drop (r + 1)).take kRem := by
        rw [List.drop_eq_getElem_cons hr_lt, List.take_succ_cons]
      rw [hdrop_take, hfront_enc kRem r, ProbOracleComp.runWith_bind, PMF.map_bind]
      dsimp only [encStep]
      have hget : msg.getD r false = msg[r] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt]; rfl
      rw [hsk_dec, hmsg_dec, hget]
      set C := circOf lam (List.ofFn k) msg[r]
      have hC_eq : C = if msg[r] then ⟨m lam, pointCircuitBit k (s lam)⟩
          else ⟨m lam, zeroCircuit (m lam) (s lam)⟩ := by
        dsimp only [C, circOf]; cases msg[r]
        · rfl
        · exact (boolCircuit_pointCircuitBit k (s lam)).symm
      have hC_outW : O.outWidth lam C.1 C.2.size = wObf := by
        cases hb : msg[r]
        · have hC0 : C = ⟨m lam, zeroCircuit (m lam) (s lam)⟩ := by rw [hC_eq, hb]; rfl
          rw [hC0, size_zeroCircuit (hs_pos lam)]
        · have hC1 : C = ⟨m lam, pointCircuitBit k (s lam)⟩ := by rw [hC_eq, hb]; rfl
          rw [hC1, size_pointCircuitBit k (hs_ge lam)]
      have hwS_le : O.width lam C.1 C.2.size ≤ W_obf x.length := by
        have hp := hpbW (x, r)
        rw [length_encPair, encBits_apply, encUnary_apply, List.length_replicate] at hp
        dsimp only at hp
        rw [hsk_dec, hmsg_dec, hget] at hp
        dsimp only [W_obf]
        exact hp.trans (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) dw))
      let off := outW x.length + r * W_obf x.length
      have hM_bank : off + W_obf x.length ≤ W_tot x.length := by
        have h1 : (r + 1) * W_obf x.length ≤ x.length * W_obf x.length :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h1
        dsimp only [off, W_tot]; omega
      have hM_wS : off + O.width lam C.1 C.2.size ≤ W_tot x.length := by omega
      have hw_le_wS : wObf ≤ O.width lam C.1 C.2.size := by
        rw [← hC_outW]; exact O.outWidth_le lam C.1 C.2.size
      have hqw : r * slotWN + wObf ≤ outW x.length := by
        have h1 : (r + 1) * slotWN ≤ outW x.length := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h1; omega
      have hprod_in : ρ.toDevice (by
          have h1 : r * W_obf x.length ≤ x.length * W_obf x.length :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [W_tot]; omega) =
          productDevice (off := off) hM_wS (zeroDevice (O.width lam C.1 C.2.size))
            (ρ.embedPrefix (by dsimp only [off] at hM_wS ⊢; omega)) :=
        toDevice_eq_productDevice_right le_rfl hM_wS ρ
      rw [hprod_in, ProbOracleComp.runWith_bind,
        runWith_shiftProgram_product (off := off) hM_wS, PMF.bind_map, PMF.bind_bind]
      have hstep_each (p : Unit × DeviceState (O.width lam C.1 C.2.size) Unit Unit) :
          (ProbOracleComp.runWith (qHandler (W_tot x.length))
            (do
              swapBlock (r * slotWN) off (O.outWidth lam C.1 C.2.size)
              pure (r + 1))
            (productDevice (off := off) hM_wS p.2
              (ρ.embedPrefix (by omega : off ≤ W_tot x.length - O.width lam C.1 C.2.size)))).bind
            (fun a => (ProbOracleComp.runWith (qHandler (W_tot x.length))
              (OracleComp.iterate kRem (encStep x) a.1) a.2).map
              (fun q => (deviceToQuantumState q.2).traceSuffix (Nat.le_add_right _ _))) =
          (sampleBitList μP μZ ((msg.drop (r + 1)).take kRem)).map fun os2 =>
            let σ : QuantumState wObf :=
              (deviceToQuantumState p.2).traceSuffix
                (by rw [← hC_outW]; exact O.outWidth_le lam C.1 C.2.size)
            if hlen : (os ++ σ :: os2).length ≤ x.length then
              (packSlots hw_slot (os ++ σ :: os2)).embedPrefix (Nat.mul_le_mul_right _ hlen)
            else QuantumState.zero (outW x.length) := by
        rw [show swapBlock (r * slotWN) off (O.outWidth lam C.1 C.2.size) =
            swapBlock (r * slotWN) off wObf by rw [hC_outW],
          ProbOracleComp.runWith_bind,
          runWith_swapBlock (r * slotWN) off wObf (by omega) (by omega) (Or.inl (by omega)),
          PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
        have hτ_eq : (packSlots hw_slot os).embedPrefix
              (Nat.mul_le_mul_right _ (show os.length ≤ x.length by omega)) =
            ((packSlots hw_slot os).cast (by rw [hos])).embedPrefix
              (Nat.mul_le_mul_right _ (show r ≤ x.length by omega)) := by
          subst hos; rfl
        have hbank := disjoint_bank_swap_spec (q := r * slotWN) (w := wObf) (outW := outW x.length)
          (off := off) (wS := O.width lam C.1 C.2.size) (W_obf := W_obf x.length)
          (M := W_tot x.length) hqw (Nat.le_add_right _ _)
          (by rw [← hC_outW]; exact O.outWidth_le lam C.1 C.2.size) hwS_le hM_bank ρ
          ((packSlots hw_slot os).cast (by rw [hos])) (htrace.trans hτ_eq) hzero p.2
        obtain ⟨hs'_eq, htrace', hzero'⟩ := hbank
        set σ : QuantumState wObf :=
          (deviceToQuantumState p.2).traceSuffix
            (by rw [← hC_outW]; exact O.outWidth_le lam C.1 C.2.size)
        set sw : Fin (W_tot x.length) ≃ Fin (W_tot x.length) :=
          blockSwapEquiv (m := W_tot x.length) (r * slotWN) off wObf (by omega) (by omega)
            (Or.inl (by omega))
        set ρ'raw : QuantumState (off + W_obf x.length) :=
          (deviceToQuantumState (permDevice sw
            (productDevice hM_wS p.2 (ρ.embedPrefix
              (by dsimp only [off] at hM_wS ⊢; omega))))).traceSuffix hM_bank
        have hoff_succ : off + W_obf x.length = outW x.length + (r + 1) * W_obf x.length := by
          dsimp only [off]; ring
        set ρ' : QuantumState (outW x.length + (r + 1) * W_obf x.length) := ρ'raw.cast hoff_succ
        have hs'_cast : permDevice sw
            (productDevice hM_wS p.2 (ρ.embedPrefix (by dsimp only [off] at hM_wS ⊢; omega))) =
            ρ'.toDevice (by omega) := by
          rw [hs'_eq]; dsimp only [ρ']; rw [toDevice_cast]
        have htr_cast : ρ'.traceSuffix (Nat.le_add_right _ _) =
            (packSlots hw_slot (os ++ [σ])).embedPrefix
              (Nat.mul_le_mul_right _ (by simp [hos]; omega)) := by
          have h1 : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (h1 : outW x.length ≤ m₁) (ρ₀ : QuantumState m₁),
              (ρ₀.cast h).traceSuffix (h ▸ h1) = ρ₀.traceSuffix h1 := by
            rintro _ _ rfl _ _; rfl
          have h1' : ρ'.traceSuffix (Nat.le_add_right _ _) =
              ρ'raw.traceSuffix (by omega : outW x.length ≤ off + W_obf x.length) :=
            h1 hoff_succ (by omega) ρ'raw
          rw [h1', htrace', packSlots_snoc hw_slot os σ]
          have hcast_emb : ∀ {n₁ n₂ : ℕ} (heq : n₁ = n₂) (h1 : n₁ ≤ outW x.length)
              (h2 : n₂ ≤ outW x.length) (ρ₀ : QuantumState n₁),
              (ρ₀.cast heq).embedPrefix h2 = ρ₀.embedPrefix h1 := by
            rintro _ _ rfl _ _ _; rfl
          have hle_snoc : os.length * slotWN + slotWN ≤ outW x.length := by
            have h : (os.length + 1) * slotWN ≤ outW x.length :=
              Nat.mul_le_mul_right slotWN (by omega : os.length + 1 ≤ x.length)
            rwa [Nat.succ_mul] at h
          rw [hcast_emb _ hle_snoc]
          subst hos
          rw [QuantumState.cast_rfl, embedPrefix_tensor_embedPrefix hw_slot hle_snoc]
        have hzero_cast : ∀ u v, (∃ j : Fin (outW x.length + (r + 1) * W_obf x.length),
            (r + 1) * slotWN ≤ j.val ∧ j.val < outW x.length ∧ (u j = true ∨ v j = true)) →
            ρ'.density u v = 0 := by
          intro u v ⟨j, hj1, hj2, hjuv⟩
          dsimp only [ρ']; rw [QuantumState.cast_density]
          refine hzero' _ _ ⟨⟨j.val, by omega⟩, by dsimp; rw [Nat.succ_mul] at hj1; omega,
            by dsimp; omega, ?_⟩
          simpa using hjuv
        rw [hs'_cast, ih (r + 1) (by omega) (os ++ [σ]) (by simp [hos]) ρ' htr_cast hzero_cast]
        congr 1; funext os2
        exact (by rintro _ _ rfl; rfl : ∀ L₁ L₂ : List (QuantumState wObf), L₁ = L₂ →
          (if h : L₁.length ≤ x.length then (packSlots hw_slot L₁).embedPrefix
            (Nat.mul_le_mul_right _ h) else QuantumState.zero (outW x.length)) =
          (if h : L₂.length ≤ x.length then (packSlots hw_slot L₂).embedPrefix
            (Nat.mul_le_mul_right _ h) else QuantumState.zero (outW x.length)))
          (os ++ [σ] ++ os2) (os ++ σ :: os2) (by simp [List.append_assoc])
      have hcongr_step :
          ((ProbOracleComp.runWith (qHandler (O.width lam C.1 C.2.size)) (O.program (lam, C))
            (zeroDevice (O.width lam C.1 C.2.size))).bind fun p =>
              (ProbOracleComp.runWith (qHandler (W_tot x.length))
                (do
                  swapBlock (r * slotWN) off (O.outWidth lam C.1 C.2.size)
                  pure (r + 1))
                (productDevice (off := off) hM_wS p.2
                  (ρ.embedPrefix (by dsimp only [off] at hM_wS; omega)))).bind fun a =>
                (ProbOracleComp.runWith (qHandler (W_tot x.length))
                  (OracleComp.iterate kRem (encStep x) a.1) a.2).map
                  (fun q => (deviceToQuantumState q.2).traceSuffix (Nat.le_add_right _ _))) =
          ((ProbOracleComp.runWith (qHandler (O.width lam C.1 C.2.size)) (O.program (lam, C))
            (zeroDevice (O.width lam C.1 C.2.size))).map fun p =>
              (deviceToQuantumState p.2).traceSuffix
                (by rw [← hC_outW]; exact O.outWidth_le lam C.1 C.2.size)).bind fun σ =>
            (sampleBitList μP μZ ((msg.drop (r + 1)).take kRem)).map fun os2 =>
              if hlen : (os ++ σ :: os2).length ≤ x.length then
                (packSlots hw_slot (os ++ σ :: os2)).embedPrefix (Nat.mul_le_mul_right _ hlen)
              else QuantumState.zero (outW x.length) := by
        rw [PMF.bind_map]; congr 1; funext p; exact hstep_each p
      dsimp only [Function.comp_apply]
      dsimp only [encStep] at hcongr_step
      rw [hsk_dec, hmsg_dec] at hcongr_step
      dsimp only at hcongr_step ⊢
      rw [hcongr_step]
      have hdist :
          ((ProbOracleComp.runWith (qHandler (O.width lam C.1 C.2.size)) (O.program (lam, C))
            (zeroDevice _)).map
            fun p => (deviceToQuantumState p.2).traceSuffix
              (by rw [← hC_outW]; exact O.outWidth_le lam C.1 C.2.size)) =
          if msg[r] then μP else μZ := by
        have hraw :
            ((ProbOracleComp.runWith (qHandler (O.width lam C.1 C.2.size)) (O.program (lam, C))
              (zeroDevice _)).map
              fun p => (deviceToQuantumState p.2).traceSuffix
                (by rw [← hC_outW]; exact O.outWidth_le lam C.1 C.2.size)) =
            (O.obfEval lam C).map (QuantumState.cast hC_outW) := by
          rw [QuantumEncObf.obfEval_eq, PMF.map_comp]
          congr 1; funext p; exact (traceSuffix_cast_eq' hC_outW _ _ _).symm
        rw [hraw]
        have hcast : ∀ {C₁ C₂ : BoolCircuit} (_ : C₁ = C₂)
            (hw1 : O.outWidth lam C₁.1 C₁.2.size = wObf)
            (hw2 : O.outWidth lam C₂.1 C₂.2.size = wObf),
            (O.obfEval lam C₁).map (QuantumState.cast hw1) =
              (O.obfEval lam C₂).map (QuantumState.cast hw2) := by
          rintro _ _ rfl _ _; rfl
        cases hb : msg[r]
        · have hC0 : C = ⟨m lam, zeroCircuit (m lam) (s lam)⟩ := by rw [hC_eq, hb]; rfl
          exact hcast hC0 _ _
        · have hC1 : C = ⟨m lam, pointCircuitBit k (s lam)⟩ := by rw [hC_eq, hb]; rfl
          exact hcast hC1 _ _
      rw [hdist, sampleBitList_cons, PMF.map_bind]
      congr 1; funext σ; rw [PMF.map_comp]; rfl
  dsimp only
  rw [QuantumOutputQPT.eval_eq]
  change ((ProbOracleComp.runWith (qHandler (W_tot x.length)) (encProg x)
    (zeroDevice (W_tot x.length))).map _).map _ = _
  dsimp only [encProg]
  rw [hmsg_dec, ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
  have hz_dev : zeroDevice (W_tot x.length) =
      (QuantumState.zero (outW x.length +
        0 * W_obf x.length)).toDevice (by dsimp only [W_tot]; omega) := by
    apply DeviceState.ext
    · ext u v; rw [zeroDevice_density, QuantumState.toDevice_density, QuantumState.embedPrefix_zero]
    · exact Subsingleton.elim _ _
  have htr0 : (QuantumState.zero (outW x.length + 0 * W_obf x.length)).traceSuffix
      (Nat.le_add_right _ _) =
      (packSlots hw_slot ([] : List (QuantumState wObf))).embedPrefix
        (by simp : ([] : List (QuantumState wObf)).length * slotWN ≤ outW x.length) := by
    rw [packSlots_nil]
    have hz : ∀ {n : ℕ} (hn : 0 = n) (h : n ≤ outW x.length),
        ((QuantumState.zero 0).cast hn).embedPrefix h = QuantumState.zero (outW x.length) := by
      rintro n rfl h; exact QuantumState.embedPrefix_zero h
    rw [hz _ _]; ext u v
    rw [QuantumState.traceSuffix_density, partialTraceRight_apply, QuantumState.zero_density,
      QuantumState.zero_density]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pureState_apply, ket_apply]
    rw [Finset.sum_eq_single (fun _ : Fin (outW x.length + 0 * W_obf x.length - outW x.length) =>
        false)]
    · have hiff (y : Fin (outW x.length) → Bool) :
          (QuantumState.splitPrefix
            (Nat.le_add_right (outW x.length) (0 * W_obf x.length))).symm (y, fun _ => false) =
            (fun _ => false) ↔ y = fun _ => false := by
        constructor <;> intro h <;> funext i
        · simpa [QuantumState.splitPrefix_symm_apply, i.isLt] using congrFun h ⟨i.val, by omega⟩
        · simp [QuantumState.splitPrefix_symm_apply, h]
      by_cases hu : u = fun _ => false <;> by_cases hv : v = fun _ => false
      · rw [hu, hv, (hiff (fun _ => false)).mpr rfl]; simp
      · simp [hu, hv, mt (hiff v).mp hv]
      · simp [hu, hv, mt (hiff u).mp hu]
      · simp [hu, hv, mt (hiff u).mp hu]
    · intro z _ hz; exact absurd (funext fun i => absurd i.isLt (by simp)) hz
    · intro h; exact absurd (Finset.mem_univ _) h
  have hzero0 : ∀ u v, (∃ j : Fin (outW x.length + 0 * W_obf x.length),
      0 * slotWN ≤ j.val ∧ j.val < outW x.length ∧ (u j = true ∨ v j = true)) →
      (QuantumState.zero (outW x.length + 0 * W_obf x.length)).density u v = 0 := by
    intro u v ⟨j, _, _, hj⟩
    rw [QuantumState.zero_density, pureState_apply, ket_apply, ket_apply]
    rcases hj with hu | hv
    · have hne : u ≠ fun _ => false := fun h => Bool.noConfusion (hu.symm.trans (congrFun h j))
      simp [hne]
    · have hne : v ≠ fun _ => false := fun h => Bool.noConfusion (hv.symm.trans (congrFun h j))
      simp [hne]
  have hrun := hloop msg.length 0 (by omega) [] rfl
    (QuantumState.zero (outW x.length + 0 * W_obf x.length)) htr0 hzero0
  rw [List.drop_zero, List.take_length] at hrun
  simp only [List.nil_append] at hrun
  rw [hz_dev]
  have hcast_id :
      ((QuantumState.cast (rfl : outW x.length = outW x.length) ∘
        fun p : Unit × DeviceState (W_tot x.length) Unit Unit =>
          (deviceToQuantumState p.2).traceSuffix (Nat.le_add_right _ _)) ∘
        Prod.map (fun _ : ℕ => ()) id) =
      fun p : ℕ × DeviceState (W_tot x.length) Unit Unit =>
        (deviceToQuantumState p.2).traceSuffix (Nat.le_add_right _ _) := by
    funext p; exact QuantumState.cast_rfl _
  rw [hcast_id]
  exact hrun

/-- Build the `QSKEScheme` decryption `QuantumInputQPT` recovering `N` from `q = N * slotW N` and
evaluating `O.eval` on the first `L = N - (2 * sk.length + 1)` packed slots. -/
private theorem exists_qskeDecQPT (O : QuantumEncObf)
    (m s slotW : ℕ → ℕ)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hs_pt : ComputableInPolyTime s encUnary encUnary)
    (hslotW_pt : ComputableInPolyTime slotW encUnary encUnary)
    (hslotW_pos : ∀ n, 1 ≤ slotW n)
    (hslotW_mono : ∀ {a c : ℕ}, a ≤ c → slotW a ≤ slotW c) :
    ∃ dec : QuantumInputQPT,
      ∀ (lam : ℕ) (k : BitString (m lam)) (msgLen : ℕ)
        (os : List (QuantumState (O.outWidth lam (m lam) (s lam))))
        (hos : os.length = msgLen)
        (hw : O.outWidth lam (m lam) (s lam) ≤ slotW (2 * (2 * lam + 1 + m lam) + 1 + msgLen)),
        let sk := encPair encUnary encBits (lam, List.ofFn k)
        let N := 2 * (2 * lam + 1 + m lam) + 1 + msgLen
        dec.eval sk ((packSlots hw os).embedPrefix
          (Nat.mul_le_mul_right _ (show os.length ≤ N by dsimp only [N]; omega))) =
          decSlotList O (List.ofFn k) os := by
  let decSk : Decoder (encPair encUnary encBits) := Decoder.unary.pair Decoder.bits
  let wObf (lam : ℕ) : ℕ := O.outWidth lam (m lam) (s lam)
  have hwObf_pt : ComputableInPolyTime wObf encUnary encUnary :=
    O.polyTime_outWidth.comp (((ComputableInPolyTime.id' (encIn := encUnary)).prod hm_pt).prod
      hs_pt)
  obtain ⟨ce, de, hpbE⟩ := exists_poly_bound O.eval.polyTime_width
  obtain ⟨cw, dw, hpbW⟩ := exists_poly_bound hwObf_pt
  let W_eval (skLen q : ℕ) : ℕ :=
    let wMax := cw * (skLen + 1) ^ dw
    max wMax (ce * (2 * skLen + 1 + wMax + 1) ^ de)
  let W_dec (skLen q : ℕ) : ℕ := q + W_eval skLen q
  have hWeval_pt : ComputableInPolyTime (fun p : ℕ × ℕ => W_eval p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hsk := ComputableInPolyTime.fst encUnary encUnary
    have hwMax := (ComputableInPolyTime.const cw).unary_mul'
      ((ComputableInPolyTime.unary_pow dw).comp (hsk.unary_add' (.const 1)))
    have harg := ((((ComputableInPolyTime.const 2).unary_mul' hsk).unary_add' (.const 1)).unary_add'
      hwMax).unary_add' (.const 1)
    exact ComputableInPolyTime.unary_max.comp
      (hwMax.prod ((ComputableInPolyTime.const ce).unary_mul'
        ((ComputableInPolyTime.unary_pow de).comp harg)))
  have hWdec_pt : ComputableInPolyTime (fun p : ℕ × ℕ => W_dec p.1 p.2)
      (encPair encUnary encUnary) encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).unary_add' hWeval_pt
  -- Find unique `N ≤ q` with `N * slotW N = q`.
  let findNStep (q : ℕ) (st : ℕ × ℕ) : WordOracleComp DeviceOp (ℕ × ℕ) :=
    pure (st.1 + 1, if st.1 * slotW st.1 == q then st.1 else st.2)
  let findNProg (q : ℕ) : WordOracleComp DeviceOp ℕ :=
    Prod.snd <$> OracleComp.iterate (q + 1) (findNStep q) (0, 0)
  let decStep (sk : List Bool) (q slotWN : ℕ) (st : ℕ × List Bool) :
      WordOracleComp DeviceOp (ℕ × List Bool) :=
    let lam := (decSk.decode sk).1
    let k := (decSk.decode sk).2
    let w := wObf lam
    do
      swapBlock (st.1 * slotWN) q w
      let ans ← shiftProgram q (O.eval.width k.length w) (O.eval.program (k, w))
      resetRange q (W_eval sk.length q)
      pure (st.1 + 1, st.2 ++ [ans.headD false])
  let decProg (p : List Bool × ℕ) : WordOracleComp DeviceOp (List Bool) :=
    let sk := p.1
    let q := p.2
    do
      let N ← findNProg q
      let L := N - (2 * sk.length + 1)
      let st ← OracleComp.iterate L (decStep sk q (slotW N)) (0, [])
      pure st.2
  have hfindN_pt : IsOraclePPTOn (Operation := DeviceOp) encUnary encUnary findNProg := by
    let eSt := encPair encUnary encUnary
    have hstep_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encUnary eSt) eSt
        (fun r : ℕ × (ℕ × ℕ) => findNStep r.1 r.2) := by
      have hq := ComputableInPolyTime.fst encUnary eSt
      have hst := ComputableInPolyTime.snd encUnary eSt
      have hi := (ComputableInPolyTime.fst encUnary encUnary).comp hst
      have hacc := (ComputableInPolyTime.snd encUnary encUnary).comp hst
      have hcond := ComputableInPolyTime.beq (hi.unary_mul' (hslotW_pt.comp hi)) hq
      exact ((hi.unary_add' (.const 1)).prod
        (ComputableInPolyTime.ite' hcond hi hacc)).isOraclePPTOn
    have hiter := (IsOraclePPTOn.iterateWith_spec (Operation := DeviceOp)
      (input := encUnary) (stateEncoding := eSt)
      (count := fun q => q + 1) (initial := fun _ => (0, 0))
      (step := findNStep)
      ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)) (.const (0, 0))
      hstep_pt (fun q i st => st.1 = i ∧ st.2 ≤ q) (fun _ => ⟨rfl, Nat.zero_le _⟩)
      (fun q i st hi ⟨h1, h2⟩ next hnext => by
        rw [OracleComp.eq_of_mem_supportWith_pure hnext]
        refine ⟨by omega, ?_⟩
        by_cases heq : st.1 * slotW st.1 = q
        · simp only [heq, beq_self_eq_true, ↓reduceIte]; omega
        · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]; exact h2)
      (((((ComputableInPolyTime.const 2).unary_mul'
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1))).unary_add'
        (.const 1)).unary_add' (ComputableInPolyTime.id' (encIn := encUnary)))).polyBounded
      (fun q i st hi ⟨h1, h2⟩ => by
        simp only [eSt, length_encPair, encUnary_apply, List.length_replicate]; omega)).1
    exact hiter.map (ComputableInPolyTime.snd encUnary encUnary)
  have hfindN_le : ∀ q N, N ∈ OracleComp.support (findNProg q) → N ≤ q := by
    intro q N hN
    dsimp only [findNProg] at hN
    obtain ⟨st, hst, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hN
    have hinv : ∀ k (s : ℕ × ℕ), s ∈ OracleComp.support (OracleComp.iterate k (findNStep q) (0,
      0)) →
        s.1 = k ∧ s.2 ≤ q := by
      intro k
      induction k with
      | zero =>
        intro s hs; rw [OracleComp.iterate_zero] at hs
        rw [OracleComp.eq_of_mem_supportWith_pure hs]; exact ⟨rfl, Nat.zero_le _⟩
      | succ k ih =>
        intro s hs
        rw [OracleComp.iterate_succ, OracleComp.mem_supportWith_bind_iff] at hs
        obtain ⟨prev, hprev, hs⟩ := hs
        obtain ⟨h1, h2⟩ := ih prev hprev
        rw [OracleComp.eq_of_mem_supportWith_pure hs]
        refine ⟨by omega, ?_⟩
        by_cases heq : prev.1 * slotW prev.1 = q
        · simp only [heq, beq_self_eq_true, ↓reduceIte]
          have hpos := hslotW_pos prev.1
          nlinarith
        · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]; exact h2
    exact (hinv (q + 1) st hst).2
  have hdecProg_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encBits
      decProg := by
    let e0 := encPair encBits encUnary
    have hsk0 := ComputableInPolyTime.fst encBits encUnary
    have hq0 := ComputableInPolyTime.snd encBits encUnary
    have h1 := hfindN_pt.preprocess hq0
    let e1 := encPair e0 encUnary
    have h1p := ComputableInPolyTime.fst e0 encUnary
    have hN1 := ComputableInPolyTime.snd e0 encUnary
    have hsk1 := hsk0.comp h1p
    have hq1 := hq0.comp h1p
    let eSt := encPair encUnary encBits
    have hstep_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair e1 eSt) eSt
        (fun r => decStep r.1.1.1 r.1.1.2 (slotW r.1.2) r.2) := by
      have hr1 := ComputableInPolyTime.fst e1 eSt
      have hst := ComputableInPolyTime.snd e1 eSt
      have hidx := (ComputableInPolyTime.fst encUnary encBits).comp hst
      have hacc := (ComputableInPolyTime.snd encUnary encBits).comp hst
      have hskR := hsk1.comp hr1
      have hqR := hq1.comp hr1
      have hslotR := hslotW_pt.comp (hN1.comp hr1)
      have hdecR := decSk.computableInPolyTime.comp hskR
      have hlamR := (ComputableInPolyTime.fst encUnary encBits).comp hdecR
      have hkR := (ComputableInPolyTime.snd encUnary encBits).comp hdecR
      have hwR := hwObf_pt.comp hlamR
      have hs1 := isOraclePPTOn_swapBlock (hidx.unary_mul' hslotR) hqR hwR
      let f1 := encPair (encPair e1 eSt) encUnit
      have hf1p := ComputableInPolyTime.fst (encPair e1 eSt) encUnit
      have hs2 := isOraclePPTOn_shiftProgram O.eval.oraclePPT
        ((hkR.comp hf1p).prod (hwR.comp hf1p)) (hqR.comp hf1p)
        (O.eval.polyTime_width.comp
          ((ComputableInPolyTime.length_bits.comp (hkR.comp hf1p)).prod (hwR.comp hf1p)))
      let f2 := encPair f1 encBits
      have hf2p := ComputableInPolyTime.fst f1 encBits
      have hans := ComputableInPolyTime.snd f1 encBits
      have hs3 := isOraclePPTOn_resetRange (hqR.comp (hf1p.comp hf2p))
        (hWeval_pt.comp ((ComputableInPolyTime.length_bits.comp (hskR.comp (hf1p.comp hf2p))).prod
          (hqR.comp (hf1p.comp hf2p))))
      have hs4 : ComputableInPolyTime
          (fun z : (((((List Bool × ℕ) × ℕ) × (ℕ × List Bool)) × Unit) × List Bool) × Unit =>
            (z.1.1.1.2.1 + 1, z.1.1.1.2.2 ++ [z.1.2.headD false]))
          (encPair f2 encUnit) eSt := by
        have hz1 := ComputableInPolyTime.fst f2 encUnit
        have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
        exact ((hidx.comp (hf1p.comp (hf2p.comp hz1))).unary_add' (.const 1)).prod
          (ComputableInPolyTime.bitsAppend (hacc.comp (hf1p.comp (hf2p.comp hz1)))
            (hsing.comp ((ComputableInPolyTime.headD false).comp (hans.comp hz1))))
      exact hs1.bind_with (hs2.bind_with (hs3.bind_with hs4.isOraclePPTOn))
    have hL1 : ComputableInPolyTime
        (fun r : (List Bool × ℕ) × ℕ => r.2 - (2 * r.1.1.length + 1)) e1 encUnary :=
      hN1.unary_sub' (((ComputableInPolyTime.const 2).unary_mul'
        (ComputableInPolyTime.length_bits.comp hsk1)).unary_add' (.const 1))
    have hiter := (IsOraclePPTOn.iterateWith_spec (Operation := DeviceOp)
      (input := e1) (stateEncoding := eSt)
      (count := fun r => r.2 - (2 * r.1.1.length + 1)) (initial := fun _ => (0, []))
      (step := fun r st => decStep r.1.1 r.1.2 (slotW r.2) st)
      hL1 (.const (0, [])) hstep_pt (fun _ i st => st.1 = i ∧ st.2.length = i)
      (fun _ => ⟨rfl, rfl⟩)
      (fun r i st _ ⟨h1', h2'⟩ next hnext => by
        obtain ⟨_, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        rw [OracleComp.eq_of_mem_supportWith_pure hnext]
        exact ⟨by omega, by simp [h2']⟩)
      ((((ComputableInPolyTime.const 2).unary_mul' hL1).unary_add' (.const 1)).unary_add'
        hL1).polyBounded
      (fun r i st hi ⟨h1', h2'⟩ => by
        simp only [eSt, length_encPair, encUnary_apply, encBits_apply, List.length_replicate]
        omega)).1
    have h2 : IsOraclePPTOn (Operation := DeviceOp) e1 encBits
        (fun r => do
          let st ← OracleComp.iterate (r.2 - (2 * r.1.1.length + 1))
            (decStep r.1.1 r.1.2 (slotW r.2)) (0, [])
          pure st.2) :=
      hiter.bind_with ((ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.snd e1 eSt)).isOraclePPTOn
    exact h1.bind_with h2
  let dec : QuantumInputQPT :=
    { width := W_dec
      program := decProg
      polyTime_width := hWdec_pt
      inWidth_le := fun _ _ => Nat.le_add_right _ _
      oraclePPT := hdecProg_pt }
  refine ⟨dec, fun lam k msgLen os hos hw => ?_⟩
  set sk := encPair encUnary encBits (lam, List.ofFn k)
  set N := 2 * (2 * lam + 1 + m lam) + 1 + msgLen
  set slotWN := slotW N
  set q := N * slotWN
  set M := W_dec sk.length q
  have hdec_sk : decSk.decode sk = (lam, List.ofFn k) := decSk.decode_enc _
  have hsk_len : sk.length = 2 * lam + 1 + m lam := by
    simp [sk, encUnary_apply, encBits_apply]
  have hL_eq : N - (2 * sk.length + 1) = msgLen := by dsimp only [N]; omega
  -- `findNProg q` deterministically returns `N`.
  have hfindN_eq : ∀ {M' : ℕ} (s0 : DeviceState M' Unit Unit),
      ProbOracleComp.runWith (qHandler M') (findNProg q) s0 = PMF.pure (N, s0) := by
    intro M' s0
    have hstrict : ∀ a b, a < b → a * slotW a < b * slotW b := fun a b hab => by
      have h1 := hslotW_mono (Nat.le_of_lt hab)
      have h2 := hslotW_pos b
      nlinarith
    have hinj : ∀ n, n * slotW n = q ↔ n = N := fun n => by
      constructor
      · intro h
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd h (ne_of_lt (hstrict n N hlt))
        · exact absurd h.symm (ne_of_lt (hstrict N n hgt))
      · rintro rfl; rfl
    have hN_le_q : N ≤ q := by
      have h1 := hslotW_pos N; dsimp only [q]; nlinarith
    have hloop_f : ∀ r, ProbOracleComp.runWith (qHandler M')
        (OracleComp.iterate r (findNStep q) (0, 0)) s0 =
        PMF.pure ((r, if N < r then N else 0), s0) := by
      intro r
      induction r with
      | zero => simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
      | succ r ih =>
        rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih, PMF.pure_bind]
        dsimp only [findNStep]
        rw [ProbOracleComp.runWith_pure]
        congr 1; congr 1
        by_cases hNr : N = r
        · subst hNr
          have h1 : N * slotW N == q := beq_iff_eq.mpr rfl
          simp [h1]
        · have h1 : (r * slotW r == q) = false :=
          beq_eq_false_iff_ne.mpr (mt (hinj r).mp (Ne.symm hNr))
          simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : N < r
          · have hlt' : N < r + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ (N < r + 1) := by omega
            simp [hlt, hlt']
    dsimp only [findNProg]
    rw [ProbOracleComp.runWith_map, hloop_f (q + 1), pmf_map_pure]
    simp [Nat.lt_succ_of_le hN_le_q]
  -- Evaluate `decStep` loop on `((zero (idx * slotWN)).tensor (packSlots hw tail)).toDevice _`.
  have hdec_loop : ∀ (l : List (QuantumState (wObf lam))) (idx : ℕ) (acc : List Bool)
      (hfit : idx * slotWN + l.length * slotWN ≤ q),
      (ProbOracleComp.runWith (qHandler M)
        (do
          let st ← OracleComp.iterate l.length (decStep sk q slotWN) (idx, acc)
          pure st.2)
        (((QuantumState.zero (idx * slotWN)).tensor (packSlots hw l)).toDevice
          (by dsimp only [M, W_dec]; omega))).map Prod.fst =
      (decSlotList O (List.ofFn k) l).map (acc ++ ·) := by
    intro l
    induction l with
    | nil =>
      intro idx acc _
      simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, decSlotList_nil]
    | cons σ rest ih =>
      intro idx acc hfit
      have hiter_front : ∀ n (a : ℕ × List Bool),
          OracleComp.iterate (n + 1) (decStep sk q slotWN) a =
            decStep sk q slotWN a >>= OracleComp.iterate n (decStep sk q slotWN) := by
        intro n
        induction n with
        | zero =>
          intro a; rw [OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind]
          exact (bind_pure _).symm
        | succ n ihn =>
          intro a; rw [OracleComp.iterate_succ, ihn a, bind_assoc]; rfl
      have hdo :
          (do
            let st ← OracleComp.iterate (σ :: rest).length (decStep sk q slotWN) (idx, acc)
            pure st.2) =
          (decStep sk q slotWN (idx, acc) >>= fun a => do
            let st ← OracleComp.iterate rest.length (decStep sk q slotWN) a
            pure st.2) := by
        rw [List.length_cons, hiter_front rest.length, bind_assoc]
      rw [hdo]
      dsimp only [decStep]
      rw [hdec_sk]
      simp only [bind_assoc, pure_bind]
      have hw_le_wMax : wObf lam ≤ cw * (sk.length + 1) ^ dw := by
        have hp := hpbW lam; simp only [encUnary_apply, List.length_replicate] at hp
        exact hp.trans (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) dw))
      have heval_le : O.eval.width (List.ofFn k).length (wObf lam) ≤ W_eval sk.length q := by
        have hp := hpbE ((List.ofFn k).length, wObf lam)
        simp only [length_encPair, encUnary_apply, List.length_replicate] at hp
        have hklen : (List.ofFn k).length ≤ sk.length := by simp [hsk_len]
        have h1 := hp.trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left
          (show 2 * (List.ofFn k).length + 1 + wObf lam + 1 ≤
            2 * sk.length + 1 + cw * (sk.length + 1) ^ dw + 1 by omega) de))
        dsimp only [W_eval]; omega
      have hM_sub : M - q = W_eval sk.length q := by dsimp only [M, W_dec]; omega
      have hpack_cast :
          (((QuantumState.zero (idx * slotWN)).tensor (packSlots hw (σ :: rest))).toDevice
            (le_trans hfit (Nat.le_add_right q (W_eval sk.length q)))) =
          (((QuantumState.zero (idx * slotWN)).tensor
            ((σ.embedPrefix hw).tensor (packSlots hw rest))).toDevice
            (by
              rw [List.length_cons, Nat.succ_mul] at hfit
              exact le_trans (by omega) (Nat.le_add_right q (W_eval sk.length q)))) := by
        rw [packSlots_cons, toDevice_tensor_cast_right (by rw [List.length_cons, Nat.succ_mul,
          Nat.add_comm])]
      have hrun := runWith_swap_eval_reset_bind (off_slot := idx * slotWN) (w := wObf lam)
        (slotW := slotWN) (q_tail := rest.length * slotWN) (q := q) (M := M)
        O.eval (List.ofFn k) hw
        (by rw [List.length_cons, Nat.succ_mul] at hfit; omega)
        (by dsimp only [M, W_dec]; omega)
        (fun ans => do
          let st ← OracleComp.iterate rest.length (decStep sk q slotWN)
            (idx + 1, acc ++ [ans.headD false])
          pure st.2)
        σ (packSlots hw rest)
      rw [hM_sub] at hrun
      dsimp only [decStep] at hrun
      rw [hdec_sk] at hrun
      rw [hpack_cast, hrun, decSlotList_cons, QuantumEncObf.evalBit_eq, QuantumInputQPT.evalBit_eq,
        PMF.map_bind, PMF.bind_map]
      congr 1; funext ans
      dsimp only [Function.comp_apply]
      have hzero_cast :
          (((QuantumState.zero (idx * slotWN + slotWN)).tensor (packSlots hw rest)).toDevice (m :=
            M)
            (by
              rw [List.length_cons, Nat.succ_mul] at hfit
              have hq1 : idx * slotWN + slotWN + rest.length * slotWN ≤ q := by nlinarith
              exact le_trans hq1 (Nat.le_add_right q (W_eval sk.length q)))) =
          (((QuantumState.zero ((idx + 1) * slotWN)).tensor (packSlots hw rest)).toDevice (m := M)
            (by
              rw [List.length_cons, Nat.succ_mul] at hfit
              have hq1 : (idx + 1) * slotWN + rest.length * slotWN ≤ q := by nlinarith
              exact le_trans hq1 (Nat.le_add_right q (W_eval sk.length q)))) := by
        have heq : idx * slotWN + slotWN = (idx + 1) * slotWN := by ring
        have hz : ∀ {a b : ℕ} (h : a = b), (QuantumState.zero a).cast h = QuantumState.zero b := by
          rintro _ _ rfl; exact QuantumState.cast_rfl _
        rw [← toDevice_cast_tensor heq, hz heq]
      have hih := ih (idx + 1) (acc ++ [ans.headD false])
        (by rw [List.length_cons, Nat.succ_mul] at hfit; nlinarith)
      dsimp only [decStep] at hih
      rw [hdec_sk] at hih
      rw [hzero_cast, hih, PMF.map_comp]
      congr 1; funext bs
      simp [List.append_assoc]
  dsimp only [sk, N]
  rw [QuantumInputQPT.eval_eq]
  change (ProbOracleComp.runWith (qHandler M) (decProg (sk, q))
    (((packSlots hw os).embedPrefix _).toDevice _)).map Prod.fst = _
  dsimp only [decProg]
  rw [ProbOracleComp.runWith_bind, hfindN_eq, PMF.pure_bind]
  rw [show (do
        let st ← OracleComp.iterate (N - (2 * sk.length + 1)) (decStep sk q (slotW N)) (0, [])
        pure st.2 : WordOracleComp DeviceOp (List Bool)) =
      (do
        let st ← OracleComp.iterate os.length (decStep sk q slotWN) (0, [])
        pure st.2) by rw [hL_eq, hos]]
  have hdev0 :
      ((packSlots hw os).embedPrefix (Nat.mul_le_mul_right _ (by dsimp only [N]; omega))).toDevice
        (Nat.le_add_right q (W_eval sk.length q)) =
      ((QuantumState.zero (0 * slotWN)).tensor (packSlots hw os)).toDevice
        (by
          have h1 : os.length * slotWN ≤ q := Nat.mul_le_mul_right _ (by omega)
          exact le_trans (by simp only [zero_mul, zero_add]; exact h1)
            (Nat.le_add_right q (W_eval sk.length q))) := by
    conv_lhs => rw [toDevice_embedPrefix, ← zero_tensor_cast (packSlots hw os), toDevice_cast]
    have h0 : 0 * slotWN = 0 := Nat.zero_mul slotWN
    have hz : ∀ {a b : ℕ} (h : a = b), (QuantumState.zero a).cast h = QuantumState.zero b := by
      rintro _ _ rfl; exact QuantumState.cast_rfl _
    rw [← toDevice_cast_tensor h0.symm, hz h0.symm]
  rw [hdev0, hdec_loop os 0 [] (by
    have h1 : os.length * slotWN ≤ q := Nat.mul_le_mul_right _ (by dsimp only [N]; omega)
    omega)]
  rw [show (fun x : List Bool => [] ++ x) = id from funext fun _ => rfl, PMF.map_id]

/-! ### Main Theorems (`thm:QQQ_QSKE` and `cor:QQQ_OWSG_EFI`) -/

/-- **Theorem `thm:QQQ_QSKE`** (`implication.tex:12-84`): assuming `NP ⊈ i.o.BQP` and the
existence of `(Q, Q, Q)`-iO for classical circuits, there exists an adaptive IND-CPA secure quantum
symmetric-key encryption scheme (`QSKE`). -/
theorem thm_QQQ_QSKE {O : QuantumEncObf} (hO : O.IsIO)
    (hNP : ¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) :
    Nonempty QSKE := by
  classical
  obtain ⟨m, s, hm_pt, hs_pt, hs_ge, hmain⟩ := thm_main_quantum hO hNP
  have hm_pb : PolynomiallyBounded m := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hm_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  have hs_pb : PolynomiallyBounded s := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hs_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  have hs_pos (lam : ℕ) : 1 ≤ s lam := by
    have h1 : 1 ≤ sMin (m lam) := by
      by_contra h
      have h0 : sMin (m lam) = 0 := by omega
      set c := pointCircuit (List.replicate (m lam) false) (sMin (m lam))
      have hsz : c.size = 0 := by rw [size_pointCircuit (by simp [h0]), h0]
      have hev : c.eval Boolean.interpretation (fun _ => false) 0 = true := by
        rw [eval_pointCircuit]; simp
      cases hwire : c.outputs 0 with
      | input i =>
        have hfalse : c.eval Boolean.interpretation (fun _ => false) 0 = false := by
          simp [Circuits.Circuit.eval, Program.trace_input, hwire]
        exact Bool.noConfusion (hev.symm.trans hfalse)
      | gate j => exact absurd j.isLt (by omega)
    exact le_trans h1 (hs_ge lam)
  -- Uniform monotone slot width `slotW n ≥ max 1 (O.outWidth lam (m lam) (s lam))` for `lam ≤ n`.
  have hwObf_pt : ComputableInPolyTime (fun lam => O.outWidth lam (m lam) (s lam))
      encUnary encUnary :=
    O.polyTime_outWidth.comp (((ComputableInPolyTime.id' (encIn := encUnary)).prod hm_pt).prod
      hs_pt)
  obtain ⟨co, do_, hpbO⟩ := exists_poly_bound hwObf_pt
  let slotW (n : ℕ) : ℕ := co * (n + 1) ^ do_ + 1
  have hslotW_pt : ComputableInPolyTime slotW encUnary encUnary :=
    ((ComputableInPolyTime.const co).unary_mul'
      ((ComputableInPolyTime.unary_pow do_).comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))).unary_add'
      (.const 1)
  have hslotW_pos (n : ℕ) : 1 ≤ slotW n := by dsimp only [slotW]; omega
  have hslotW_mono : ∀ {a c : ℕ}, a ≤ c → slotW a ≤ slotW c := fun h =>
    Nat.add_le_add_right (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (by omega) do_)) 1
  have hwObf_le_slotW (lam n : ℕ) (hln : lam ≤ n) :
      O.outWidth lam (m lam) (s lam) ≤ slotW n := by
    have hp := hpbO lam; simp only [encUnary_apply, List.length_replicate] at hp
    have h1 := hp.trans (Nat.mul_le_mul_left co (Nat.pow_le_pow_left
      (show lam + 1 ≤ n + 1 by omega) do_))
    dsimp only [slotW]; omega
  -- Key generation `gen(1^lam) → encPair encUnary encBits (lam, k)`.
  let genProg (x : List Bool) : ProbComp (List Bool) :=
    (fun k => encPair encUnary encBits (x.length, k)) <$> BitString.sampleList (m x.length)
  have hgen_ppt : IsPPTOn encBits encBits genProg := by
    have hlam := ComputableInPolyTime.length_bits
    have h1 := (hm_pt.comp hlam).sampleList
    have h2 : ComputableInPolyTime (fun p : List Bool × List Bool =>
        encPair encUnary encBits (p.1.length, p.2)) (encPair encBits encBits) encBits :=
      ComputableInPolyTime.encoding_comp
        ((hlam.comp (ComputableInPolyTime.fst encBits encBits)).prod
          (ComputableInPolyTime.snd encBits encBits))
    exact h1.map_with h2
  let gen := ClassicalQPT.ofProbComp genProg hgen_ppt
  have hgen_eval (lam : ℕ) :
      gen.eval (encUnary lam) =
        (PMF.uniformOfFintype (BitString (m lam))).map
          fun k => encPair encUnary encBits (lam, List.ofFn k) := by
    rw [ClassicalQPT.eval_ofProbComp]
    dsimp only [genProg]
    rw [ProbComp.eval_map, encUnary_apply, List.length_replicate, BitString.eval_sampleList,
      BitString.uniformList, PMF.map_comp]
    rfl
  obtain ⟨enc, henc_outW, henc⟩ := exists_qskeEncQPT O m s slotW hm_pt hs_pt hslotW_pt hs_ge
    hs_pos hwObf_le_slotW
  obtain ⟨dec, hdec⟩ := exists_qskeDecQPT O m s slotW hm_pt hs_pt hslotW_pt hslotW_pos hslotW_mono
  let S : QSKEScheme := { gen := gen, enc := enc, dec := dec }
  -- Step 1: Correctness `S.IsCorrect`.
  have hS_corr : S.IsCorrect := by
    intro msg hmsg_pb
    let errBit (lam : ℕ) (k : BitString (m lam)) (b : Bool) : ℝ :=
      (((O.obfEval lam (if b then ⟨m lam, pointCircuitBit k (s lam)⟩
          else ⟨m lam, zeroCircuit (m lam) (s lam)⟩)).bind fun ρ =>
        (O.evalBit (List.ofFn k) ρ).map fun b' => decide (b' ≠ b)) true).toReal
    have hex1 (lam : ℕ) : ∃ k1 : BitString (m lam),
        ∀ k : BitString (m lam), errBit lam k true ≤ errBit lam k1 true :=
      Finset.exists_max_image Finset.univ (fun k => errBit lam k true) Finset.univ_nonempty |>
        fun ⟨k1, _, hk1⟩ => ⟨k1, fun k => hk1 k (Finset.mem_univ k)⟩
    have hex0 (lam : ℕ) : ∃ k0 : BitString (m lam),
        ∀ k : BitString (m lam), errBit lam k false ≤ errBit lam k0 false :=
      Finset.exists_max_image Finset.univ (fun k => errBit lam k false) Finset.univ_nonempty |>
        fun ⟨k0, _, hk0⟩ => ⟨k0, fun k => hk0 k (Finset.mem_univ k)⟩
    let k1 (lam : ℕ) : BitString (m lam) := (hex1 lam).choose
    let k0 (lam : ℕ) : BitString (m lam) := (hex0 lam).choose
    have hk1_max (lam : ℕ) (k : BitString (m lam)) : errBit lam k true ≤ errBit lam (k1 lam) true :=
      (hex1 lam).choose_spec k
    have hk0_max (lam : ℕ) (k : BitString (m lam)) : errBit lam k false ≤
      errBit lam (k0 lam) false :=
      (hex0 lam).choose_spec k
    obtain ⟨cm, dm, hmsg_le⟩ := polynomiallyBounded_iff_le.mp hmsg_pb
    rw [negligible_iff_coe]
    intro deg
    let pBig : Polynomial ℕ :=
      Polynomial.C (4 * (cm + 1)) * (Polynomial.X + Polynomial.C 1) ^ (dm + deg + 1)
    obtain ⟨N1, hN1⟩ := single_eval_err_le_of_isCorrect_quantum hO.1 m
      (fun lam => pointCircuitBit (k1 lam) (s lam)) hm_pb
      (by simpa only [fun lam => size_pointCircuitBit (k1 lam) (hs_ge lam)] using hs_pb) pBig
    obtain ⟨N0, hN0⟩ := single_eval_err_le_of_isCorrect_quantum hO.1 m
      (fun lam => zeroCircuit (m lam) (s lam)) hm_pb
      (by simpa only [fun lam => size_zeroCircuit (hs_pos lam)] using hs_pb) pBig
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      (Filter.Eventually.of_forall fun _ => by positivity) ?_
    rw [Filter.eventually_atTop]
    refine ⟨max 1 (max N1 N0), fun lam hlam => ?_⟩
    have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
    have hlamN1 : N1 ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlam
    have hlamN0 : N0 ≤ lam := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlam
    have herr1 : errBit lam (k1 lam) true ≤ 2 / (((pBig.eval lam : ℕ) : ℝ) + 1) := by
      have h := hN1 lam hlamN1 (k1 lam)
      dsimp only [errBit]; rw [ite_eq_left rfl]
      simpa only [eval_pointCircuitBit, decide_true] using h
    have herr0 : errBit lam (k0 lam) false ≤ 2 / (((pBig.eval lam : ℕ) : ℝ) + 1) := by
      have h := hN0 lam hlamN0 (k0 lam)
      dsimp only [errBit]; rw [ite_eq_right Bool.false_ne_true]
      simpa only [eval_zeroCircuit] using h
    have herr_all (k : BitString (m lam)) (b : Bool) :
        errBit lam k b ≤ 2 / (((pBig.eval lam : ℕ) : ℝ) + 1) := by
      cases b
      · exact (hk0_max lam k).trans herr0
      · exact (hk1_max lam k).trans herr1
    have hcast_eval_dec : ∀ (sk : List Bool) {q₁ q₂ : ℕ} (hq : q₁ = q₂) (ρ : QuantumState q₁),
        dec.eval sk (ρ.cast hq) = dec.eval sk ρ := by
      intro sk q₁ q₂ hq ρ; subst hq; rfl
    have hcast_eval_O : ∀ (x : List Bool) {q₁ q₂ : ℕ} (hq : q₁ = q₂) (ρ : QuantumState q₁),
        O.evalBit x (ρ.cast hq) = O.evalBit x ρ := by
      intro x q₁ q₂ hq ρ; subst hq; rfl
    have hper_k (k : BitString (m lam)) :
        (((S.enc.eval (encPair encBits encBits (encPair encUnary encBits (lam, List.ofFn k),
            msg lam))).bind fun ct =>
          (S.dec.eval (encPair encUnary encBits (lam, List.ofFn k)) ct).map fun msg' =>
            decide (msg' ≠ msg lam)) true).toReal ≤
        ((msg lam).length : ℝ) * (2 / (((pBig.eval lam : ℕ) : ℝ) + 1)) := by
      set sk := encPair encUnary encBits (lam, List.ofFn k)
      set x := encPair encBits encBits (sk, msg lam)
      set wObf := O.outWidth lam (m lam) (s lam)
      set μP : PMF (QuantumState wObf) :=
        (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).map
          (QuantumState.cast (by rw [size_pointCircuitBit k (hs_ge lam)]))
      set μZ : PMF (QuantumState wObf) :=
        (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).map
          (QuantumState.cast (by rw [size_zeroCircuit (hs_pos lam)]))
      have henc_k := henc lam k (msg lam)
      have hxlen_eq : x.length = 2 * sk.length + 1 + (msg lam).length := by
        simp [x, encBits_apply]
      have hsklen_eq : sk.length = 2 * lam + 1 + m lam := by
        simp [sk, encUnary_apply, encBits_apply]
      have hbind_eq :
          ((enc.eval x).bind fun ct => (dec.eval sk ct).map fun msg' => decide (msg' ≠ msg lam)) =
          ((sampleBitList μP μZ (msg lam)).bind fun os =>
            (decSlotList O (List.ofFn k) os).map fun msg' => decide (msg' ≠ msg lam)) := by
        have h1 : ((enc.eval x).bind fun ct =>
            (dec.eval sk ct).map fun msg' => decide (msg' ≠ msg lam)) =
            (((enc.eval x).map (QuantumState.cast (henc_outW x.length))).bind fun ct =>
              (dec.eval sk ct).map fun msg' => decide (msg' ≠ msg lam)) := by
          rw [PMF.bind_map]; congr 1; funext ct
          dsimp only [Function.comp_apply]; rw [hcast_eval_dec]
        rw [h1, henc_k, PMF.bind_map]
        refine pmf_bind_congr_support _ _ _ fun os hos => ?_
        have hos_len : os.length = (msg lam).length := length_of_mem_support_sampleBitList hos
        have hos_le : os.length ≤ x.length := by omega
        dsimp only [Function.comp_apply]
        rw [dite_eq_left hos_le]
        have hdec_k := hdec lam k (msg lam).length os hos_len
          (hwObf_le_slotW lam (2 * (2 * lam + 1 + m lam) + 1 + (msg lam).length) (by omega))
        have hxN : x.length = 2 * (2 * lam + 1 + m lam) + 1 + (msg lam).length := by omega
        rw [← hcast_eval_dec sk (by rw [hxN]), embedPrefix_packSlots_cast hxN os
          (hwObf_le_slotW lam x.length (by omega))
          (hwObf_le_slotW lam (2 * (2 * lam + 1 + m lam) + 1 + (msg lam).length) (by omega))
          hos_le (by omega)]
        exact congrArg (PMF.map fun msg' => decide (msg' ≠ msg lam)) hdec_k
      change (((enc.eval x).bind _) true).toReal ≤ _
      rw [hbind_eq]
      have hub := decSlotList_err_le O μP μZ (List.ofFn k) (msg lam)
      refine hub.trans ?_
      calc ∑ i : Fin (msg lam).length, _
          ≤ ∑ _i : Fin (msg lam).length, (2 / (((pBig.eval lam : ℕ) : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h := herr_all k (msg lam)[i]
            cases hb : (msg lam)[i]
            · simp only [Bool.false_eq_true, ↓reduceIte, μZ, PMF.bind_map, Function.comp_def,
                hcast_eval_O]
              simp only [errBit, hb] at h
              exact h
            · simp only [↓reduceIte, μP, PMF.bind_map, Function.comp_def, hcast_eval_O]
              simp only [errBit, hb] at h
              exact h
        _ = ((msg lam).length : ℝ) * (2 / (((pBig.eval lam : ℕ) : ℝ) + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hbound_R : ((msg lam).length : ℝ) * (2 / (((pBig.eval lam : ℕ) : ℝ) + 1)) ≤
        1 / ((lam : ℝ) ^ (deg + 1)) := by
      have hml : (msg lam).length ≤ cm * (lam + 1) ^ dm := hmsg_le lam
      have hp_val : pBig.eval lam = 4 * (cm + 1) * (lam + 1) ^ (dm + deg + 1) := by
        simp [pBig, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X]
      have hpow_le : (lam : ℝ) ^ (deg + 1) ≤ ((lam + 1 : ℕ) : ℝ) ^ (deg + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) (deg + 1)
      have hml_R : ((msg lam).length : ℝ) ≤ (cm : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ dm := by
        exact_mod_cast hml
      have hdenom_pos : (0 : ℝ) < ((pBig.eval lam : ℕ) : ℝ) + 1 := by positivity
      have hlam_pos : (0 : ℝ) < (lam : ℝ) ^ (deg + 1) := by
        have : (0 : ℝ) < lam := by exact_mod_cast (show 0 < lam by omega)
        positivity
      rw [mul_div_assoc', div_le_div_iff₀ hdenom_pos hlam_pos, one_mul, hp_val]
      have hpow_split : ((lam + 1 : ℕ) : ℝ) ^ (dm + deg + 1) =
          ((lam + 1 : ℕ) : ℝ) ^ dm * ((lam + 1 : ℕ) : ℝ) ^ (deg + 1) := by
        rw [show dm + deg + 1 = dm + (deg + 1) by omega, pow_add]
      have h1 : ((msg lam).length : ℝ) * 2 * (lam : ℝ) ^ (deg + 1) ≤
          (2 * (cm : ℝ)) * (((lam + 1 : ℕ) : ℝ) ^ dm * ((lam + 1 : ℕ) : ℝ) ^ (deg + 1)) := by
        calc ((msg lam).length : ℝ) * 2 * (lam : ℝ) ^ (deg + 1)
            ≤ ((cm : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ dm) * 2 * ((lam + 1 : ℕ) : ℝ) ^ (deg + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hml_R (by norm_num)) hpow_le
                (by positivity) (by positivity)
          _ = (2 * (cm : ℝ)) * (((lam + 1 : ℕ) : ℝ) ^ dm * ((lam + 1 : ℕ) : ℝ) ^ (deg + 1)) := by
              ring
      have hnn : (0 : ℝ) ≤ ((lam + 1 : ℕ) : ℝ) ^ dm * ((lam + 1 : ℕ) : ℝ) ^ (deg + 1) := by
        positivity
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
        hpow_split]
      nlinarith
    have hall_enn :
        (((S.gen.eval (encUnary lam)).bind fun sk =>
          (S.enc.eval (encPair encBits encBits (sk, msg lam))).bind fun ct =>
            (S.dec.eval sk ct).map fun msg' => decide (msg' ≠ msg lam)) true) ≤
          ENNReal.ofReal (1 / ((lam : ℝ) ^ (deg + 1))) := by
      change (((gen.eval (encUnary lam)).bind _) true) ≤ _
      rw [hgen_eval lam, PMF.bind_map, PMF.bind_apply]
      calc ∑' k, (PMF.uniformOfFintype (BitString (m lam))) k * _
          ≤ ∑' k, (PMF.uniformOfFintype (BitString (m lam))) k *
              ENNReal.ofReal (1 / ((lam : ℝ) ^ (deg + 1))) := by
            refine tsum_le_tsum fun k => mul_le_mul_of_nonneg_left ?_ zero_le
            rw [ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)]
            exact (hper_k k).trans hbound_R
        _ = ENNReal.ofReal (1 / ((lam : ℝ) ^ (deg + 1))) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have htoR : ∀ a : ENNReal, (a.toNNReal : ℝ) = a.toReal := fun _ => rfl
    have hle_deg1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hall_enn
    dsimp only [Function.comp_apply]
    rw [htoR]
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (show 0 < lam by omega)
    calc (lam : ℝ) ^ deg * _
        ≤ (lam : ℝ) ^ deg * (1 / ((lam : ℝ) ^ (deg + 1))) :=
          mul_le_mul_of_nonneg_left hle_deg1 (by positivity)
      _ = (lam : ℝ)⁻¹ := by rw [pow_succ]; field_simp
  -- Step 2: Adaptive IND-CPA security `S.IsIndCpaSecure`.
  have hS_ind : S.IsIndCpaSecure := by
    intro A hA
    obtain ⟨pMsg, pCls, pQ, hres⟩ := hA
    obtain ⟨cq1, dq1, hq1_le⟩ := exists_poly_bound A.polyTime_q₁
    obtain ⟨cq2, dq2, hq2_le⟩ := exists_poly_bound A.polyTime_q₂
    let pQ1 : Polynomial ℕ := Polynomial.C cq1 * (Polynomial.X + Polynomial.C 1) ^ dq1
    let pQ2 : Polynomial ℕ := Polynomial.C cq2 * (Polynomial.X + Polynomial.C 1) ^ dq2
    let ℓ : Polynomial ℕ := (pQ1 + Polynomial.C 1 + pQ2) * pMsg
    have hℓ_ge (lam : ℕ) : (A.q₁ lam + 1 + A.q₂ lam) * pMsg.eval lam ≤ ℓ.eval lam := by
      have h1 : A.q₁ lam ≤ pQ1.eval lam := by
        simpa [pQ1, encUnary_apply, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X] using hq1_le lam
      have h2 : A.q₂ lam ≤ pQ2.eval lam := by
        simpa [pQ2, encUnary_apply, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X] using hq2_le lam
      simp only [ℓ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨B_t, hB_t⟩ := exists_qskeSimulator O m s slotW hm_pt hs_pt hslotW_pt hs_pos
      hslotW_mono hwObf_le_slotW A pMsg pCls pQ hres ℓ hℓ_ge true
    obtain ⟨B_f, hB_f⟩ := exists_qskeSimulator O m s slotW hm_pt hs_pt hslotW_pt hs_pos
      hslotW_mono hwObf_le_slotW A pMsg pCls pQ hres ℓ hℓ_ge false
    have hcast_iid_eval : ∀ (B : QuantumInputQPT) (lam : ℕ) {w₁ w₂ : ℕ} (hw : w₁ = w₂)
        (μ : PMF (QuantumState w₁)),
        ((PMF.iid (μ.map (QuantumState.cast hw)) (ℓ.eval lam)).bind fun f =>
          B.evalBit (encUnary lam) (QuantumState.tensorTuple f)) =
        ((PMF.iid μ (ℓ.eval lam)).bind fun f =>
          B.evalBit (encUnary lam) (QuantumState.tensorTuple f)) := by
      intro B lam w₁ w₂ hw μ
      subst hw
      have hid : QuantumState.cast (rfl : w₁ = w₁) = id := funext fun ρ => QuantumState.cast_rfl ρ
      rw [hid, PMF.map_id]
    have hsigma_eq : ∀ {q₁ q₂ : ℕ} (h : q₁ = q₂) (ρ : QuantumState q₁),
        (⟨q₂, ρ.cast h⟩ : (q : ℕ) × QuantumState q) = ⟨q₁, ρ⟩ := by
      intro q₁ q₂ h ρ; subst h; rfl
    have hreal_eq (b : Bool) (lam : ℕ) :
        ((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
          (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩) (ℓ.eval lam)).bind fun f =>
            (if b then B_t else B_f).evalBit (encUnary lam) (QuantumState.tensorTuple f)) =
        S.indCpaGame A lam b := by
      dsimp only [QSKEScheme.indCpaGame_eq, S]
      rw [hgen_eval lam, PMF.bind_map]
      congr 1; funext k
      set sk := encPair encUnary encBits (lam, List.ofFn k)
      have hsk_len : sk.length = 2 * lam + 1 + m lam := by
        simp [sk, encUnary_apply, encBits_apply]
      set μP : PMF (QuantumState (O.outWidth lam (m lam) (s lam))) :=
        (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).map
          (QuantumState.cast (by rw [size_pointCircuitBit k (hs_ge lam)]))
      set μZ : PMF (QuantumState (O.outWidth lam (m lam) (s lam))) :=
        (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).map
          (QuantumState.cast (by rw [size_zeroCircuit (hs_pos lam)]))
      rw [← hcast_iid_eval (if b then B_t else B_f) lam
        (by rw [size_pointCircuitBit k (hs_ge lam)])
        (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)]
      have hsim' :
          ((PMF.iid μP (ℓ.eval lam)).bind fun f =>
            (if b then B_t else B_f).evalBit (encUnary lam) (QuantumState.tensorTuple f)) =
          (let ctN (msgLen : ℕ) : ℕ := 2 * (2 * lam + 1 + m lam) + 1 + msgLen
           let encSim (msg : List Bool) :
               PMF (QuantumState (ctN msg.length * slotW (ctN msg.length))) :=
             (sampleBitList μP μZ msg).map fun os =>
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
               else PMF.pure false) := by
        cases b
        · simpa only [Bool.false_eq_true, ↓reduceIte] using hB_f lam μP
        · simpa only [↓reduceIte] using hB_t lam μP
      rw [hsim']
      -- Show `enc.eval (sk, msg)` matches `encSim msg` up to `enc.outWidth` cast.
      have henc_match (msg : List Bool) :
          (enc.eval (encPair encBits encBits (sk, msg))).map
            (fun ct => (⟨_, ct⟩ : (q : ℕ) × QuantumState q)) =
          ((sampleBitList μP μZ msg).map fun os =>
            if hlen : os.length ≤ 2 * (2 * lam + 1 + m lam) + 1 + msg.length then
              (packSlots (hwObf_le_slotW lam (2 * (2 * lam + 1 + m lam) + 1 + msg.length)
                (by omega)) os).embedPrefix (Nat.mul_le_mul_right _ hlen)
            else QuantumState.zero _).map
            (fun ct => (⟨_, ct⟩ : (q : ℕ) × QuantumState q)) := by
        have hlen_x : (encPair encBits encBits (sk, msg)).length =
            2 * (2 * lam + 1 + m lam) + 1 + msg.length := by
          simp [encBits_apply, hsk_len]
        have hcast_eq := henc lam k msg
        have h1 : (enc.eval (encPair encBits encBits (sk, msg))).map
            (fun ct => (⟨_, ct⟩ : (q : ℕ) × QuantumState q)) =
            ((enc.eval (encPair encBits encBits (sk, msg))).map
              (QuantumState.cast (by rw [henc_outW, hlen_x]))).map
              (fun ct => (⟨_, ct⟩ : (q : ℕ) × QuantumState q)) := by
          rw [PMF.map_comp]; congr 1; funext ct; exact (hsigma_eq _ ct).symm
        rw [h1]
        have h2 : (enc.eval (encPair encBits encBits (sk, msg))).map
            (QuantumState.cast (by rw [henc_outW, hlen_x])) =
            ((sampleBitList μP μZ msg).map fun os =>
              if hlen : os.length ≤ 2 * (2 * lam + 1 + m lam) + 1 + msg.length then
                (packSlots (hwObf_le_slotW lam (2 * (2 * lam + 1 + m lam) + 1 + msg.length)
                  (by omega)) os).embedPrefix (Nat.mul_le_mul_right _ hlen)
              else QuantumState.zero _) := by
          have h3 := congrArg (PMF.map (QuantumState.cast (by rw [hlen_x]))) hcast_eq
          simp only [PMF.map_comp] at h3
          have hL : (QuantumState.cast (by rw [hlen_x]) ∘
              QuantumState.cast (henc_outW (encPair encBits encBits (sk, msg)).length)) =
              QuantumState.cast (by rw [henc_outW, hlen_x]) := by
            funext ρ; exact quantumState_cast_cast _ _ ρ
          rw [hL] at h3
          rw [h3]
          refine pmf_map_congr_support _ _ _ fun os hos => ?_
          dsimp only [Function.comp_apply]
          have hos_len : os.length = msg.length := length_of_mem_support_sampleBitList hos
          have hle1 : os.length ≤ (encPair encBits encBits (sk, msg)).length := by omega
          have hle2 : os.length ≤ 2 * (2 * lam + 1 + m lam) + 1 + msg.length := by omega
          rw [dite_eq_left hle1, dite_eq_left hle2]
          exact embedPrefix_packSlots_cast hlen_x os _ _ hle1 hle2
        rw [h2]
      have htensor_sigma : ∀ {qA : ℕ} (ρA : QuantumState qA) (msg : List Bool),
          (enc.eval (encPair encBits encBits (sk, msg))).map
            (fun ct => (⟨_, ρA.tensor ct⟩ : (q : ℕ) × QuantumState q)) =
          ((sampleBitList μP μZ msg).map fun os =>
            if hlen : os.length ≤ 2 * (2 * lam + 1 + m lam) + 1 + msg.length then
              (packSlots (hwObf_le_slotW lam (2 * (2 * lam + 1 + m lam) + 1 + msg.length)
                (by omega)) os).embedPrefix (Nat.mul_le_mul_right _ hlen)
            else QuantumState.zero _).map
            (fun ct => (⟨_, ρA.tensor ct⟩ : (q : ℕ) × QuantumState q)) := by
        intro qA ρA msg
        have h := congrArg
          (PMF.map fun p : (q : ℕ) × QuantumState q =>
            (⟨qA + p.1, ρA.tensor p.2⟩ : (q : ℕ) × QuantumState q))
          (henc_match msg)
        simpa only [PMF.map_comp, Function.comp_def] using h
      have hstep_eq :
          (fun st : List Bool × (q : ℕ) × QuantumState q =>
            (A.queryStep.eval st.1 st.2.2).bind fun ⟨out, ρ'⟩ =>
              (((sampleBitList μP μZ (unframe out)).map fun os =>
                if hlen : os.length ≤ 2 * (2 * lam + 1 + m lam) + 1 + (unframe out).length then
                  (packSlots (hwObf_le_slotW lam
                    (2 * (2 * lam + 1 + m lam) + 1 + (unframe out).length) (by omega))
                    os).embedPrefix (Nat.mul_le_mul_right _ hlen)
                else QuantumState.zero _)).map fun ct => (dropFrame out, ⟨_, ρ'.tensor ct⟩)) =
          QSKEScheme.oracleStep { gen := gen, enc := enc, dec := dec } A.queryStep sk := by
        funext st
        dsimp only [QSKEScheme.oracleStep_eq]
        congr 1; funext ⟨out, ρ'⟩
        have h := congrArg (PMF.map fun p : (q : ℕ) × QuantumState q => (dropFrame out, p))
          (htensor_sigma ρ' (unframe out))
        simpa only [PMF.map_comp, Function.comp_def] using h.symm
      dsimp only
      rw [hstep_eq]
      congr 1; funext st1
      congr 1; funext ⟨chOut, ρc⟩
      by_cases heq : (unframe chOut).length = (unframe (dropFrame chOut)).length
      · simp only [heq, ↓reduceIte]
        have h := congrArg
          (fun ν : PMF ((q : ℕ) × QuantumState q) =>
            ν.bind fun p =>
              (bindIterate (A.q₂ lam)
                (QSKEScheme.oracleStep { gen := gen, enc := enc, dec := dec } A.queryStep sk)
                (dropFrame (dropFrame chOut), p)).bind fun st2 =>
                A.finish.evalBit st2.1 st2.2.2)
          (htensor_sigma ρc (if b then unframe (dropFrame chOut) else unframe chOut))
        simpa only [PMF.bind_map, Function.comp_def] using h.symm
      · simp only [heq, ↓reduceIte]
    -- On `O.obf(Z_{m, s})`, `B_t` and `B_f` have IDENTICAL distributions (`sampleBitList_same`).
    have hideal_eq (lam : ℕ) :
        ((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (ℓ.eval lam)).bind fun f =>
          B_t.evalBit (encUnary lam) (QuantumState.tensorTuple f)) =
        ((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (ℓ.eval lam)).bind fun f =>
          B_f.evalBit (encUnary lam) (QuantumState.tensorTuple f)) := by
      set μZ : PMF (QuantumState (O.outWidth lam (m lam) (s lam))) :=
        (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).map
          (QuantumState.cast (by rw [size_zeroCircuit (hs_pos lam)]))
      rw [← hcast_iid_eval B_t lam (by rw [size_zeroCircuit (hs_pos lam)])
            (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩),
          ← hcast_iid_eval B_f lam (by rw [size_zeroCircuit (hs_pos lam)])
            (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩),
          hB_t lam μZ, hB_f lam μZ]
      dsimp only
      congr 1; funext st1
      congr 1; funext ⟨chOut, ρc⟩
      by_cases heq : (unframe chOut).length = (unframe (dropFrame chOut)).length
      · rw [ite_eq_left heq, ite_eq_left heq]
        let packC (L : ℕ) (hL : lam ≤ 2 * (2 * lam + 1 + m lam) + 1 + L)
            (os : List (QuantumState (O.outWidth lam (m lam) (s lam)))) :
            (q : ℕ) × QuantumState q :=
          ⟨_, ρc.tensor (if hlen : os.length ≤ 2 * (2 * lam + 1 + m lam) + 1 + L then
            (packSlots (hwObf_le_slotW lam _ hL) os).embedPrefix (Nat.mul_le_mul_right _ hlen)
          else QuantumState.zero _)⟩
        have hfn : ∀ {L₁ L₂ : ℕ} (h : L₁ = L₂) (h1 : lam ≤ 2 * (2 * lam + 1 + m lam) + 1 + L₁)
            (h2 : lam ≤ 2 * (2 * lam + 1 + m lam) + 1 + L₂), packC L₁ h1 = packC L₂ h2 := by
          intro L₁ L₂ h _ _; subst h; rfl
        have hsame_ct :
            (sampleBitList μZ μZ (unframe (dropFrame chOut))).map
              (packC (unframe (dropFrame chOut)).length (by omega)) =
            (sampleBitList μZ μZ (unframe chOut)).map
              (packC (unframe chOut).length (by omega)) := by
          rw [sampleBitList_same μZ heq.symm, hfn heq.symm (by omega) (by omega)]
        have h := congrArg (fun ν : PMF ((q : ℕ) × QuantumState q) => ν.bind fun p =>
          (bindIterate (A.q₂ lam)
            (fun st : List Bool × (q : ℕ) × QuantumState q =>
              (A.queryStep.eval st.1 st.2.2).bind fun ⟨out, ρ'⟩ =>
                ((sampleBitList μZ μZ (unframe out)).map fun os =>
                  if hlen : os.length ≤ 2 * (2 * lam + 1 + m lam) + 1 + (unframe out).length then
                    (packSlots (hwObf_le_slotW lam
                      (2 * (2 * lam + 1 + m lam) + 1 + (unframe out).length) (by omega))
                      os).embedPrefix (Nat.mul_le_mul_right _ hlen)
                  else QuantumState.zero _).map fun ct => (dropFrame out, ⟨_, ρ'.tensor ct⟩))
            (dropFrame (dropFrame chOut), p)).bind fun st2 =>
            A.finish.evalBit st2.1 st2.2.2) hsame_ct
        rw [PMF.bind_map, PMF.bind_map] at h
        rw [PMF.bind_map, PMF.bind_map]
        exact h
      · rw [ite_eq_right heq, ite_eq_right heq]
    -- Apply `thm_main_quantum` to `B_t` and `B_f` and combine by triangle inequality.
    have hneg_t := hmain ℓ B_t
    have hneg_f := hmain ℓ B_f
    refine negligible_of_le (hneg_t.add hneg_f) fun lam => ?_
    have hrt := hreal_eq true lam
    have hrf := hreal_eq false lam
    simp only [↓reduceIte, Bool.false_eq_true] at hrt hrf
    have hi := hideal_eq lam
    dsimp only [Pi.add_apply]
    rw [← Real.toNNReal_add (abs_nonneg _) (abs_nonneg _)]
    refine Real.toNNReal_mono ?_
    rw [hrt, hrf, hi]
    simpa only [abs_sub_comm _ ((S.indCpaGame A lam false true).toReal)] using
      abs_sub_le (S.indCpaGame A lam true true).toReal
        (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (ℓ.eval lam)).bind
          fun f => B_f.evalBit (encUnary lam) (QuantumState.tensorTuple f)) true).toReal
        (S.indCpaGame A lam false true).toReal
  exact ⟨⟨S, hS_corr, hS_ind⟩⟩

/-- **Corollary `cor:QQQ_OWSG_EFI`** (`implication.tex:86-90`): assuming `NP ⊈ i.o.BQP` and the
existence of `(Q, Q, Q)`-iO for classical circuits, both mixed-state one-way state generators
(`MixedOWSG`) and EFI pairs (`EFIPair`) exist. -/
theorem cor_QQQ_OWSG_EFI {O : QuantumEncObf} (hO : O.IsIO)
    (hNP : ¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) :
    Nonempty MixedOWSG ∧ Nonempty EFIPair := by
  obtain ⟨S⟩ := thm_QQQ_QSKE hO hNP
  exact ⟨S.exists_mixedOWSG, S.exists_efiPair⟩

end Papers.arxiv_2506_19542
