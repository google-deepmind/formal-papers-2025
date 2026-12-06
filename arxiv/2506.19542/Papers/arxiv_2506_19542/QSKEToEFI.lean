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

public import Papers.arxiv_2506_19542.QSKEToEFISamplers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.UniformNat
import Mathlib.Tactic.Linarith

/-!
# EFI Pairs from Quantum Symmetric-Key Encryption

This module completes the reduction from adaptive IND-CPA secure quantum symmetric-key encryption
(`QSKE`) to efficiently samplable, statistically far, computationally indistinguishable quantum
state ensembles (`EFIPair`), supplying the `EFIPair` component of `cor:QQQ_OWSG_EFI`
(`TQC:MorYam24`, Section 5 of `arXiv:2506.19542`).

## Main results

* `Papers.arxiv_2506_19542.QSKE.exists_efiPair`: every adaptive IND-CPA secure `QSKE` yields an
  `EFIPair`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

/-- Construct the `finish` stage of the single-adversary hybrid IND-CPA reduction from a
distinguisher `A` on `QSKEEFIBundle S`. Given classical state
`(lam, idx, r, q_ct, m)` and `q_fin = K(lam) * q_ct` qubits holding `initCts`, it prepares `|m⟩`,
rearranges the `K(lam)` ciphertexts into `efiState m cts_all` via `efi_rearrange_loop_density`, and
runs `A(1^lam, ·)`. -/
private theorem exists_qskeEFIFinishQPT (S : QSKE) (B : QSKEEFIBundle S) (A : QuantumInputQPT) :
    let K (lam : ℕ) : ℕ := B.L_sk lam + 10
    let Q_cap := B.Q_cap
    let encSt := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encBits)))
    ∃ fin : QuantumInputQPT,
      (∀ (lam q_ct : ℕ) (rStar : Fin (K lam)) (m : BitString (K lam))
        (cts_all : Fin (K lam) → QuantumState q_ct) (hq : q_ct ≤ Q_cap lam),
        let initCts : Fin (K lam) → QuantumState q_ct := fun j =>
          if j.val < rStar.val then cts_all ⟨j.val, j.isLt⟩
          else if h2 : j.val + 1 < K lam then cts_all ⟨j.val + 1, h2⟩
          else cts_all rStar
        fin.evalBit (encSt (lam, (K lam - 1, (rStar.val, (q_ct, List.ofFn m)))))
          (QuantumState.tensorTuple initCts) =
        A.evalBit (encUnary lam) (efiState m fun i => (cts_all i).embedPrefix hq)) ∧
      (∀ (lam idx r q_ct : ℕ) (m : List Bool) {q : ℕ} (ρ : QuantumState q),
        ¬ (r < K lam) →
        fin.evalBit (encSt (lam, (idx, (r, (q_ct, m))))) ρ = PMF.pure false) := by
  intro K Q_cap encSt
  let outW (lam : ℕ) : ℕ := K lam + K lam * Q_cap lam
  let decSt := Decoder.unary.pair (Decoder.unary.pair (Decoder.unary.pair
    (Decoder.unary.pair Decoder.bits)))
  have hK_pt : ComputableInPolyTime K encUnary encUnary := B.polyTime_L_sk.unary_add' (.const 10)
  have hQ_cap_pt : ComputableInPolyTime Q_cap encUnary encUnary := B.polyTime_Q_cap
  have houtW_pt : ComputableInPolyTime outW encUnary encUnary :=
    hK_pt.unary_add' (hK_pt.unary_mul' hQ_cap_pt)
  have hK_mono : Monotone K := fun a b hab => Nat.add_le_add_right (B.mono_L_sk hab) 10
  have houtW_mono : Monotone outW := fun a b hab =>
    Nat.add_le_add (hK_mono hab) (Nat.mul_le_mul (hK_mono hab) (B.mono_Q_cap hab))
  obtain ⟨cwa, dwa, hpbWa⟩ := exists_poly_bound A.polyTime_width
  let W_A_max (n : ℕ) : ℕ := cwa * (2 * n + 1 + outW n + 1) ^ dwa
  let W_fin (n q : ℕ) : ℕ := q + W_A_max n
  have hW_A_max_pt : ComputableInPolyTime W_A_max encUnary encUnary :=
    (ComputableInPolyTime.const cwa).unary_mul'
      ((ComputableInPolyTime.unary_pow dwa).comp
        ((((ComputableInPolyTime.const 2).unary_mul' (ComputableInPolyTime.id' (encIn := encUnary))
          |>.unary_add' (.const 1)).unary_add' houtW_pt).unary_add' (.const 1)))
  have hW_fin_pt : ComputableInPolyTime (fun p : ℕ × ℕ => W_fin p.1 p.2)
      (encPair encUnary encUnary) encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).unary_add'
      (hW_A_max_pt.comp (ComputableInPolyTime.fst encUnary encUnary))
  let finProg (p : List Bool × ℕ) : WordOracleComp DeviceOp (List Bool) :=
    let st := decSt.decode p.1
    let lam := st.1
    let r := st.2.2.1
    let q_ct := st.2.2.2.1
    let m := st.2.2.2.2
    let k_cnt := K lam
    if (decide (lam ≤ p.1.length) && decide (r < k_cnt) && (m.length == k_cnt) &&
        decide (q_ct ≤ Q_cap lam) && (k_cnt * q_ct == p.2)) = true then do
      prepareBitsAt p.2 m
      _ ← OracleComp.iterate k_cnt
        (fun idx => do
          let s := if idx < r then idx else if idx = r then k_cnt - 1 else idx - 1
          swapBlock (s * q_ct) (p.2 + k_cnt + idx * Q_cap lam) q_ct
          pure (idx + 1)) 0
      shiftProgram p.2 (A.width lam (outW lam)) (A.program (encUnary lam, outW lam))
    else pure [false]
  have hfin_pt : IsOraclePPTOn (Operation :=
    DeviceOp) (encPair encBits encUnary) encBits finProg := by
    let e0 := encPair encBits encUnary
    let e1 := encPair e0 encUnit
    let eL := encPair e1 encUnary
    let eL1 := encPair eL encUnit
    have hx0 := ComputableInPolyTime.fst encBits encUnary
    have hq0 := ComputableInPolyTime.snd encBits encUnary
    have hst0 := decSt.computableInPolyTime.comp hx0
    have hlam0 := (ComputableInPolyTime.fst encUnary _).comp hst0
    have hr0 := (ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.snd encUnary _).comp hst0))
    have hqct0 := (ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.snd encUnary _).comp
          ((ComputableInPolyTime.snd encUnary _).comp hst0)))
    have hm0 := (ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.snd encUnary _).comp
          ((ComputableInPolyTime.snd encUnary _).comp hst0)))
    have hk0 := hK_pt.comp hlam0
    have hQ0 := hQ_cap_pt.comp hlam0
    have hout0 := houtW_pt.comp hlam0
    have hg1 : ComputableInPolyTime (fun p : List Bool × ℕ => decide ((decSt.decode p.1).1 ≤
      p.1.length))
        e0 encBool :=
      ComputableInPolyTime.unary_le.comp (hlam0.prod (ComputableInPolyTime.length_bits.comp hx0))
    have hg2 : ComputableInPolyTime
        (fun p : List Bool × ℕ => decide ((decSt.decode p.1).2.2.1 < K (decSt.decode p.1).1))
        e0 encBool :=
      ComputableInPolyTime.unary_lt.comp (hr0.prod hk0)
    have hg3 : ComputableInPolyTime
        (fun p : List Bool × ℕ => (decSt.decode p.1).2.2.2.2.length == K (decSt.decode p.1).1)
        e0 encBool :=
      ComputableInPolyTime.unary_beq' (ComputableInPolyTime.length_bits.comp hm0) hk0
    have hg4 : ComputableInPolyTime
        (fun p : List Bool × ℕ => decide ((decSt.decode p.1).2.2.2.1 ≤ Q_cap (decSt.decode p.1).1))
        e0 encBool :=
      ComputableInPolyTime.unary_le.comp (hqct0.prod hQ0)
    have hg5 : ComputableInPolyTime
        (fun p : List Bool × ℕ => K (decSt.decode p.1).1 * (decSt.decode p.1).2.2.2.1 == p.2)
        e0 encBool :=
      ComputableInPolyTime.unary_beq' (hk0.unary_mul' hqct0) hq0
    have hguard : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          decide ((decSt.decode p.1).1 ≤ p.1.length) &&
          decide ((decSt.decode p.1).2.2.1 < K (decSt.decode p.1).1) &&
          ((decSt.decode p.1).2.2.2.2.length == K (decSt.decode p.1).1) &&
          decide ((decSt.decode p.1).2.2.2.1 ≤ Q_cap (decSt.decode p.1).1) &&
          (K (decSt.decode p.1).1 * (decSt.decode p.1).2.2.2.1 == p.2)) e0 encBool := by
      have h12 : ComputableInPolyTime (fun p : List Bool × ℕ =>
          decide ((decSt.decode p.1).1 ≤ p.1.length) &&
          decide ((decSt.decode p.1).2.2.1 < K (decSt.decode p.1).1)) e0 encBool :=
        ComputableInPolyTime.bool_and.comp (hg1.prod hg2)
      have h123 := ComputableInPolyTime.bool_and.comp (h12.prod hg3)
      have h1234 := ComputableInPolyTime.bool_and.comp (h123.prod hg4)
      exact ComputableInPolyTime.bool_and.comp (h1234.prod hg5)
    have hprep : IsOraclePPTOn (Operation := DeviceOp) e0 encUnit
        (fun p => prepareBitsAt p.2 (decSt.decode p.1).2.2.2.2) :=
      isOraclePPTOn_prepareBitsAt hq0 hm0
    have hp1 := ComputableInPolyTime.fst e0 encUnit
    have hlam1 := hlam0.comp hp1
    have hk1 := hk0.comp hp1
    have hr1 := hr0.comp hp1
    have hqct1 := hqct0.comp hp1
    have hQ1 := hQ0.comp hp1
    have hq1 := hq0.comp hp1
    have huL := ComputableInPolyTime.fst e1 encUnary
    have hidxL := ComputableInPolyTime.snd e1 encUnary
    have hlamL := hlam1.comp huL
    have hkL := hk1.comp huL
    have hrL := hr1.comp huL
    have hqctL := hqct1.comp huL
    have hQL := hQ1.comp huL
    have hqL := hq1.comp huL
    have hpredLt : ComputableInPolyTime
        (fun s : ((List Bool × ℕ) × Unit) × ℕ => decide (s.2 < (decSt.decode s.1.1.1).2.2.1))
        eL encBool :=
      ComputableInPolyTime.unary_lt.comp (hidxL.prod hrL)
    have hpredEq : ComputableInPolyTime
        (fun s : ((List Bool × ℕ) × Unit) × ℕ => s.2 == (decSt.decode s.1.1.1).2.2.1)
        eL encBool :=
      ComputableInPolyTime.unary_beq' hidxL hrL
    have hsub1 : ComputableInPolyTime (fun n : ℕ => n - 1) encUnary encUnary :=
      ComputableInPolyTime.unary_sub.comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).prod (.const 1))
    have hsrcIdx : ComputableInPolyTime
        (fun s : ((List Bool × ℕ) × Unit) × ℕ =>
          if s.2 < (decSt.decode s.1.1.1).2.2.1 then s.2
          else if s.2 = (decSt.decode s.1.1.1).2.2.1 then K (decSt.decode s.1.1.1).1 - 1
          else s.2 - 1) eL encUnary := by
      have hinner : ComputableInPolyTime
          (fun s : ((List Bool × ℕ) × Unit) × ℕ =>
            if s.2 == (decSt.decode s.1.1.1).2.2.1 then K (decSt.decode s.1.1.1).1 - 1
            else s.2 - 1) eL encUnary :=
        hpredEq.ite (hsub1.comp hkL) (hsub1.comp hidxL)
      convert hpredLt.ite hidxL hinner using 1
      funext s
      by_cases h1 : s.2 < (decSt.decode s.1.1.1).2.2.1
      · simp [h1]
      · by_cases h2 : s.2 = (decSt.decode s.1.1.1).2.2.1 <;> simp [h1, h2]
    have hswapStep : IsOraclePPTOn (Operation := DeviceOp) eL encUnit
        (fun s => swapBlock
          ((if s.2 < (decSt.decode s.1.1.1).2.2.1 then s.2
            else if s.2 = (decSt.decode s.1.1.1).2.2.1 then K (decSt.decode s.1.1.1).1 - 1
            else s.2 - 1) * (decSt.decode s.1.1.1).2.2.2.1)
          (s.1.1.2 + K (decSt.decode s.1.1.1).1 + s.2 * Q_cap (decSt.decode s.1.1.1).1)
          (decSt.decode s.1.1.1).2.2.2.1) :=
      isOraclePPTOn_swapBlock (hsrcIdx.unary_mul' hqctL)
        ((hqL.unary_add' hkL).unary_add' (hidxL.unary_mul' hQL)) hqctL
    have hpureNext : IsOraclePPTOn (Operation := DeviceOp) eL1 encUnary
        (fun t => pure (t.1.2 + 1)) :=
      ((hidxL.comp (ComputableInPolyTime.fst eL encUnit)).unary_add' (.const 1)).isOraclePPTOn
    let loopStep (u : (List Bool × ℕ) × Unit) (idx : ℕ) : WordOracleComp DeviceOp ℕ :=
      let s := if idx < (decSt.decode u.1.1).2.2.1 then idx
        else if idx = (decSt.decode u.1.1).2.2.1 then K (decSt.decode u.1.1).1 - 1 else idx - 1
      (swapBlock (s * (decSt.decode u.1.1).2.2.2.1)
        (u.1.2 + K (decSt.decode u.1.1).1 + idx * Q_cap (decSt.decode u.1.1).1)
        (decSt.decode u.1.1).2.2.2.1).bind fun _ => pure (idx + 1)
    have hloopStep : IsOraclePPTOn (Operation := DeviceOp) eL encUnary
        (fun s => loopStep s.1 s.2) :=
      hswapStep.bind_with hpureNext
    have hiter : IsOraclePPTOn (Operation := DeviceOp) e1 encUnary
        (fun u => OracleComp.iterate (K (decSt.decode u.1.1).1) (loopStep u) 0) :=
      IsOraclePPTOn.iterateWith_of_bounded_growth
        (Operation := DeviceOp) (input := e1) (stateEncoding := encUnary)
        (count := fun u => K (decSt.decode u.1.1).1) (initial := fun _ => 0)
        (step := loopStep) hk1 (.const 0) hloopStep
        (growth := fun _ => 1) (PolyBounded.const 1)
        (fun u idx next hnext => by
          obtain ⟨_, -, h2⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
          rw [OracleComp.eq_of_mem_supportWith_pure h2]; simp [encUnary_apply])
    let e2 := encPair e1 encUnary
    have hp2 := hp1.comp (ComputableInPolyTime.fst e1 encUnary)
    have hlam2 := hlam0.comp hp2
    have hout2 := hout0.comp hp2
    have hq2 := hq0.comp hp2
    have hrunA : IsOraclePPTOn (Operation := DeviceOp) e2 encBits
        (fun v => shiftProgram v.1.1.2
          (A.width (decSt.decode v.1.1.1).1 (outW (decSt.decode v.1.1.1).1))
          (A.program (encUnary (decSt.decode v.1.1.1).1, outW (decSt.decode v.1.1.1).1))) :=
      isOraclePPTOn_shiftProgram A.oraclePPT
        ((ComputableInPolyTime.encoding_comp hlam2).prod hout2) hq2
        (A.polyTime_width.comp (hlam2.prod hout2))
    let afterPrep (p : List Bool × ℕ) (u : Unit) : WordOracleComp DeviceOp (List Bool) :=
      (OracleComp.iterate (K (decSt.decode p.1).1) (loopStep (p, u)) 0).bind fun _ =>
        shiftProgram p.2 (A.width (decSt.decode p.1).1 (outW (decSt.decode p.1).1))
          (A.program (encUnary (decSt.decode p.1).1, outW (decSt.decode p.1).1))
    have hafterPrep : IsOraclePPTOn (Operation := DeviceOp) e1 encBits
        (fun u => afterPrep u.1 u.2) :=
      hiter.bind_with hrunA
    have hbr1 : IsOraclePPTOn (Operation := DeviceOp) e0 encBits
        (fun p => (prepareBitsAt p.2 (decSt.decode p.1).2.2.2.2).bind (afterPrep p)) :=
      hprep.bind_with (second := afterPrep) hafterPrep
    exact (IsOraclePPTOn.cond hguard hbr1 (ComputableInPolyTime.const [false]).isOraclePPTOn).congr
      fun p => by
        dsimp only [finProg, afterPrep, loopStep, Function.comp_apply]
        intro _ _ _; rfl
  let fin : QuantumInputQPT :=
    { width := W_fin
      program := finProg
      polyTime_width := hW_fin_pt
      inWidth_le := fun n q => by dsimp [W_fin]; omega
      oraclePPT := hfin_pt }
  refine ⟨fin, fun lam q_ct rStar m cts_all hq => ?_, fun lam idx r q_ct m {q} ρ hr => ?_⟩
  swap
  · rw [QuantumInputQPT.evalBit_eq, QuantumInputQPT.eval_eq]
    dsimp only [fin, finProg]
    rw [decSt.decode_enc]
    have hgf : (decide (lam ≤ (encSt (lam, (idx, (r, (q_ct, m))))).length) &&
        decide (r < K lam) && (m.length == K lam) && decide (q_ct ≤ Q_cap lam) &&
        (K lam * q_ct == q)) = false := by simp [hr]
    rw [hgf]
    simp [ProbOracleComp.runWith_pure]
  intro initCts
  let cls := encSt (lam, (K lam - 1, (rStar.val, (q_ct, List.ofFn m))))
  let q_fin := K lam * q_ct
  let M := W_fin cls.length q_fin
  have hdec : decSt.decode cls = (lam, (K lam - 1, (rStar.val, (q_ct, List.ofFn m)))) :=
    decSt.decode_enc _
  have hlam_cls : lam ≤ cls.length := by
    dsimp only [cls, encSt]
    rw [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hguard : (decide (lam ≤ cls.length) && decide (rStar.val < K lam) &&
      ((List.ofFn m).length == K lam) && decide (q_ct ≤ Q_cap lam) &&
      (K lam * q_ct == q_fin)) = true := by
    simp [hlam_cls, rStar.isLt, hq, q_fin, K]
  have hwA_le : A.width lam (outW lam) ≤ W_A_max cls.length := by
    have h1 := hpbWa (lam, outW lam)
    rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
      List.length_replicate] at h1
    have hout_le : outW lam ≤ outW cls.length := houtW_mono hlam_cls
    have harg : 2 * lam + 1 + outW lam + 1 ≤ 2 * cls.length + 1 + outW cls.length + 1 := by omega
    exact le_trans h1 (Nat.mul_le_mul_left cwa (Nat.pow_le_pow_left harg dwa))
  have hA_fit : q_fin + A.width lam (outW lam) ≤ M := by dsimp [M, W_fin]; omega
  have hM_out : q_fin + (K lam + K lam * Q_cap lam) ≤ M := by
    have h1 : outW lam ≤ A.width lam (outW lam) := A.inWidth_le lam (outW lam)
    have h2 : outW lam = K lam + K lam * Q_cap lam := rfl
    omega
  have hK1 : 1 ≤ K lam := by dsimp [K]; omega
  have hprep_fit : q_fin + (List.ofFn m).length ≤ M := by
    rw [List.length_ofFn]; omega
  obtain ⟨s_K, hloop_eq, hdens_K⟩ := efi_rearrange_loop_density (M := M) hK1 rfl hq hM_out
    rStar m cts_all (K lam) le_rfl
  let wA := A.width lam (outW lam)
  let ρ_efi : QuantumState (outW lam) := efiState m fun i => (cts_all i).embedPrefix hq
  have hsK_eq : s_K = productDevice (off := q_fin) hA_fit
      (ρ_efi.toDevice (A.inWidth_le lam (outW lam))) (QuantumState.zero (M - wA)) := by
    apply DeviceState.ext
    · ext p q
      rw [hdens_K, productDevice_density, QuantumState.toDevice_density,
        QuantumState.embedPrefix_density, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply, QuantumState.zero_density,
        QuantumState.zero_density, pureState_apply, pureState_apply]
      simp_rw [ket_apply]
      dsimp only [ρ_efi, efiState_eq_tensor]
      rw [QuantumState.tensor_density, QuantumState.basis_density, Matrix.reindex_apply,
        Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensorTuple_density,
        pureState_apply]
      simp_rw [ket_apply]
      have hct_term (i : Fin (K lam)) :
          ((cts_all i).embedPrefix hq).density
            (fun j : Fin (Q_cap lam) =>
              (QuantumState.splitAdd (K lam) (K lam * Q_cap lam)
                (QuantumState.splitPrefix (A.inWidth_le lam (outW lam))
                  (splitBlock hA_fit p.1).1).1).2
                ⟨i.val * Q_cap lam + j.val, by
                  calc i.val * Q_cap lam + j.val < i.val * Q_cap lam + Q_cap lam :=
                        Nat.add_lt_add_left j.isLt _
                    _ = (i.val + 1) * Q_cap lam := by ring
                    _ ≤ K lam * Q_cap lam := Nat.mul_le_mul_right _ i.isLt⟩)
            (fun j : Fin (Q_cap lam) =>
              (QuantumState.splitAdd (K lam) (K lam * Q_cap lam)
                (QuantumState.splitPrefix (A.inWidth_le lam (outW lam))
                  (splitBlock hA_fit q.1).1).1).2
                ⟨i.val * Q_cap lam + j.val, by
                  calc i.val * Q_cap lam + j.val < i.val * Q_cap lam + Q_cap lam :=
                        Nat.add_lt_add_left j.isLt _
                    _ = (i.val + 1) * Q_cap lam := by ring
                    _ ≤ K lam * Q_cap lam := Nat.mul_le_mul_right _ i.isLt⟩) =
          (cts_all i).density
            (fun j : Fin q_ct => p.1 ⟨q_fin + K lam + i.val * Q_cap lam + j.val, by
              have : i.val * Q_cap lam + j.val < K lam * Q_cap lam := by
                calc i.val * Q_cap lam + j.val < i.val * Q_cap lam + Q_cap lam :=
                      Nat.add_lt_add_left (by omega) _
                  _ = (i.val + 1) * Q_cap lam := by ring
                  _ ≤ K lam * Q_cap lam := Nat.mul_le_mul_right _ i.isLt
              omega⟩)
            (fun j : Fin q_ct => q.1 ⟨q_fin + K lam + i.val * Q_cap lam + j.val, by
              have : i.val * Q_cap lam + j.val < K lam * Q_cap lam := by
                calc i.val * Q_cap lam + j.val < i.val * Q_cap lam + Q_cap lam :=
                      Nat.add_lt_add_left (by omega) _
                  _ = (i.val + 1) * Q_cap lam := by ring
                  _ ≤ K lam * Q_cap lam := Nat.mul_le_mul_right _ i.isLt
              omega⟩) *
          ((if ∀ a : Fin M, q_fin + K lam + i.val * Q_cap lam + q_ct ≤ a.val →
              a.val < q_fin + K lam + (i.val + 1) * Q_cap lam → p.1 a = false
            then (1 : ℂ) else 0) *
           star (if ∀ a : Fin M, q_fin + K lam + i.val * Q_cap lam + q_ct ≤ a.val →
              a.val < q_fin + K lam + (i.val + 1) * Q_cap lam → q.1 a = false
            then (1 : ℂ) else 0)) := by
        rw [QuantumState.embedPrefix_density, Matrix.reindex_apply, Equiv.symm_symm,
          Matrix.submatrix_apply, Matrix.kroneckerMap_apply, QuantumState.zero_density,
          pureState_apply]
        simp_rw [ket_apply]
        have harg (u : Fin M → Bool) :
            (QuantumState.splitPrefix hq
              (fun j : Fin (Q_cap lam) =>
                (QuantumState.splitAdd (K lam) (K lam * Q_cap lam)
                  (QuantumState.splitPrefix (A.inWidth_le lam (outW lam))
                    (splitBlock hA_fit u).1).1).2
                  ⟨i.val * Q_cap lam + j.val, by
                    calc i.val * Q_cap lam + j.val < i.val * Q_cap lam + Q_cap lam :=
                          Nat.add_lt_add_left j.isLt _
                      _ = (i.val + 1) * Q_cap lam := by ring
                      _ ≤ K lam * Q_cap lam := Nat.mul_le_mul_right _ i.isLt⟩)).1 =
            fun j : Fin q_ct => u ⟨q_fin + K lam + i.val * Q_cap lam + j.val, by
              have : i.val * Q_cap lam + j.val < K lam * Q_cap lam := by
                calc i.val * Q_cap lam + j.val < i.val * Q_cap lam + Q_cap lam :=
                      Nat.add_lt_add_left (by omega) _
                  _ = (i.val + 1) * Q_cap lam := by ring
                  _ ≤ K lam * Q_cap lam := Nat.mul_le_mul_right _ i.isLt
              omega⟩ := by
          funext j
          simp only [QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply, splitBlock_apply,
            Fin.val_castLE]
          exact congrArg u (Fin.ext (by dsimp; omega))
        have hpad_iff (u : Fin M → Bool) :
            ((QuantumState.splitPrefix hq
              (fun j : Fin (Q_cap lam) =>
                (QuantumState.splitAdd (K lam) (K lam * Q_cap lam)
                  (QuantumState.splitPrefix (A.inWidth_le lam (outW lam))
                    (splitBlock hA_fit u).1).1).2
                  ⟨i.val * Q_cap lam + j.val, by
                    calc i.val * Q_cap lam + j.val < i.val * Q_cap lam + Q_cap lam :=
                          Nat.add_lt_add_left j.isLt _
                      _ = (i.val + 1) * Q_cap lam := by ring
                      _ ≤ K lam * Q_cap lam := Nat.mul_le_mul_right _ i.isLt⟩)).2 =
              fun _ => false) ↔
            (∀ a : Fin M, q_fin + K lam + i.val * Q_cap lam + q_ct ≤ a.val →
              a.val < q_fin + K lam + (i.val + 1) * Q_cap lam → u a = false) := by
          have hi_eq : (i.val + 1) * Q_cap lam = i.val * Q_cap lam + Q_cap lam := by ring
          constructor
          · intro hz a h1 h2
            have hj := congrFun hz ⟨a.val - (q_fin + K lam + i.val * Q_cap lam + q_ct), by omega⟩
            simp only [QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply,
              splitBlock_apply] at hj
            convert hj using 2; exact Fin.ext (by dsimp; omega)
          · intro hu; funext j
            simp only [QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply,
              splitBlock_apply]
            exact hu _ (by dsimp; omega) (by dsimp; have := j.isLt; omega)
        simp only [harg, hpad_iff]
      simp_rw [hct_term, Finset.prod_mul_distrib]
      have hprod_ite (P : Fin (K lam) → Prop) [DecidablePred P] :
          (∏ i : Fin (K lam), if P i then (1 : ℂ) else 0) =
            if ∀ i : Fin (K lam), P i then 1 else 0 := by
        by_cases h : ∀ i, P i
        · simp [h]
        · rw [ite_eq_right h]; push Not at h; obtain ⟨i, hi⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hprod_ite, ← star_prod, hprod_ite]
      have h_star_ite (P : Prop) [Decidable P] :
          star (if P then (1 : ℂ) else 0) = if P then (1 : ℂ) else 0 := by
        by_cases hP : P <;> simp [hP]
      simp only [h_star_ite, Fin.is_lt, true_implies, ↓reduceIte]
      let srcIdx (i : Fin (K lam)) : Fin (K lam) :=
        if i.val < rStar.val then ⟨i.val, i.isLt⟩
        else if i.val = rStar.val then ⟨K lam - 1, by omega⟩
        else ⟨i.val - 1, by omega⟩
      have hsrc_surj : Function.Surjective srcIdx := by
        have hinj : Function.Injective srcIdx := by
          intro a b hab
          have hval := congrArg Fin.val hab
          have ha := a.isLt; have hb := b.isLt; have hr := rStar.isLt
          dsimp only [srcIdx] at hval
          split_ifs at hval <;> dsimp only at hval <;> apply Fin.ext <;> omega
        exact (Finite.injective_iff_surjective).mp hinj
      have hpred_iff (u : Fin M → Bool) :
          (∀ a : Fin M,
            (∀ i : Fin (K lam),
              ((srcIdx i).val * q_ct ≤ a.val → a.val < (srcIdx i).val * q_ct + q_ct →
                u a = false) ∧
              (q_fin + K lam + i.val * Q_cap lam + q_ct ≤ a.val →
                a.val < q_fin + K lam + (i.val + 1) * Q_cap lam → u a = false)) ∧
            (∀ (_h1 : q_fin ≤ a.val) (_h2 : a.val < q_fin + K lam),
              u a = m ⟨a.val - q_fin, by omega⟩) ∧
            (q_fin + K lam + K lam * Q_cap lam ≤ a.val → u a = false)) ↔
          (((QuantumState.splitAdd (K lam) (K lam * Q_cap lam)
              (QuantumState.splitPrefix (A.inWidth_le lam (outW lam))
                (splitBlock hA_fit u).1).1).1 = m) ∧
           (∀ i : Fin (K lam), ∀ a : Fin M,
              q_fin + K lam + i.val * Q_cap lam + q_ct ≤ a.val →
              a.val < q_fin + K lam + (i.val + 1) * Q_cap lam → u a = false) ∧
           ((QuantumState.splitPrefix (A.inWidth_le lam (outW lam))
              (splitBlock hA_fit u).1).2 = fun _ => false) ∧
           ((splitBlock hA_fit u).2 = fun _ => false)) := by
        constructor
        · intro hu
          refine ⟨funext fun j => ?_, fun i a h1 h2 => ((hu a).1 i).2 h1 h2,
            funext fun j => ?_, funext fun j => ?_⟩
          · simp only [QuantumState.splitAdd_apply, QuantumState.splitPrefix_apply,
            splitBlock_apply, Fin.val_castLE]
            have h := (hu ⟨q_fin + j.val, by omega⟩).2.1 (by dsimp; omega)
              (by dsimp; have := j.isLt; omega)
            exact h.trans (congrArg m (Fin.ext (by dsimp; omega)))
          · simp only [QuantumState.splitPrefix_apply, splitBlock_apply]
            exact (hu _).2.2 (by dsimp [outW]; omega)
          · simp only [splitBlock_apply]
            by_cases hj : j.val < q_fin
            · simp only [hj, ↓reduceIte]
              have hq_pos : 0 < q_ct := by
                by_contra h0; have h0' : q_ct = 0 := by omega
                have : q_fin = 0 := by dsimp [q_fin]; rw [h0', mul_zero]
                omega
              have hdiv_lt : j.val / q_ct < K lam :=
                Nat.div_lt_of_lt_mul (by change j.val < K lam * q_ct at hj; rw [mul_comm]; exact hj)
              obtain ⟨i, hi⟩ := hsrc_surj ⟨j.val / q_ct, hdiv_lt⟩
              have hi_val : (srcIdx i).val = j.val / q_ct := congrArg Fin.val hi
              have h1 : (srcIdx i).val * q_ct ≤ j.val := by
                rw [hi_val, mul_comm]; exact Nat.mul_div_le j.val q_ct
              have h2 : j.val < (srcIdx i).val * q_ct + q_ct := by
                rw [hi_val, mul_comm]; have := Nat.div_add_mod j.val q_ct
                have := Nat.mod_lt j.val hq_pos; omega
              exact ((hu ⟨j.val, by omega⟩).1 i).1 h1 h2
            · simp only [hj, ↓reduceIte]
              have h1 : outW lam ≤ A.width lam (outW lam) := A.inWidth_le lam (outW lam)
              have h2 : outW lam = K lam + K lam * Q_cap lam := rfl
              exact (hu _).2.2 (by dsimp; omega)
        · rintro ⟨hm1, hpad, hz1, hz2⟩ a
          refine ⟨fun i => ⟨fun h1 h2 => ?_, fun h1 h2 => hpad i a h1 h2⟩, fun h1 h2 => ?_,
            fun ha => ?_⟩
          · have ha_lt : a.val < q_fin := by
              have : ((srcIdx i).val + 1) * q_ct ≤ K lam * q_ct :=
                Nat.mul_le_mul_right q_ct (srcIdx i).isLt
              dsimp [q_fin]; linarith
            have := congrFun hz2 ⟨a.val, by omega⟩
            simp only [splitBlock_apply, ha_lt, ↓reduceIte] at this; exact this
          · have := congrFun hm1 ⟨a.val - q_fin, by omega⟩
            simp only [QuantumState.splitAdd_apply, QuantumState.splitPrefix_apply,
              splitBlock_apply, Fin.val_castLE] at this
            convert this using 2; exact Fin.ext (by dsimp; omega)
          · by_cases haA : a.val < q_fin + wA
            · have hout_eq : outW lam = K lam + K lam * Q_cap lam := rfl
              have := congrFun hz1 ⟨a.val - (q_fin + outW lam), by omega⟩
              simp only [QuantumState.splitPrefix_apply, splitBlock_apply] at this
              convert this using 2; exact Fin.ext (by dsimp; omega)
            · have := congrFun hz2 ⟨a.val - wA, by omega⟩
              simp only [splitBlock_apply,
                show ¬ (a.val - wA < q_fin) by omega, ↓reduceIte] at this
              convert this using 2; exact Fin.ext (by dsimp; omega)
      by_cases hp : ∀ a : Fin M,
          (∀ i : Fin (K lam),
            ((srcIdx i).val * q_ct ≤ a.val → a.val < (srcIdx i).val * q_ct + q_ct →
              p.1 a = false) ∧
            (q_fin + K lam + i.val * Q_cap lam + q_ct ≤ a.val →
              a.val < q_fin + K lam + (i.val + 1) * Q_cap lam → p.1 a = false)) ∧
          (∀ (_h1 : q_fin ≤ a.val) (_h2 : a.val < q_fin + K lam),
            p.1 a = m ⟨a.val - q_fin, by omega⟩) ∧
          (q_fin + K lam + K lam * Q_cap lam ≤ a.val → p.1 a = false)
      · obtain ⟨hp1, hp2, hp3, hp4⟩ := (hpred_iff p.1).mp hp
        by_cases hq' : ∀ a : Fin M,
            (∀ i : Fin (K lam),
              ((srcIdx i).val * q_ct ≤ a.val → a.val < (srcIdx i).val * q_ct + q_ct →
                q.1 a = false) ∧
              (q_fin + K lam + i.val * Q_cap lam + q_ct ≤ a.val →
                a.val < q_fin + K lam + (i.val + 1) * Q_cap lam → q.1 a = false)) ∧
            (∀ (_h1 : q_fin ≤ a.val) (_h2 : a.val < q_fin + K lam),
              q.1 a = m ⟨a.val - q_fin, by omega⟩) ∧
            (q_fin + K lam + K lam * Q_cap lam ≤ a.val → q.1 a = false)
        · obtain ⟨hq1, hq2, hq3, hq4⟩ := (hpred_iff q.1).mp hq'
          change _ * ((if _ then (1 : ℂ) else 0) * (if _ then (1 : ℂ) else 0)) = _
          rw [ite_eq_left hp, ite_eq_left hq', ite_eq_left hp1, ite_eq_left hq1,
            ite_eq_left hp2, ite_eq_left hq2, ite_eq_left hp3, ite_eq_left hq3,
            ite_eq_left hp4, ite_eq_left hq4]
          ring
        · have hq_neg := mt (hpred_iff q.1).mpr hq'
          rw [ite_eq_right hq']
          by_cases h1 : (QuantumState.splitAdd (K lam) (K lam * Q_cap lam)
              (QuantumState.splitPrefix (A.inWidth_le lam (outW lam))
                (splitBlock hA_fit q.1).1).1).1 = m
          · by_cases h2 : ∀ i : Fin (K lam), ∀ a : Fin M,
                q_fin + K lam + i.val * Q_cap lam + q_ct ≤ a.val →
                a.val < q_fin + K lam + (i.val + 1) * Q_cap lam → q.1 a = false
            · by_cases h3 : (QuantumState.splitPrefix (A.inWidth_le lam (outW lam))
                  (splitBlock hA_fit q.1).1).2 = fun _ => false
              · have h4 : (splitBlock hA_fit q.1).2 ≠ fun _ => false :=
                  fun h4 => hq_neg ⟨h1, h2, h3, h4⟩
                rw [ite_eq_right h4]; ring
              · rw [ite_eq_right h3]; ring
            · rw [ite_eq_right h2]; ring
          · rw [ite_eq_right h1]; ring
      · have hp_neg := mt (hpred_iff p.1).mpr hp
        rw [ite_eq_right hp]
        by_cases h1 : (QuantumState.splitAdd (K lam) (K lam * Q_cap lam)
            (QuantumState.splitPrefix (A.inWidth_le lam (outW lam))
              (splitBlock hA_fit p.1).1).1).1 = m
        · by_cases h2 : ∀ i : Fin (K lam), ∀ a : Fin M,
              q_fin + K lam + i.val * Q_cap lam + q_ct ≤ a.val →
              a.val < q_fin + K lam + (i.val + 1) * Q_cap lam → p.1 a = false
          · by_cases h3 : (QuantumState.splitPrefix (A.inWidth_le lam (outW lam))
                (splitBlock hA_fit p.1).1).2 = fun _ => false
            · have h4 : (splitBlock hA_fit p.1).2 ≠ fun _ => false :=
                fun h4 => hp_neg ⟨h1, h2, h3, h4⟩
              rw [ite_eq_right h4]; ring
            · rw [ite_eq_right h3]; ring
          · rw [ite_eq_right h2]; ring
        · rw [ite_eq_right h1]; ring
    · rfl
  rw [QuantumInputQPT.evalBit_eq, QuantumInputQPT.evalBit_eq,
    QuantumInputQPT.eval_eq, QuantumInputQPT.eval_eq]
  dsimp only [fin, finProg]
  rw [hdec, ite_eq_left hguard]
  rw [ProbOracleComp.runWith_bind, runWith_prepareBitsAt q_fin (List.ofFn m) hprep_fit,
    PMF.pure_bind, ProbOracleComp.runWith_bind, hloop_eq, PMF.pure_bind, hsK_eq,
    runWith_shiftProgram_product hA_fit, PMF.map_comp, PMF.map_comp]
  have hlen_u : (encUnary lam).length = lam := by simp [encUnary_apply]
  generalize_proofs h1 h2
  revert h1 h2
  rw [hlen_u]
  intro _ _
  rw [PMF.map_comp]
  rfl

private theorem exists_qskeEFIHybridAdv (S : QSKE) (B : QSKEEFIBundle S) (A : QuantumInputQPT) :
    let K (lam : ℕ) : ℕ := B.L_sk lam + 10
    let pHyb (lam t : ℕ) : ℝ :=
      (((S.gen.eval (encUnary lam)).bind fun sk =>
        (PMF.uniformOfFintype (BitString (K lam))).bind fun m =>
          if hsk : sk.length ≤ B.L_sk lam then
            (pmfPi fun i : Fin (K lam) =>
              (S.enc.eval (encPair encBits encBits (sk, [if i.val < t then false else m i]))).map
                fun ct => ct.embedPrefix (B.enc_out_le lam sk _ hsk)).bind fun cts =>
              A.evalBit (encUnary lam) (efiState m cts)
          else PMF.pure false) true).toReal
    ∃ Adv : QSKEIndCpaAdversary, Adv.HasPolyResource false ∧
      ∀ (lam : ℕ) (b : Bool),
        (S.indCpaGame Adv lam b true).toReal =
          ((dyadicSize (K lam) : ℝ)⁻¹) *
            ∑ r : Fin (K lam), pHyb lam (if b then r.val + 1 else r.val) := by
  intro K pHyb
  let Q_cap := B.Q_cap
  have hK_pt : ComputableInPolyTime K encUnary encUnary := B.polyTime_L_sk.unary_add' (.const 10)
  obtain ⟨fin, hfin_eval, hfin_oor⟩ := exists_qskeEFIFinishQPT S B A
  let encSt := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encBits)))
  let decSt := Decoder.unary.pair (Decoder.unary.pair (Decoder.unary.pair
    (Decoder.unary.pair Decoder.bits)))
  let queryProg (p : List Bool × ℕ) : ProbComp (List Bool) :=
    if p.1.all id then do
      let lam := p.1.length
      let r ← ProbComp.sampleDyadicIndex (K lam)
      let m ← BitString.sampleList (K lam)
      let bit := if decide (r < K lam) then
        if decide (0 < r) then false else m.getD 1 false
      else false
      pure (encPair encBits encBits ([bit], encSt (lam, (1, (r, (0, m))))))
    else
      let st := decSt.decode p.1
      let lam := st.1
      let idx := st.2.1
      let r := st.2.2.1
      let q_saved := st.2.2.2.1
      let m := st.2.2.2.2
      let q_ct := if idx == 1 then p.2 else q_saved
      let bit := if decide (r < K lam) then
        if decide (idx < r) then false else m.getD (idx + 1) false
      else false
      pure (encPair encBits encBits ([bit], encSt (lam, (idx + 1, (r, (q_ct, m))))))
  have hquery_ppt : IsPPTOn (encPair encBits encUnary) encBits queryProg := by
    let e0 := encPair encBits encUnary
    have hx0 := ComputableInPolyTime.fst encBits encUnary
    have hq0 := ComputableInPolyTime.snd encBits encUnary
    have hall : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.all id) e0 encBool :=
      (ComputableInPolyTime.allWithEncoding (encA := encBool) (encL := encBits)
        (ComputableInPolyTime.snd encUnit encBool) (ComputableInPolyTime.const ())
        (ComputableInPolyTime.id' (encIn := encBits))).comp hx0
    have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
    have hbr1 : IsPPTOn e0 encBits
        (fun p => do
          let r ← ProbComp.sampleDyadicIndex (K p.1.length)
          let m ← BitString.sampleList (K p.1.length)
          let bit := if decide (r < K p.1.length) then
            if decide (0 < r) then false else m.getD 1 false
          else false
          pure (encPair encBits encBits ([bit], encSt (p.1.length, (1, (r, (0, m))))))) := by
      have hlam0 := ComputableInPolyTime.length_bits.comp hx0
      have hsR : IsPPTOn e0 encUnary (fun p => ProbComp.sampleDyadicIndex (K p.1.length)) :=
        isPPTOn_sampleDyadicIndex (hK_pt.comp hlam0)
      let e1 := encPair e0 encUnary
      have hp1 := ComputableInPolyTime.fst e0 encUnary
      have hr1 := ComputableInPolyTime.snd e0 encUnary
      have hlam1 := hlam0.comp hp1
      have hsM : IsPPTOn e1 encBits (fun u => BitString.sampleList (K u.1.1.length)) :=
        (hK_pt.comp hlam1).sampleList
      let e2 := encPair e1 encBits
      have hu2 := ComputableInPolyTime.fst e1 encBits
      have hm2 := ComputableInPolyTime.snd e1 encBits
      have hlam2 := hlam1.comp hu2
      have hr2 := hr1.comp hu2
      have hk2 := hK_pt.comp hlam2
      have hbit : ComputableInPolyTime
          (fun v : ((List Bool × ℕ) × ℕ) × List Bool =>
            if decide (v.1.2 < K v.1.1.1.length) then
              if decide (0 < v.1.2) then false else v.2.getD 1 false
            else false) e2 encBool :=
        (ComputableInPolyTime.unary_lt.comp (hr2.prod hk2)).ite
          ((ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hr2)).ite
            (.const false)
            (ComputableInPolyTime.bitsGetDWithInput hm2 (.const 1) false))
          (.const false)
      have hst : ComputableInPolyTime
          (fun v : ((List Bool × ℕ) × ℕ) × List Bool =>
            encSt (v.1.1.1.length, (1, (v.1.2, (0, v.2))))) e2 encBits :=
        ComputableInPolyTime.encoding_comp
          (hlam2.prod ((ComputableInPolyTime.const 1).prod
            (hr2.prod ((ComputableInPolyTime.const 0).prod hm2))))
      have hout : IsPPTOn e2 encBits
          (fun v => pure (encPair encBits encBits
            ([if decide (v.1.2 < K v.1.1.1.length) then
                if decide (0 < v.1.2) then false else v.2.getD 1 false
              else false],
             encSt (v.1.1.1.length, (1, (v.1.2, (0, v.2))))))) :=
        (ComputableInPolyTime.encoding_comp ((hsing.comp hbit).prod hst)).isPPTOn
      exact hsR.bind_with (hsM.bind_with hout)
    have hbr2 : IsPPTOn e0 encBits
        (fun p =>
          let st := decSt.decode p.1
          let q_ct := if st.2.1 == 1 then p.2 else st.2.2.2.1
          let bit := if decide (st.2.2.1 < K st.1) then
            if decide (st.2.1 < st.2.2.1) then false else st.2.2.2.2.getD (st.2.1 + 1) false
          else false
          pure (encPair encBits encBits
            ([bit], encSt (st.1, (st.2.1 + 1, (st.2.2.1, (q_ct, st.2.2.2.2))))))) := by
      have hst := decSt.computableInPolyTime.comp hx0
      have hlam := (ComputableInPolyTime.fst encUnary _).comp hst
      have hidx := (ComputableInPolyTime.fst encUnary _).comp
        ((ComputableInPolyTime.snd encUnary _).comp hst)
      have hr := (ComputableInPolyTime.fst encUnary _).comp
        ((ComputableInPolyTime.snd encUnary _).comp
          ((ComputableInPolyTime.snd encUnary _).comp hst))
      have hqs := (ComputableInPolyTime.fst encUnary _).comp
        ((ComputableInPolyTime.snd encUnary _).comp
          ((ComputableInPolyTime.snd encUnary _).comp
            ((ComputableInPolyTime.snd encUnary _).comp hst)))
      have hm := (ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.snd encUnary _).comp
          ((ComputableInPolyTime.snd encUnary _).comp
            ((ComputableInPolyTime.snd encUnary _).comp hst)))
      have hk := hK_pt.comp hlam
      have hqct := (ComputableInPolyTime.unary_beq' hidx (.const 1)).ite hq0 hqs
      have hbit := (ComputableInPolyTime.unary_lt.comp (hr.prod hk)).ite
        ((ComputableInPolyTime.unary_lt.comp (hidx.prod hr)).ite
          (.const false)
          (ComputableInPolyTime.bitsGetDWithInput hm (hidx.unary_add' (.const 1)) false))
        (.const false)
      have hstOut := ComputableInPolyTime.encoding_comp
        (hlam.prod ((hidx.unary_add' (.const 1)).prod (hr.prod (hqct.prod hm))))
      exact (ComputableInPolyTime.encoding_comp ((hsing.comp hbit).prod hstOut)).isPPTOn
    exact (IsPPTOn.cond hall hbr1 hbr2).congr fun p => rfl
  let chooseProg (p : List Bool × ℕ) : ProbComp (List Bool) :=
    let st := decSt.decode p.1
    let lam := st.1
    let r := st.2.2.1
    let m := st.2.2.2.2
    let m0 := [if decide (r < K lam) then m.getD r false else false]
    pure (encPair encBits (encPair encBits encBits) (m0, ([false], p.1)))
  have hchoose_ppt : IsPPTOn (encPair encBits encUnary) encBits chooseProg := by
    let e0 := encPair encBits encUnary
    have hx0 := ComputableInPolyTime.fst encBits encUnary
    have hst := decSt.computableInPolyTime.comp hx0
    have hlam := (ComputableInPolyTime.fst encUnary _).comp hst
    have hr := (ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.snd encUnary _).comp hst))
    have hm := (ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.snd encUnary _).comp
          ((ComputableInPolyTime.snd encUnary _).comp hst)))
    have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
    have hbit := (ComputableInPolyTime.unary_lt.comp (hr.prod (hK_pt.comp hlam))).ite
      (ComputableInPolyTime.bitsGetDWithInput hm hr false)
      (.const false)
    exact (ComputableInPolyTime.encoding_comp
      ((hsing.comp hbit).prod
        (ComputableInPolyTime.encoding_comp
          ((ComputableInPolyTime.const [false]).prod hx0)))).isPPTOn
  let Adv : QSKEIndCpaAdversary :=
    { q₁ := fun lam => B.L_sk lam + 9
      q₂ := fun _ => 0
      polyTime_q₁ := B.polyTime_L_sk.unary_add' (.const 9)
      polyTime_q₂ := ComputableInPolyTime.const 0
      queryStep := QuantumChannelQPT.ofProbCompWithQ queryProg hquery_ppt
      chooseChallenge := QuantumChannelQPT.ofProbCompWithQ chooseProg hchoose_ppt
      finish := fin }
  refine ⟨Adv, hasPolyResource_qskeEFIHybridAdv B.L_sk B.polyTime_L_sk fin hquery_ppt hchoose_ppt,
    fun lam b => ?_⟩
  have hgame_pmf :
        S.indCpaGame Adv lam b =
          (PMF.uniformOfFintype (Fin (dyadicSize (K lam)))).bind fun rIdx =>
            if hr : rIdx.val < K lam then
              (S.gen.eval (encUnary lam)).bind fun sk =>
                (PMF.uniformOfFintype (BitString (K lam))).bind fun m =>
                  if hsk : sk.length ≤ B.L_sk lam then
                    (pmfPi fun i : Fin (K lam) =>
                      (S.enc.eval (encPair encBits encBits (sk,
                        [if i.val < (if b then rIdx.val +
                          1 else rIdx.val) then false else m i]))).map
                        fun ct => ct.embedPrefix (B.enc_out_le lam sk _ hsk)).bind fun cts =>
                      A.evalBit (encUnary lam) (efiState m cts)
                  else PMF.pure false
            else PMF.pure false := by
      rw [QSKEScheme.indCpaGame_eq]
      -- Swap `sk` inside `rIdx` on RHS using `PMF.bind_comm`.
      have hrhs_comm :
          ((PMF.uniformOfFintype (Fin (dyadicSize (K lam)))).bind fun rIdx =>
            if hr : rIdx.val < K lam then
              (S.gen.eval (encUnary lam)).bind fun sk =>
                (PMF.uniformOfFintype (BitString (K lam))).bind fun m =>
                  if hsk : sk.length ≤ B.L_sk lam then
                    (pmfPi fun i : Fin (K lam) =>
                      (S.enc.eval (encPair encBits encBits (sk,
                        [if i.val < (if b then rIdx.val +
                          1 else rIdx.val) then false else m i]))).map
                        fun ct => ct.embedPrefix (B.enc_out_le lam sk _ hsk)).bind fun cts =>
                      A.evalBit (encUnary lam) (efiState m cts)
                  else PMF.pure false
            else PMF.pure false) =
          (S.gen.eval (encUnary lam)).bind fun sk =>
            (PMF.uniformOfFintype (Fin (dyadicSize (K lam)))).bind fun rIdx =>
              if hr : rIdx.val < K lam then
                (PMF.uniformOfFintype (BitString (K lam))).bind fun m =>
                  if hsk : sk.length ≤ B.L_sk lam then
                    (pmfPi fun i : Fin (K lam) =>
                      (S.enc.eval (encPair encBits encBits (sk,
                        [if i.val < (if b then rIdx.val +
                          1 else rIdx.val) then false else m i]))).map
                        fun ct => ct.embedPrefix (B.enc_out_le lam sk _ hsk)).bind fun cts =>
                      A.evalBit (encUnary lam) (efiState m cts)
                  else PMF.pure false
              else PMF.pure false := by
        rw [PMF.bind_comm]
        congr 1; funext rIdx
        by_cases hr : rIdx.val < K lam
        · simp [hr]
        · simp [hr, PMF.bind_const]
      rw [hrhs_comm]
      refine pmf_bind_congr_support _ _ _ fun sk hsk_s => ?_
      have hsk : sk.length ≤ B.L_sk lam := B.sk_bound lam sk hsk_s
      let q_ct := S.enc.outWidth (encPair encBits encBits (sk, [false])).length
      have hq_eq (bit : Bool) : S.enc.outWidth (encPair encBits encBits (sk, [bit])).length =
        q_ct := by
        dsimp only [q_ct]; congr 1; simp [encBits_apply]
      have hq_cap : q_ct ≤ Q_cap lam := B.enc_out_le lam sk false hsk
      let encRaw (bit : Bool) : PMF (QuantumState q_ct) :=
        (S.enc.eval (encPair encBits encBits (sk, [bit]))).map fun ct => ct.cast (hq_eq bit)
      let qBit (r : ℕ) (m : BitString (K lam)) (idx : ℕ) : Bool :=
        if decide (r < K lam) then
          if decide (idx < r) then false else (List.ofFn m).getD (idx + 1) false
        else false
      -- Evaluate `bindIterate (t + 1)` for all `t : ℕ`.
      have hiter_pos : ∀ t : ℕ,
          bindIterate (t + 1) (S.oracleStep Adv.queryStep sk)
              (encUnary lam, ⟨0, QuantumState.zero 0⟩) =
            (PMF.uniformOfFintype (Fin (dyadicSize (K lam)))).bind fun rIdx =>
              (PMF.uniformOfFintype (BitString (K lam))).bind fun m =>
                (pmfPi fun j : Fin (t + 1) => encRaw (qBit rIdx.val m j.val)).map fun cts =>
                  (encSt (lam, (t + 1, (rIdx.val, (if t = 0 then 0 else q_ct, List.ofFn m)))),
                    ⟨(t + 1) * q_ct, QuantumState.tensorTuple cts⟩) := by
        intro t
        induction t with
        | zero =>
          rw [bindIterate_succ, bindIterate_zero, PMF.pure_bind]
          dsimp only [QSKEScheme.oracleStep_eq, Adv]
          have hst := congrArg
            (fun μ => μ.bind fun p : List Bool × (n : ℕ) × QuantumState n =>
              (S.enc.eval (encPair encBits encBits (sk, unframe p.1))).map fun ct =>
                (dropFrame p.1, (⟨_, p.2.2.tensor ct⟩ : (n : ℕ) × QuantumState n)))
            (QuantumChannelQPT.eval_ofProbCompWithQ_sigma queryProg hquery_ppt (encUnary lam)
              (QuantumState.zero 0))
          simp only [PMF.bind_map, Function.comp_def] at hst
          rw [hst]
          dsimp only [queryProg]
          rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
            ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_bind]
          congr 1; funext rIdx
          dsimp only [Function.comp_apply]
          rw [ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList, PMF.bind_map,
            PMF.bind_bind]
          congr 1; funext m
          dsimp only [Function.comp_apply]
          rw [ProbComp.eval_pure, PMF.pure_bind, unframe_encPair_encBits, dropFrame_encPair_encBits]
          have hpi1 : (pmfPi fun j : Fin 1 => encRaw (qBit rIdx.val m j.val)) =
              (encRaw (qBit rIdx.val m 0)).map fun ct (_ : Fin 1) => ct := by
            ext v
            rw [pmfPi_apply, PMF.map_apply, Fin.prod_univ_one, tsum_eq_single (v 0)]
            · simp [funext_iff, Fin.forall_fin_one]
            · intro a ha; rw [ite_eq_right]; intro heq; exact ha (congrFun heq 0).symm
          rw [hpi1, PMF.map_comp]
          dsimp only [encRaw, qBit]
          rw [PMF.map_comp]
          congr 1; funext ct
          dsimp only [Function.comp_apply]
          refine Prod.ext rfl ?_
          have h1 : (QuantumState.zero 0).tensor (ct.cast (hq_eq _)) =
              ((QuantumState.zero 0).tensor ct).cast (by rw [hq_eq]) := by
            apply QuantumState.ext; ext u v
            rw [QuantumState.cast_density, QuantumState.tensor_density, QuantumState.tensor_density,
              Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
              Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
              QuantumState.cast_density]
            have h0 (z : Fin 0 → Bool) : z = fun _ => false := funext fun j => Fin.elim0 j
            simp only [QuantumState.zero_density, pureState_apply, ket_apply, h0, ↓reduceIte,
              star_one, mul_one, one_mul]
            congr 1
          have h2 : QuantumState.tensorTuple (fun _ : Fin 1 => ct.cast (hq_eq _)) =
              ((QuantumState.zero 0).tensor (ct.cast (hq_eq _))).cast (by simp) := by
            apply QuantumState.ext; ext u v
            rw [tensorTuple_density, QuantumState.cast_density, QuantumState.tensor_density,
              Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
              Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply,
              ket_apply, Fin.prod_univ_one]
            have h0 (z : Fin 0 → Bool) : z = fun _ => false := funext fun j => Fin.elim0 j
            simp only [h0, ↓reduceIte, star_one, mul_one, one_mul]
            congr 1 <;> funext j <;> simp only [QuantumState.splitAdd_apply,
              Function.comp_apply] <;> exact congrArg _ (Fin.ext (by simp))
          rw [h2, h1, sigma_mk_cast, sigma_mk_cast]
        | succ t ih =>
          rw [bindIterate_succ, ih, PMF.bind_bind]
          congr 1; funext rIdx
          rw [PMF.bind_bind]
          congr 1; funext m
          rw [PMF.bind_map]
          conv_rhs => rw [pmfPi_snoc, PMF.map_bind]
          congr 1; funext cts
          dsimp only [Function.comp_apply, QSKEScheme.oracleStep_eq, Adv]
          have hst := congrArg
            (fun μ => μ.bind fun p : List Bool × (n : ℕ) × QuantumState n =>
              (S.enc.eval (encPair encBits encBits (sk, unframe p.1))).map fun ct =>
                (dropFrame p.1, (⟨_, p.2.2.tensor ct⟩ : (n : ℕ) × QuantumState n)))
            (QuantumChannelQPT.eval_ofProbCompWithQ_sigma queryProg hquery_ppt
              (encSt (lam, (t + 1, (rIdx.val, (if t = 0 then 0 else q_ct, List.ofFn m)))))
              (QuantumState.tensorTuple cts))
          simp only [PMF.bind_map, Function.comp_def] at hst
          rw [hst]
          dsimp only [queryProg, encSt]
          rw [all_id_encPair, ite_eq_right Bool.false_ne_true, decSt.decode_enc,
            ProbComp.eval_pure, PMF.pure_bind, unframe_encPair_encBits, dropFrame_encPair_encBits]
          dsimp only [encRaw, qBit]
          rw [PMF.map_comp, PMF.map_comp]
          congr 1; funext ct
          dsimp only [Function.comp_apply, Fin.val_last]
          refine Prod.ext (by cases t <;> simp) ?_
          have hsnoc_init :
              (fun i : Fin (t + 1) =>
                Fin.snoc (α := fun _ => QuantumState q_ct) cts (ct.cast (hq_eq _)) i.castSucc) =
              cts := by
            funext i; simp [Fin.snoc_castSucc]
          have hsnoc_last :
              Fin.snoc (α := fun _ => QuantumState q_ct) cts (ct.cast (hq_eq _))
                (Fin.last (t + 1)) = ct.cast (hq_eq _) := by simp [Fin.snoc_last]
          dsimp only
          conv_rhs => rw [QuantumState.tensorTuple_succ, hsnoc_init, hsnoc_last]
          have h1 : (QuantumState.tensorTuple cts).tensor (ct.cast (hq_eq _)) =
              ((QuantumState.tensorTuple cts).tensor ct).cast (by rw [hq_eq]) := by
            apply QuantumState.ext; ext u v
            rw [QuantumState.cast_density, QuantumState.tensor_density, QuantumState.tensor_density,
              Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
              Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
              QuantumState.cast_density]
            congr 1
          rw [h1, sigma_mk_cast, sigma_mk_cast]
      have hq1_eq : Adv.q₁ lam = (B.L_sk lam + 8) + 1 := rfl
      rw [hq1_eq, hiter_pos (B.L_sk lam + 8), PMF.bind_bind]
      congr 1; funext rIdx
      have hK_eq : (B.L_sk lam + 8) + 1 = K lam - 1 := rfl
      have hne0 : B.L_sk lam + 8 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, hK_eq]
      -- Now evaluate `chooseChallenge` + `ctStar` + `finish`!
      have hch_eval (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
          ((QuantumChannelQPT.ofProbCompWithQ chooseProg hchoose_ppt).eval x ρ).bind
            (fun ⟨chOut, ρc⟩ =>
              let m₀ := unframe chOut; let rest := dropFrame chOut
              let m₁ := unframe rest; let cls' := dropFrame rest
              if m₀.length = m₁.length then
                (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
                  (bindIterate 0 (S.oracleStep Adv.queryStep sk) (cls', ⟨_, ρc.tensor ctStar⟩)).bind
                    fun st2 => fin.evalBit st2.1 st2.2.2
              else PMF.pure false) =
          (ProbComp.eval (chooseProg (x, q))).bind fun chOut =>
            let m₀ := unframe chOut; let rest := dropFrame chOut
            let m₁ := unframe rest; let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
                fin.evalBit cls' (ρ.tensor ctStar)
            else PMF.pure false := by
        have h := congrArg
          (fun μ => μ.bind fun p : List Bool × (n : ℕ) × QuantumState n =>
            let m₀ := unframe p.1; let rest := dropFrame p.1
            let m₁ := unframe rest; let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
                (bindIterate 0 (S.oracleStep Adv.queryStep sk)
                  (cls', ⟨_, p.2.2.tensor ctStar⟩)).bind fun st2 => fin.evalBit st2.1 st2.2.2
            else PMF.pure false)
          (QuantumChannelQPT.eval_ofProbCompWithQ_sigma chooseProg hchoose_ppt x ρ)
        simp only [PMF.bind_map, Function.comp_def, bindIterate_zero, PMF.pure_bind] at h ⊢
        exact h
      by_cases hr : rIdx.val < K lam
      · rw [dite_eq_left hr, PMF.bind_bind]
        congr 1; funext m
        rw [dite_eq_left hsk, PMF.bind_map]
        let rStar : Fin (K lam) := ⟨rIdx.val, hr⟩
        let t_hyb := if b then rIdx.val + 1 else rIdx.val
        let targetBit (i : Fin (K lam)) : Bool := if i.val < t_hyb then false else m i
        -- Reindex `pmfPi` on `Fin (K lam)` via `initEquiv` matching `initCts`!
        let initIdx (j : Fin (K lam)) : Fin (K lam) :=
          if j.val < rStar.val then ⟨j.val, j.isLt⟩
          else if h2 : j.val + 1 < K lam then ⟨j.val + 1, h2⟩
          else rStar
        have hinit_inj : Function.Injective initIdx := by
          intro a b' hab
          have hval := congrArg Fin.val hab
          have ha := a.isLt; have hb' := b'.isLt; have hr' := rStar.isLt
          dsimp only [initIdx] at hval
          split_ifs at hval <;> apply Fin.ext <;> (try dsimp at hval) <;> omega
        let initEquiv : Fin (K lam) ≃ Fin (K lam) :=
          Equiv.ofBijective initIdx (Finite.injective_iff_bijective.mp hinit_inj)
        have htriple (a b0 c : List Bool) :
            unframe (encPair encBits (encPair encBits encBits) (a, (b0, c))) = a ∧
            unframe (dropFrame (encPair encBits (encPair encBits encBits) (a, (b0, c)))) = b0 ∧
            dropFrame (dropFrame (encPair encBits (encPair encBits encBits) (a, (b0, c)))) = c := by
          simp only [encPair_apply, encBits_apply, unframe_frame_append, dropFrame_frame_append,
            and_self]
        -- Step 1: rewrite LHS `cts_pre` + `ctStar` as a `pmfPi` over `Fin (K lam)`!
        have hstep_ch (cts_pre : Fin (K lam - 1) → QuantumState q_ct) :
            ((Adv.chooseChallenge.eval
                (encSt (lam, (K lam - 1, (rIdx.val, (q_ct, List.ofFn m)))))
                (QuantumState.tensorTuple cts_pre)).bind fun ⟨chOut, ρc⟩ =>
              let m₀ := unframe chOut; let rest := dropFrame chOut
              let m₁ := unframe rest; let cls' := dropFrame rest
              if m₀.length = m₁.length then
                (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
                  (bindIterate 0 (S.oracleStep Adv.queryStep sk) (cls', ⟨_, ρc.tensor ctStar⟩)).bind
                    fun st2 => fin.evalBit st2.1 st2.2.2
              else PMF.pure false) =
            (encRaw (targetBit rStar)).bind fun ctStar =>
              A.evalBit (encUnary lam) (efiState m fun i =>
                (Fin.snoc (α := fun _ => QuantumState q_ct)
                  (fun j : Fin (K lam - 1) => cts_pre j) ctStar
                  (finCongr rfl (initEquiv.symm i))).embedPrefix hq_cap) := by
          dsimp only [Adv]
          rw [hch_eval]
          dsimp only [chooseProg]
          rw [decSt.decode_enc, ProbComp.eval_pure, PMF.pure_bind]
          dsimp only
          have ht := htriple
            [if decide (rIdx.val < K lam) then (List.ofFn m).getD rIdx.val false else false]
            [false] (encSt (lam, (K lam - 1, (rIdx.val, (q_ct, List.ofFn m)))))
          rw [ht.1, ht.2.1, ht.2.2]
          simp only [List.length_singleton, ↓reduceIte]
          have hbit_ch : (if b then [false] else [if decide (rIdx.val < K lam) then
              (List.ofFn m).getD rIdx.val false else false]) = [targetBit rStar] := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, hr, decide_true, targetBit, t_hyb, rStar,
                lt_irrefl]
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hr), List.getElem_ofFn,
                Option.getD_some]
            · simp [targetBit, t_hyb, rStar]
          rw [hbit_ch]
          dsimp only [encRaw]
          rw [PMF.bind_map]
          congr 1; funext ctStar
          dsimp only [Function.comp_apply]
          let allCts : Fin (K lam) → QuantumState q_ct := fun i =>
            Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre (ctStar.cast (hq_eq _))
              (finCongr rfl (initEquiv.symm i))
          have hfin_eq := hfin_eval lam q_ct rStar m allCts hq_cap
          have hten_eq :
              (QuantumState.tensorTuple cts_pre).tensor ctStar =
              (QuantumState.tensorTuple (fun j : Fin (K lam) =>
                if j.val < rStar.val then allCts ⟨j.val, j.isLt⟩
                else if h2 : j.val + 1 < K lam then allCts ⟨j.val + 1, h2⟩
                else allCts rStar)).cast (by
                  rw [hq_eq]; dsimp [K]; ring) := by
            have hK_succ : K lam = (K lam - 1) + 1 := rfl
            have hall_init : ∀ j : Fin (K lam),
                (if j.val < rStar.val then allCts ⟨j.val, j.isLt⟩
                 else if h2 : j.val + 1 < K lam then allCts ⟨j.val + 1, h2⟩
                 else allCts rStar) =
                Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre (ctStar.cast (hq_eq _))
                  (finCongr hK_succ j) := by
              intro j
              have hj : (if j.val < rStar.val then allCts ⟨j.val, j.isLt⟩
                  else if h2 : j.val + 1 < K lam then allCts ⟨j.val + 1, h2⟩
                  else allCts rStar) = allCts (initEquiv j) := by
                dsimp only [initEquiv, Equiv.ofBijective_apply, initIdx]
                split_ifs <;> rfl
              rw [hj]
              dsimp only [allCts]
              rw [Equiv.symm_apply_apply]
            simp_rw [hall_init]
            have hcast_tuple :
                QuantumState.tensorTuple (fun j : Fin (K lam) =>
                  Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre (ctStar.cast (hq_eq _))
                    (finCongr hK_succ j)) =
                (QuantumState.tensorTuple (Fin.snoc (α := fun _ => QuantumState q_ct)
                  cts_pre (ctStar.cast (hq_eq _)))).cast (by rw [← hK_succ]) := rfl
            have hinit : (fun i : Fin (K lam - 1) =>
                Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre (ctStar.cast (hq_eq _))
                  i.castSucc) = cts_pre := by
              funext i; simp [Fin.snoc_castSucc]
            have hlast : Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre (ctStar.cast (hq_eq _))
                (Fin.last (K lam - 1)) = ctStar.cast (hq_eq _) := by simp [Fin.snoc_last]
            have hcc : ∀ {q1 q2 q3 : ℕ} (h12 : q1 = q2) (h23 : q2 = q3) (ρ : QuantumState q1),
                (ρ.cast h12).cast h23 = ρ.cast (h12.trans h23) := by
              intro q1 q2 q3 h12 h23 ρ; subst h12; subst h23; rfl
            have hten_cast : ∀ {a b1 b2 c : ℕ} (hb : b1 = b2) (hc : a + b2 = c) (hd : c = a + b1)
                (ρ₁ : QuantumState a) (ρ₂ : QuantumState b1),
                ρ₁.tensor ρ₂ = ((ρ₁.tensor (ρ₂.cast hb)).cast hc).cast hd := by
              intro a b1 b2 c hb hc hd ρ₁ ρ₂; subst hb; subst hc; rfl
            rw [hcast_tuple]
            conv_rhs => rw [QuantumState.tensorTuple_succ, hinit, hlast]
            rw [hcc]
            exact hten_cast _ _ _ _ _
          rw [hten_eq, QuantumInputQPT.evalBit_cast]
          exact hfin_eq
        trans ((pmfPi fun j : Fin (K lam - 1) => encRaw (qBit rIdx.val m j.val)).bind
          fun cts_pre =>
            (encRaw (targetBit rStar)).bind fun ctStar =>
              A.evalBit (encUnary lam) (efiState m fun i =>
                (Fin.snoc (α := fun _ => QuantumState q_ct)
                  (fun j : Fin (K lam - 1) => cts_pre j) ctStar
                  (finCongr rfl (initEquiv.symm i))).embedPrefix hq_cap))
        · congr 1; funext cts_pre; exact hstep_ch cts_pre
        -- Combine `(pmfPi on K-1)` and `encRaw (targetBit rStar)` via `pmfPi_snoc` + `initEquiv`!
        have hqBit_eq (j : Fin (K lam - 1)) :
            qBit rIdx.val m j.val = targetBit (initEquiv ⟨j.val, by omega⟩) := by
          dsimp only [qBit, targetBit, initEquiv, Equiv.ofBijective_apply, initIdx, t_hyb, rStar]
          simp only [hr, decide_true, ↓reduceIte]
          by_cases hj : j.val < rIdx.val
          · have hlt : j.val < (if b then rIdx.val + 1 else rIdx.val) := by
              cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            simp [hj, hlt]
          · have hj1 : j.val + 1 < K lam := by have := j.isLt; dsimp [K] at *; omega
            have hnot : ¬ (j.val + 1 < (if b then rIdx.val + 1 else rIdx.val)) := by
              cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte, hj1, ↓reduceDIte, hnot]
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hj1), List.getElem_ofFn,
              Option.getD_some]
        have hpi_comb :
            ((pmfPi fun j : Fin (K lam - 1) => encRaw (qBit rIdx.val m j.val)).bind fun cts_pre =>
              (encRaw (targetBit rStar)).map fun ctStar =>
                fun i : Fin (K lam) =>
                  Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre ctStar
                    (finCongr rfl (initEquiv.symm i))) =
            pmfPi fun i : Fin (K lam) => encRaw (targetBit i) := by
          ext v
          have hK_succ : K lam = (K lam - 1) + 1 := rfl
          have hsnoc_eq := congrFun (congrArg DFunLike.coe (pmfPi_snoc (K := K lam - 1)
            (fun j : Fin ((K lam - 1) +
              1) => encRaw (targetBit (initEquiv (finCongr hK_succ.symm j))))))
            (fun j => v (initEquiv (finCongr hK_succ.symm j)))
          have hL :
              ((pmfPi fun j : Fin (K lam - 1) => encRaw (qBit rIdx.val m j.val)).bind fun cts_pre =>
                (encRaw (targetBit rStar)).map fun ctStar =>
                  fun i : Fin (K lam) =>
                    Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre ctStar
                      (finCongr hK_succ (initEquiv.symm i))) v =
              ((pmfPi fun j : Fin (K lam - 1) =>
                  encRaw (targetBit (initEquiv (finCongr hK_succ.symm j.castSucc)))).bind
                fun cts_pre =>
                  (encRaw (targetBit (initEquiv (finCongr hK_succ.symm (Fin.last (K lam -
                    1)))))).map
                    fun ctStar => Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre ctStar)
                (fun j => v (initEquiv (finCongr hK_succ.symm j))) := by
            have h1 : (fun j : Fin (K lam - 1) => encRaw (qBit rIdx.val m j.val)) =
                fun j : Fin (K lam - 1) =>
                  encRaw (targetBit (initEquiv (finCongr hK_succ.symm j.castSucc))) := by
              funext j; exact congrArg encRaw (hqBit_eq j)
            have h2 : targetBit rStar =
                targetBit (initEquiv (finCongr hK_succ.symm (Fin.last (K lam - 1)))) := by
              congr 1
              dsimp only [initEquiv, Equiv.ofBijective_apply, initIdx, finCongr, Equiv.coe_fn_mk,
                Fin.val_last]
              have hlt1 : ¬ (K lam - 1 < rStar.val) := by have := rStar.isLt; omega
              have hlt2 : ¬ (K lam - 1 + 1 < K lam) := by omega
              simp [hlt1, hlt2]
            rw [h1, h2, PMF.bind_apply, PMF.bind_apply]
            refine tsum_congr fun cts_pre => ?_
            congr 1
            rw [PMF.map_apply, PMF.map_apply]
            refine tsum_congr fun ctStar => ?_
            have hiff :
                (v = fun i : Fin (K lam) =>
                  Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre ctStar
                    (finCongr hK_succ (initEquiv.symm i))) ↔
                ((fun j => v (initEquiv (finCongr hK_succ.symm j))) =
                  Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre ctStar) := by
              constructor
              · intro heq; funext j
                rw [heq]; dsimp only
                rw [Equiv.symm_apply_apply]
                exact congrArg (Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre ctStar)
                  (Fin.ext rfl)
              · intro heq; funext i
                have h := congrFun heq (finCongr hK_succ (initEquiv.symm i))
                have hfc : finCongr hK_succ.symm (finCongr hK_succ (initEquiv.symm i)) =
                    initEquiv.symm i := Fin.ext rfl
                rw [hfc, Equiv.apply_symm_apply] at h
                exact h
            by_cases hP : v = fun i : Fin (K lam) =>
                Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre ctStar
                  (finCongr hK_succ (initEquiv.symm i))
            · rw [ite_eq_left hP, ite_eq_left (hiff.mp hP)]
            · rw [ite_eq_right hP, ite_eq_right (mt hiff.mpr hP)]
          rw [hL, ← hsnoc_eq, pmfPi_apply, pmfPi_apply]
          let eAll : Fin ((K lam - 1) + 1) ≃ Fin (K lam) :=
            (finCongr hK_succ.symm).trans initEquiv
          exact Equiv.prod_comp eAll (fun i => encRaw (targetBit i) (v i))
        have hbind_eq :
            ((pmfPi fun j : Fin (K lam - 1) => encRaw (qBit rIdx.val m j.val)).bind fun cts_pre =>
              (encRaw (targetBit rStar)).bind fun ctStar =>
                A.evalBit (encUnary lam) (efiState m fun i =>
                  (Fin.snoc (α := fun _ => QuantumState q_ct) cts_pre ctStar
                    (finCongr rfl (initEquiv.symm i))).embedPrefix hq_cap)) =
            ((pmfPi fun i : Fin (K lam) => encRaw (targetBit i)).bind fun cts =>
              A.evalBit (encUnary lam) (efiState m fun i => (cts i).embedPrefix hq_cap)) := by
          rw [← hpi_comb, PMF.bind_bind]
          congr 1; funext cts_pre
          conv_rhs => rw [PMF.bind_map]
          rfl
        rw [hbind_eq]
        -- Finally push `embedPrefix hq_cap` inside `pmfPi` to match `B.enc_out_le`!
        have hemp_pi :
            ((pmfPi fun i : Fin (K lam) => encRaw (targetBit i)).map fun cts i =>
              (cts i).embedPrefix hq_cap) =
            pmfPi fun i : Fin (K lam) =>
              (S.enc.eval (encPair encBits encBits (sk, [targetBit i]))).map
                fun ct => ct.embedPrefix (B.enc_out_le lam sk _ hsk) := by
          have hemb_cast_gen {q1 q2 q3 : ℕ} (heq : q1 = q2) (h23 : q2 ≤ q3)
              (ct : QuantumState q1) :
              (ct.cast heq).embedPrefix h23 = ct.embedPrefix (heq ▸ h23) := by
            subst heq; rfl
          have hemb_cast (bit : Bool) (ct : QuantumState (S.enc.outWidth
              (encPair encBits encBits (sk, [bit])).length)) :
              (ct.cast (hq_eq bit)).embedPrefix hq_cap =
                ct.embedPrefix (B.enc_out_le lam sk bit hsk) :=
            hemb_cast_gen (hq_eq bit) hq_cap ct
          have hfac (i : Fin (K lam)) :
              (encRaw (targetBit i)).map (fun ct => ct.embedPrefix hq_cap) =
              (S.enc.eval (encPair encBits encBits (sk, [targetBit i]))).map
                fun ct => ct.embedPrefix (B.enc_out_le lam sk (targetBit i) hsk) := by
            dsimp only [encRaw]; rw [PMF.map_comp]; congr 1; funext ct; exact hemb_cast _ ct
          have hmap_pi : ∀ {N' : ℕ} (f : Fin N' → PMF (QuantumState q_ct)),
              (pmfPi f).map (fun cts i => (cts i).embedPrefix hq_cap) =
              pmfPi fun i => (f i).map (fun ct => ct.embedPrefix hq_cap) := by
            intro N'
            induction N' with
            | zero =>
              intro f; simp only [pmfPi_zero, pmf_map_pure]; congr 1; funext i; exact Fin.elim0 i
            | succ N' ih =>
              intro f
              simp only [pmfPi_succ, PMF.map_bind, PMF.bind_map]
              congr 1; funext x
              rw [← ih (fun i => f i.succ), PMF.map_comp]
              dsimp only [Function.comp_apply]
              rw [PMF.map_comp]
              congr 1; funext g; funext i
              refine Fin.cases ?_ (fun j => ?_) i <;> simp
          rw [hmap_pi]
          congr 1; funext i; exact hfac i
        rw [← hemp_pi, PMF.bind_map]
        rfl
      · -- Out-of-range `rIdx.val ≥ K lam`: `fin` guard fails, returning `PMF.pure false`!
        rw [dite_eq_right hr]
        have htriple (a b0 c : List Bool) :
            unframe (encPair encBits (encPair encBits encBits) (a, (b0, c))) = a ∧
            unframe (dropFrame (encPair encBits (encPair encBits encBits) (a, (b0, c)))) = b0 ∧
            dropFrame (dropFrame (encPair encBits (encPair encBits encBits) (a, (b0, c)))) = c := by
          simp only [encPair_apply, encBits_apply, unframe_frame_append, dropFrame_frame_append,
            and_self]
        have hconst : ∀ m : BitString (K lam),
            ((pmfPi fun j : Fin (K lam - 1) => encRaw (qBit rIdx.val m j.val)).map fun cts =>
              (encSt (lam, (K lam - 1, (rIdx.val, (q_ct, List.ofFn m)))),
                (⟨(K lam - 1) * q_ct, QuantumState.tensorTuple cts⟩ :
                  (n : ℕ) × QuantumState n))).bind
              (fun st1 =>
                (Adv.chooseChallenge.eval st1.1 st1.2.2).bind fun ⟨chOut, ρc⟩ =>
                  let m₀ := unframe chOut; let rest := dropFrame chOut
                  let m₁ := unframe rest; let cls' := dropFrame rest
                  if m₀.length = m₁.length then
                    (S.enc.eval (encPair encBits encBits (sk,
                      if b then m₁ else m₀))).bind fun ctStar =>
                      (bindIterate 0 (S.oracleStep Adv.queryStep sk) (cls', ⟨_,
                        ρc.tensor ctStar⟩)).bind
                        fun st2 => fin.evalBit st2.1 st2.2.2
                  else PMF.pure false) = PMF.pure false := by
          intro m
          rw [PMF.bind_map]
          trans ((pmfPi fun j : Fin (K lam - 1) => encRaw (qBit rIdx.val m j.val)).bind fun _ =>
            PMF.pure false)
          · congr 1; funext cts
            dsimp only [Function.comp_apply, Adv]
            rw [hch_eval]
            dsimp only [chooseProg]
            rw [decSt.decode_enc, ProbComp.eval_pure, PMF.pure_bind]
            dsimp only
            have ht := htriple
              [if decide (rIdx.val < K lam) then (List.ofFn m).getD rIdx.val false else false]
              [false] (encSt (lam, (K lam - 1, (rIdx.val, (q_ct, List.ofFn m)))))
            rw [ht.1, ht.2.1, ht.2.2]
            simp only [List.length_singleton, ↓reduceIte]
            trans ((S.enc.eval (encPair encBits encBits (sk,
              if b then [false] else
                [if decide (rIdx.val < K lam) then
                  (List.ofFn m).getD rIdx.val false else false]))).bind fun _ => PMF.pure false)
            · congr 1; funext ctStar
              exact hfin_oor lam (K lam - 1) rIdx.val q_ct (List.ofFn m) _ hr
            · exact PMF.bind_const _ _
          · exact PMF.bind_const _ _
        rw [PMF.bind_bind]
        trans ((PMF.uniformOfFintype (BitString (K lam))).bind fun _ => PMF.pure false)
        · congr 1; funext m; exact hconst m
        · exact PMF.bind_const _ _
  rw [hgame_pmf, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  have hterm (rIdx : Fin (dyadicSize (K lam))) :
      ((PMF.uniformOfFintype (Fin (dyadicSize (K lam))) rIdx *
        (if hr : rIdx.val < K lam then
          (S.gen.eval (encUnary lam)).bind fun sk =>
            (PMF.uniformOfFintype (BitString (K lam))).bind fun m =>
              if hsk : sk.length ≤ B.L_sk lam then
                (pmfPi fun i : Fin (K lam) =>
                  (S.enc.eval (encPair encBits encBits (sk,
                    [if i.val < (if b then rIdx.val + 1 else rIdx.val) then false else m i]))).map
                    fun ct => ct.embedPrefix (B.enc_out_le lam sk _ hsk)).bind fun cts =>
                  A.evalBit (encUnary lam) (efiState m cts)
              else PMF.pure false
        else PMF.pure false) true).toReal) =
      ((dyadicSize (K lam) : ℝ)⁻¹) *
        if rIdx.val < K lam then pHyb lam (if b then rIdx.val + 1 else rIdx.val) else 0 := by
    rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    congr 1
    by_cases hr : rIdx.val < K lam
    · simp only [hr, ↓reduceDIte, ↓reduceIte, pHyb]
    · simp [hr, PMF.pure_apply]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hlt : K lam ≤ dyadicSize (K lam) := le_of_lt (lt_dyadicSize (K lam))
  rw [← Finset.sum_filter (p := fun rIdx : Fin (dyadicSize (K lam)) => rIdx.val < K lam)]
  refine Finset.sum_bij (fun rIdx hr => ⟨rIdx.val, (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
    (fun r _ => ⟨⟨r.val, lt_of_lt_of_le r.isLt hlt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩)
    (fun _ _ => rfl)

/-- Every adaptive IND-CPA secure quantum symmetric-key encryption scheme (`QSKE`) yields an
`EFIPair` (`TQC:MorYam24`, `cor:QQQ_OWSG_EFI`, Section 5 of `arXiv:2506.19542`). -/
theorem QSKE.exists_efiPair (S : QSKE) : Nonempty EFIPair := by
  obtain ⟨B⟩ := exists_qskeEFIBundle S
  let K (lam : ℕ) : ℕ := B.L_sk lam + 10
  let Q_cap := B.Q_cap
  let outW (lam : ℕ) : ℕ := K lam + K lam * Q_cap lam
  have hK_pt : ComputableInPolyTime K encUnary encUnary := B.polyTime_L_sk.unary_add' (.const 10)
  have houtW_pt : ComputableInPolyTime outW encUnary encUnary :=
    hK_pt.unary_add' (hK_pt.unary_mul' B.polyTime_Q_cap)
  have hout0 (lam : ℕ) : B.g₀.outWidth (encUnary lam).length = outW lam := by
    rw [encUnary_apply, List.length_replicate]; exact B.outWidth_g₀ lam
  have hout1 (lam : ℕ) : B.g₁.outWidth (encUnary lam).length = outW lam := by
    rw [encUnary_apply, List.length_replicate]; exact B.outWidth_g₁ lam
  refine ⟨{
    outWidth := outW
    polyTime_outWidth := houtW_pt
    g₀ := B.g₀
    g₁ := B.g₁
    outWidth_g₀ := hout0
    outWidth_g₁ := hout1
    statFar := by
      obtain ⟨N, hN⟩ := B.statFar
      refine ⟨Polynomial.C 1, N, fun lam hlam => ?_⟩
      rw [Polynomial.eval_C]
      have h12 : (1 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 1 / 2 := by norm_num
      rw [h12]
      exact hN lam hlam
    compInd := fun A => ?_ }⟩
  let pHyb (lam t : ℕ) : ℝ :=
    (((S.gen.eval (encUnary lam)).bind fun sk =>
      (PMF.uniformOfFintype (BitString (K lam))).bind fun m =>
        if hsk : sk.length ≤ B.L_sk lam then
          (pmfPi fun i : Fin (K lam) =>
            (S.enc.eval (encPair encBits encBits (sk, [if i.val < t then false else m i]))).map
              fun ct => ct.embedPrefix (B.enc_out_le lam sk _ hsk)).bind fun cts =>
            A.evalBit (encUnary lam) (efiState m cts)
        else PMF.pure false) true).toReal
  have hpHyb_0 (lam : ℕ) :
      pHyb lam 0 =
        (((B.g₀.eval (encUnary lam)).bind fun ρ => A.evalBit (encUnary lam) ρ) true).toReal := by
    have hcast :
        ((B.g₀.eval (encUnary lam)).bind fun ρ => A.evalBit (encUnary lam) ρ) =
        ((B.g₀.eval (encUnary lam)).map (QuantumState.cast (by
          rw [encUnary_apply, List.length_replicate, B.outWidth_g₀]))).bind fun ρ =>
          A.evalBit (encUnary lam) ρ := by
      rw [PMF.bind_map]
      congr 1; funext ρ
      exact (QuantumInputQPT.evalBit_cast A (encUnary lam) _ ρ).symm
    rw [hcast, B.eval_g₀ lam, PMF.bind_bind]
    dsimp only [pHyb]
    congr 2
    refine pmf_bind_congr_support _ _ _ fun sk hsk_s => ?_
    have hsk : sk.length ≤ B.L_sk lam := B.sk_bound lam sk hsk_s
    rw [PMF.bind_bind]
    congr 1; funext m
    rw [dite_eq_left hsk, dite_eq_left hsk, PMF.bind_map]
    refine congrArg₂ PMF.bind (congrArg pmfPi (funext fun i => by simp)) rfl
  have hpHyb_K (lam : ℕ) :
      pHyb lam (K lam) =
        (((B.g₁.eval (encUnary lam)).bind fun ρ => A.evalBit (encUnary lam) ρ) true).toReal := by
    have hcast :
        ((B.g₁.eval (encUnary lam)).bind fun ρ => A.evalBit (encUnary lam) ρ) =
        ((B.g₁.eval (encUnary lam)).map (QuantumState.cast (by
          rw [encUnary_apply, List.length_replicate, B.outWidth_g₁]))).bind fun ρ =>
          A.evalBit (encUnary lam) ρ := by
      rw [PMF.bind_map]
      congr 1; funext ρ
      exact (QuantumInputQPT.evalBit_cast A (encUnary lam) _ ρ).symm
    rw [hcast, B.eval_g₁ lam, PMF.bind_bind]
    dsimp only [pHyb]
    congr 2
    refine pmf_bind_congr_support _ _ _ fun sk hsk_s => ?_
    have hsk : sk.length ≤ B.L_sk lam := B.sk_bound lam sk hsk_s
    rw [PMF.bind_bind]
    congr 1; funext m
    rw [dite_eq_left hsk, dite_eq_left hsk, PMF.bind_map]
    refine congrArg₂ PMF.bind (congrArg pmfPi (funext fun i => ?_)) rfl
    have hi : (if i.val < K lam then false else m i) = false := by simp [i.isLt]
    generalize_proofs h1 h2
    revert h1
    rw [hi]
    intro h1
    rfl
  obtain ⟨Adv, hAdv_res, hgame_prob⟩ := exists_qskeEFIHybridAdv S B A
  -- Telescoping sum gives `|pHyb lam 0 - pHyb lam (K lam)| = dyadicSize (K lam) * |Pr[true] -
  -- Pr[false]|`.
  have htele (lam : ℕ) :
      |(((B.g₀.eval (encUnary lam)).bind fun ρ => A.evalBit (encUnary lam) ρ) true).toReal -
       (((B.g₁.eval (encUnary lam)).bind fun ρ => A.evalBit (encUnary lam) ρ) true).toReal| =
      (dyadicSize (K lam) : ℝ) *
        |(S.indCpaGame Adv lam true true).toReal - (S.indCpaGame Adv lam false true).toReal| := by
    have hgt : ((S.indCpaGame Adv lam true) true).toReal =
        (dyadicSize (K lam) : ℝ)⁻¹ * ∑ r : Fin (K lam), pHyb lam (r.val + 1) :=
      hgame_prob lam true
    have hgf : ((S.indCpaGame Adv lam false) true).toReal =
        (dyadicSize (K lam) : ℝ)⁻¹ * ∑ r : Fin (K lam), pHyb lam r.val :=
      hgame_prob lam false
    rw [← hpHyb_0 lam, ← hpHyb_K lam, hgt, hgf]
    have hsum_diff :
        (∑ r : Fin (K lam), pHyb lam (r.val + 1)) - (∑ r : Fin (K lam), pHyb lam r.val) =
        pHyb lam (K lam) - pHyb lam 0 := by
      have h1 : ∀ n : ℕ, (∑ r : Fin n, pHyb lam (r.val + 1)) - (∑ r : Fin n, pHyb lam r.val) =
          pHyb lam n - pHyb lam 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          linarith
      exact h1 (K lam)
    have hpos : (0 : ℝ) < (dyadicSize (K lam) : ℝ) := by
      exact_mod_cast dyadicSize_pos (K lam)
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos), ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hpos), one_mul, hsum_diff, abs_sub_comm]
  -- Conclude negligibility from `S.indCpa Adv` and polynomial growth of `dyadicSize (K lam)`.
  obtain ⟨cK, dK, hK_pb⟩ :=
    polynomiallyBounded_iff_le.mp (B.polyTime_L_sk.unary_add' (.const 10)).polynomiallyBounded
  have hneg_adv := S.indCpa Adv hAdv_res
  intro deg
  have hC : (0 : ℝ≥0) < (2 * (cK + 1) * 2 ^ dK + 2 : ℕ) := by positivity
  let C : ℝ≥0 := (2 * (cK + 1) * 2 ^ dK + 2 : ℕ)
  have htend : Filter.Tendsto
      (fun lam : ℕ => C * ((lam : ℝ≥0) ^ (deg + dK) *
        Real.toNNReal |(S.indCpaGame Adv lam true true).toReal -
          (S.indCpaGame Adv lam false true).toReal|)) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (hneg_adv (deg + dK)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.eventually_atTop.mpr ⟨1, fun lam hlam => ?_⟩)
  dsimp only
  rw [htele lam, Real.toNNReal_mul (by positivity)]
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
    Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ dyadicSize (K lam))]
  have hdyad : (dyadicSize (K lam) : ℝ) ≤ (C : ℝ) * (lam : ℝ) ^ dK := by
    have h1 : dyadicSize (K lam) ≤ 2 * (K lam + 1) := dyadicSize_le (K lam)
    have h2 : K lam ≤ cK * (lam + 1) ^ dK := by simpa [encUnary_apply] using hK_pb lam
    have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
    have hpow : ((lam + 1 : ℕ) : ℝ) ^ dK ≤ (2 : ℝ) ^ dK * (lam : ℝ) ^ dK := by
      calc ((lam + 1 : ℕ) : ℝ) ^ dK ≤ (2 * (lam : ℝ)) ^ dK :=
            pow_le_pow_left₀ (by positivity) (by push_cast; linarith) dK
        _ = (2 : ℝ) ^ dK * (lam : ℝ) ^ dK := mul_pow _ _ _
    have h1_le : (1 : ℝ) ≤ (lam : ℝ) ^ dK := one_le_pow₀ hlam1
    have hdyadR : (dyadicSize (K lam) : ℝ) ≤ 2 * ((K lam : ℝ) + 1) := by exact_mod_cast h1
    have hKR : (K lam : ℝ) ≤ (cK : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ dK := by exact_mod_cast h2
    have hKpow : (K lam : ℝ) ≤ (cK : ℝ) * (2 : ℝ) ^ dK * (lam : ℝ) ^ dK :=
      hKR.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
    have h2lam : (0 : ℝ) ≤ (2 : ℝ) ^ dK * (lam : ℝ) ^ dK := by positivity
    dsimp only [C]; push_cast; linarith
  have hnonneg : (0 : ℝ) ≤ (Real.toNNReal |(S.indCpaGame Adv lam true true).toReal -
      (S.indCpaGame Adv lam false true).toReal| : ℝ) := NNReal.coe_nonneg _
  have hlam_nn : (0 : ℝ) ≤ (lam : ℝ) ^ deg := by positivity
  calc (lam : ℝ) ^ deg * ((dyadicSize (K lam) : ℝ) * _)
      ≤ (lam : ℝ) ^ deg * (((C : ℝ) * (lam : ℝ) ^ dK) * _) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdyad hnonneg) hlam_nn
    _ = (C : ℝ) * ((lam : ℝ) ^ (deg + dK) * _) := by rw [pow_add]; ring

end Papers.arxiv_2506_19542
