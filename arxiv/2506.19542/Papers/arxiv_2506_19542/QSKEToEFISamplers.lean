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

public import Papers.arxiv_2506_19542.QSKEToEFIHelpers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith

/-!
# EFI Samplers and Statistical Farness from Quantum Symmetric-Key Encryption

This module constructs the two quantum-state samplers `(g₀, g₁)` for building an `EFIPair` from
any adaptive IND-CPA secure `QSKE` scheme (`cor:QQQ_OWSG_EFI`, `TQC:MorYam24`, Section 5 of
`arXiv:2506.19542`), establishes their exact `pmfPi` mixture output distributions via
`traceSuffix_swap_zero_slot`, and proves statistical farness (`traceDistance ≥ 1 / 2`) via
`exists_decPOVM` and `efi_traceDistance_ge`.

## Main definitions

* `Papers.arxiv_2506_19542.QSKEEFIBundle`: bundled EFI samplers `(g₀, g₁)` with width bounds,
  exact mixture evaluations, and trace-distance lower bound for a `QSKE` scheme.

## Main results

* `Papers.arxiv_2506_19542.exists_qskeEFIBundle`: builds `QSKEEFIBundle S` for any `QSKE`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-- Bundled EFI samplers `(g₀, g₁)`, width bounds, exact mixture distributions, and statistical
farness built from a `QSKE` scheme `S`. -/
structure QSKEEFIBundle (S : QSKE) where
  /-- Polynomial key-length upper bound `L_sk(λ)` on `S.gen(1^λ)`. -/
  L_sk : ℕ → ℕ
  /-- Key-length bound is computable in polynomial time. -/
  polyTime_L_sk : ComputableInPolyTime L_sk encUnary encUnary
  /-- Key-length bound is monotone. -/
  mono_L_sk : Monotone L_sk
  /-- Every key in the support of `S.gen(1^λ)` has length `≤ L_sk(λ)`. -/
  sk_bound : ∀ lam, ∀ sk ∈ (S.gen.eval (encUnary lam)).support, sk.length ≤ L_sk lam
  /-- Ciphertext qubit-width upper bound `Q_cap(λ)` for 1-bit encryptions under keys of length
  `≤ L_sk(λ)`. -/
  Q_cap : ℕ → ℕ
  /-- `Q_cap` is computable in polynomial time. -/
  polyTime_Q_cap : ComputableInPolyTime Q_cap encUnary encUnary
  /-- `Q_cap` is monotone. -/
  mono_Q_cap : Monotone Q_cap
  /-- 1-bit ciphertext width bound. -/
  enc_out_le : ∀ lam sk b, sk.length ≤ L_sk lam →
    S.enc.outWidth (encPair encBits encBits (sk, [b])).length ≤ Q_cap lam
  /-- Real EFI sampler `G₀(1^λ)` encrypting each bit of `m`. -/
  g₀ : QuantumOutputQPT
  /-- Fake EFI sampler `G₁(1^λ)` encrypting `false` for all `K(λ)` slots. -/
  g₁ : QuantumOutputQPT
  /-- Output width of `g₀` equals `K(λ) + K(λ) * Q_cap(λ)` where `K(λ) = L_sk(λ) + 10`. -/
  outWidth_g₀ : ∀ lam, g₀.outWidth lam = (L_sk lam + 10) + (L_sk lam + 10) * Q_cap lam
  /-- Output width of `g₁` equals `K(λ) + K(λ) * Q_cap(λ)`. -/
  outWidth_g₁ : ∀ lam, g₁.outWidth lam = (L_sk lam + 10) + (L_sk lam + 10) * Q_cap lam
  /-- Exact mixture law of `g₀(1^λ)`. -/
  eval_g₀ : ∀ lam,
    (g₀.eval (encUnary lam)).map (QuantumState.cast (by
      rw [encUnary_apply, List.length_replicate, outWidth_g₀])) =
    (S.gen.eval (encUnary lam)).bind fun sk =>
      (PMF.uniformOfFintype (BitString (L_sk lam + 10))).bind fun m =>
        if hsk : sk.length ≤ L_sk lam then
          (pmfPi fun i : Fin (L_sk lam + 10) =>
            (S.enc.eval (encPair encBits encBits (sk, [m i]))).map
              fun ct => ct.embedPrefix (enc_out_le lam sk (m i) hsk)).map
            fun cts => efiState m cts
        else PMF.pure (QuantumState.zero ((L_sk lam + 10) + (L_sk lam + 10) * Q_cap lam))
  /-- Exact mixture law of `g₁(1^λ)`. -/
  eval_g₁ : ∀ lam,
    (g₁.eval (encUnary lam)).map (QuantumState.cast (by
      rw [encUnary_apply, List.length_replicate, outWidth_g₁])) =
    (S.gen.eval (encUnary lam)).bind fun sk =>
      (PMF.uniformOfFintype (BitString (L_sk lam + 10))).bind fun m =>
        if hsk : sk.length ≤ L_sk lam then
          (pmfPi fun _ : Fin (L_sk lam + 10) =>
            (S.enc.eval (encPair encBits encBits (sk, [false]))).map
              fun ct => ct.embedPrefix (enc_out_le lam sk false hsk)).map
            fun cts => efiState m cts
        else PMF.pure (QuantumState.zero ((L_sk lam + 10) + (L_sk lam + 10) * Q_cap lam))
  /-- Statistical farness (`traceDistance ≥ 1 / 2`) for sufficiently large `λ`. -/
  statFar : ∃ N : ℕ, ∀ lam ≥ N,
    (1 / 2 : ℝ) ≤
      traceDistance
        (QuantumState.mixDensity ((g₀.eval (encUnary lam)).map (QuantumState.cast
          (show g₀.outWidth (encUnary lam).length = (L_sk lam + 10) + (L_sk lam + 10) * Q_cap lam
            by rw [encUnary_apply, List.length_replicate, outWidth_g₀]))))
        (QuantumState.mixDensity ((g₁.eval (encUnary lam)).map (QuantumState.cast
          (show g₁.outWidth (encUnary lam).length = (L_sk lam + 10) + (L_sk lam + 10) * Q_cap lam
            by rw [encUnary_apply, List.length_replicate, outWidth_g₁]))))

private noncomputable def efiPadCts {K Q : ℕ} (step : ℕ) (cts : Fin step → QuantumState Q) :
    Fin K → QuantumState Q :=
  fun i => if h : i.val < step then cts ⟨i.val, h⟩ else QuantumState.zero Q

private theorem efi_pair_dens_eq {K Q step q_ct : ℕ} (hstep : step < K) (hqcap : q_ct ≤ Q)
    (m : BitString K) (cts : Fin step → QuantumState Q) (ct_raw : QuantumState q_ct)
    (u v : Fin (K + K * Q) → Bool) :
    (efiState m (efiPadCts (step + 1) (Fin.snoc cts (ct_raw.embedPrefix hqcap)))).density u v =
      (efiState m (efiPadCts step cts)).density
        (fun a : Fin (K + K * Q) =>
          if K + step * Q ≤ a.val ∧ a.val < K + step * Q + q_ct then false else u a)
        (fun a : Fin (K + K * Q) =>
          if K + step * Q ≤ a.val ∧ a.val < K + step * Q + q_ct then false else v a) *
      ct_raw.density
        (fun j : Fin q_ct => u ⟨K + step * Q + j.val, by
          have hj : j.val < q_ct := j.isLt
          have h1 : (step + 1) * Q ≤ K * Q := Nat.mul_le_mul_right Q hstep
          have h2 : step * Q + Q = (step + 1) * Q := by rw [add_one_mul]
          omega⟩)
        (fun j : Fin q_ct => v ⟨K + step * Q + j.val, by
          have hj : j.val < q_ct := j.isLt
          have h1 : (step + 1) * Q ≤ K * Q := Nat.mul_le_mul_right Q hstep
          have h2 : step * Q + Q = (step + 1) * Q := by rw [add_one_mul]
          omega⟩) := by
  have hbound : ∀ (j : Fin q_ct), K + step * Q + j.val < K + K * Q := fun j => by
    have hj : j.val < q_ct := j.isLt
    have h1 : (step + 1) * Q ≤ K * Q := Nat.mul_le_mul_right Q hstep
    have h2 : step * Q + Q = (step + 1) * Q := by rw [add_one_mul]
    omega
  let cur : Fin K := ⟨step, hstep⟩
  symm
  simp only [efiState_eq_tensor, QuantumState.tensor_density, QuantumState.basis_density,
    tensorTuple_density, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, pureState_apply, ket_apply]
  have hprefix (x : Fin (K + K * Q) → Bool) :
      (QuantumState.splitAdd K (K * Q)
        (fun a : Fin (K + K * Q) =>
          if K + step * Q ≤ a.val ∧ a.val < K + step * Q + q_ct then false else x a)).1 =
      (QuantumState.splitAdd K (K * Q) x).1 := by
    funext j
    simp only [QuantumState.splitAdd_apply, Fin.val_castAdd,
      show ¬ (K + step * Q ≤ j.val ∧ j.val < K + step * Q + q_ct) by omega, ↓reduceIte]
  rw [hprefix u, hprefix v]
  let filtX (x : Fin (K + K * Q) → Bool) : Fin (K + K * Q) → Bool := fun a =>
    if K + step * Q ≤ a.val ∧ a.val < K + step * Q + q_ct then false else x a
  let slotOf (x : Fin (K + K * Q) → Bool) (i : Fin K) : Fin Q → Bool :=
    fun j => (QuantumState.splitAdd K (K * Q) x).2
      ⟨i.val * Q + j.val, by
        calc i.val * Q + j.val < i.val * Q + Q := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * Q := by ring
          _ ≤ K * Q := Nat.mul_le_mul_right _ i.isLt⟩
  have hprod_eq :
      (∏ i : Fin K, (efiPadCts step cts i).density (slotOf (filtX u) i) (slotOf (filtX v) i)) *
        ct_raw.density (fun j : Fin q_ct => u ⟨K + step * Q + j.val, hbound j⟩)
          (fun j : Fin q_ct => v ⟨K + step * Q + j.val, hbound j⟩) =
      ∏ i : Fin K,
        (efiPadCts (step + 1) (Fin.snoc cts (ct_raw.embedPrefix hqcap)) i).density
          (slotOf u i) (slotOf v i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ cur),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ cur)]
    have hrest_eq :
        (∏ i ∈ Finset.univ.erase cur,
          (efiPadCts step cts i).density (slotOf (filtX u) i) (slotOf (filtX v) i)) =
        (∏ i ∈ Finset.univ.erase cur,
          (efiPadCts (step + 1) (Fin.snoc cts (ct_raw.embedPrefix hqcap)) i).density
            (slotOf u i) (slotOf v i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i.val ≠ step := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hpad_i : efiPadCts step cts i =
          efiPadCts (step + 1) (Fin.snoc cts (ct_raw.embedPrefix hqcap)) i := by
        by_cases hilt : i.val < step
        · have h1 : i.val < step + 1 := by omega
          simp only [efiPadCts, hilt, h1, ↓reduceDIte]
          exact (Fin.snoc_castSucc (α := fun _ => QuantumState Q)
            (ct_raw.embedPrefix hqcap) cts ⟨i.val, hilt⟩).symm
        · have h1 : ¬ (i.val < step + 1) := by omega
          simp only [efiPadCts, hilt, h1, ↓reduceDIte]
      rw [hpad_i]
      have harg (x : Fin (K + K * Q) → Bool) : slotOf (filtX x) i = slotOf x i := by
        dsimp only [slotOf, filtX]
        funext j
        simp only [QuantumState.splitAdd_apply,
          Fin.val_natAdd]
        have hnot : ¬ (K + step * Q ≤ K + (i.val * Q + j.val) ∧
            K + (i.val * Q + j.val) < K + step * Q + q_ct) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : i.val * Q + Q ≤ step * Q := by
              rw [← add_one_mul]; exact Nat.mul_le_mul_right Q hlt
            have := j.isLt; omega
          · have h1 : step * Q + Q ≤ i.val * Q := by
              rw [← add_one_mul]; exact Nat.mul_le_mul_right Q hgt
            omega
        simp only [hnot, ↓reduceIte]
      rw [harg u, harg v]
    rw [mul_right_comm, hrest_eq]
    congr 1
    have hcurL : efiPadCts step cts cur = QuantumState.zero Q := by
      simp only [efiPadCts, cur, lt_irrefl, ↓reduceDIte]
    have hcurR : efiPadCts (step + 1) (Fin.snoc cts (ct_raw.embedPrefix hqcap)) cur =
        ct_raw.embedPrefix hqcap := by
      simp only [efiPadCts, cur, Nat.lt_succ_self, ↓reduceDIte]
      exact Fin.snoc_last (α := fun _ => QuantumState Q) (ct_raw.embedPrefix hqcap) cts
    rw [hcurL, hcurR, QuantumState.zero_density, QuantumState.embedPrefix_density,
      Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
    have hct_arg (x : Fin (K + K * Q) → Bool) :
        (QuantumState.splitPrefix hqcap (slotOf x cur)).1 =
        fun j : Fin q_ct => x ⟨K + step * Q + j.val, hbound j⟩ := by
      funext j
      simp only [QuantumState.splitPrefix_apply, slotOf,
        QuantumState.splitAdd_apply,
        Fin.val_castLE, cur]
      exact congrArg x (Fin.ext (by dsimp; omega))
    have hzero_iff (x : Fin (K + K * Q) → Bool) :
        (slotOf (filtX x) cur = fun _ => false) ↔
        ((QuantumState.splitPrefix hqcap (slotOf x cur)).2 = fun _ => false) := by
      constructor
      · intro h; funext j
        have hj := congrFun h ⟨q_ct + j.val, by omega⟩
        simp only [slotOf, filtX, QuantumState.splitAdd_apply, QuantumState.splitPrefix_apply,
          Fin.val_natAdd, cur, show ¬ (K + step * Q ≤ K + (step * Q + (q_ct + j.val)) ∧
            K + (step * Q + (q_ct + j.val)) < K + step * Q + q_ct) by omega, ↓reduceIte] at hj ⊢
        exact hj
      · intro h; funext j
        simp only [slotOf, filtX, QuantumState.splitAdd_apply, Fin.val_natAdd, cur]
        by_cases hj : j.val < q_ct
        · simp only [show K + step * Q ≤ K + (step * Q + j.val) ∧
            K + (step * Q + j.val) < K + step * Q + q_ct by omega, and_self, ↓reduceIte]
        · simp only [show ¬ (K + step * Q ≤ K + (step * Q + j.val) ∧
            K + (step * Q + j.val) < K + step * Q + q_ct) by omega, ↓reduceIte]
          have := congrFun h ⟨j.val - q_ct, by omega⟩
          simp only [QuantumState.splitPrefix_apply, slotOf, QuantumState.splitAdd_apply,
            cur] at this
          convert this using 2; exact Fin.ext (by dsimp; omega)
    simp only [pureState_apply, ket_apply, hct_arg, hzero_iff]
    ring
  rw [mul_assoc]
  exact congrArg _ hprod_eq

/-- Build `QSKEEFIBundle S` for any `QSKE` scheme `S`. -/
theorem exists_qskeEFIBundle (S : QSKE) : Nonempty (QSKEEFIBundle S) := by
  obtain ⟨cg, dg, hlenG⟩ := S.gen.exists_output_length_bound
  obtain ⟨co, do_, hpbO⟩ := exists_poly_bound S.enc.polyTime_outWidth
  obtain ⟨cwe, dwe, hpbWe⟩ := exists_poly_bound S.enc.polyTime_width
  let L_sk (lam : ℕ) : ℕ := cg * (lam + 1) ^ dg
  let K (lam : ℕ) : ℕ := L_sk lam + 10
  let Q_cap (lam : ℕ) : ℕ := co * (2 * L_sk lam + 3) ^ do_
  let W_enc (lam : ℕ) : ℕ := cwe * (2 * L_sk lam + 3) ^ dwe
  let outW (lam : ℕ) : ℕ := K lam + K lam * Q_cap lam
  let M (lam : ℕ) : ℕ := outW lam + S.gen.width lam + K lam * W_enc lam
  have hL_sk_pt : ComputableInPolyTime L_sk encUnary encUnary :=
    (ComputableInPolyTime.const cg).unary_mul'
      ((ComputableInPolyTime.unary_pow dg).comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))
  have hK_pt : ComputableInPolyTime K encUnary encUnary := hL_sk_pt.unary_add' (.const 10)
  have hQ_cap_pt : ComputableInPolyTime Q_cap encUnary encUnary :=
    (ComputableInPolyTime.const co).unary_mul'
      ((ComputableInPolyTime.unary_pow do_).comp
        (((ComputableInPolyTime.const 2).unary_mul' hL_sk_pt).unary_add' (.const 3)))
  have hW_enc_pt : ComputableInPolyTime W_enc encUnary encUnary :=
    (ComputableInPolyTime.const cwe).unary_mul'
      ((ComputableInPolyTime.unary_pow dwe).comp
        (((ComputableInPolyTime.const 2).unary_mul' hL_sk_pt).unary_add' (.const 3)))
  have houtW_pt : ComputableInPolyTime outW encUnary encUnary :=
    hK_pt.unary_add' (hK_pt.unary_mul' hQ_cap_pt)
  have hM_pt : ComputableInPolyTime M encUnary encUnary :=
    (houtW_pt.unary_add' S.gen.polyTime_width).unary_add' (hK_pt.unary_mul' hW_enc_pt)
  have hL_sk_mono : Monotone L_sk := fun a b hab =>
    Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)
  have hQ_cap_mono : Monotone Q_cap := fun a b hab =>
    Nat.mul_le_mul_left co (Nat.pow_le_pow_left (by have := hL_sk_mono hab; omega) do_)
  have hsk_bound (lam : ℕ) (sk : List Bool) (hsk : sk ∈ (S.gen.eval (encUnary lam)).support) :
      sk.length ≤ L_sk lam := by
    simpa [encUnary_apply, L_sk] using hlenG (encUnary lam) sk hsk
  have henc_out_le (lam : ℕ) (sk : List Bool) (b : Bool) (hsk : sk.length ≤ L_sk lam) :
      S.enc.outWidth (encPair encBits encBits (sk, [b])).length ≤ Q_cap lam := by
    have h1 := hpbO (encPair encBits encBits (sk, [b])).length
    rw [encUnary_apply, List.length_replicate] at h1
    have harg : (encPair encBits encBits (sk, [b])).length + 1 ≤ 2 * L_sk lam + 3 := by
      simp [encBits_apply]; omega
    exact le_trans h1 (Nat.mul_le_mul_left co (Nat.pow_le_pow_left harg do_))
  have henc_w_le (lam : ℕ) (sk : List Bool) (b : Bool) (hsk : sk.length ≤ L_sk lam) :
      S.enc.width (encPair encBits encBits (sk, [b])).length ≤ W_enc lam := by
    have h1 := hpbWe (encPair encBits encBits (sk, [b])).length
    rw [encUnary_apply, List.length_replicate] at h1
    have harg : (encPair encBits encBits (sk, [b])).length + 1 ≤ 2 * L_sk lam + 3 := by
      simp [encBits_apply]; omega
    exact le_trans h1 (Nat.mul_le_mul_left cwe (Nat.pow_le_pow_left harg dwe))
  -- Parameterized sampler program (`mode = false` for `g₀`, `mode = true` for `g₁`).
  let efiProg (mode : Bool) (x : List Bool) : WordOracleComp DeviceOp Unit :=
    let lam := x.length
    do
      let sk ← shiftProgram (outW lam) (S.gen.width lam) (S.gen.program (encUnary lam))
      if decide (sk.length ≤ L_sk lam) = true then do
        let m ← ProbOracleComp.sample (BitString.sampleList (K lam))
        prepareBitsAt 0 m
        _ ← OracleComp.iterate (K lam)
          (fun idx => do
            let bit := if mode then false else m.getD idx false
            let inp := encPair encBits encBits (sk, [bit])
            let off := outW lam + S.gen.width lam + idx * W_enc lam
            let _ ← shiftProgram off (S.enc.width inp.length) (S.enc.program inp)
            swapBlock (K lam + idx * Q_cap lam) off (S.enc.outWidth inp.length)
            pure (idx + 1)) 0
        pure ()
      else pure ()
  have hefi_pt (mode : Bool) : IsOraclePPTOn (Operation := DeviceOp) encBits encUnit
      (efiProg mode) := by
    let e1 := encPair encBits encBits
    let e2 := encPair e1 encBits
    let e3 := encPair e2 encUnit
    let eL := encPair e3 encUnary
    let eL1 := encPair eL encUnit
    let eL2 := encPair eL1 encUnit
    have hlam0 := ComputableInPolyTime.length_bits
    have hgen : IsOraclePPTOn (Operation := DeviceOp) encBits encBits
        (fun x => shiftProgram (outW x.length) (S.gen.width x.length)
          (S.gen.program (encUnary x.length))) :=
      isOraclePPTOn_shiftProgram S.gen.oraclePPT
        (ComputableInPolyTime.encoding_comp hlam0) (houtW_pt.comp hlam0)
        (S.gen.polyTime_width.comp hlam0)
    have hx1 := ComputableInPolyTime.fst encBits encBits
    have hsk1 := ComputableInPolyTime.snd encBits encBits
    have hlam1 := hlam0.comp hx1
    have hguard : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide (p.2.length ≤ L_sk p.1.length)) e1 encBool :=
      ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.length_bits.comp hsk1).prod (hL_sk_pt.comp hlam1))
    have hsampM : IsOraclePPTOn (Operation := DeviceOp) e1 encBits
        (fun p => ProbOracleComp.sample (BitString.sampleList (K p.1.length))) :=
      (hK_pt.comp hlam1).sampleList.isOraclePPTOn
    have hm2 := ComputableInPolyTime.snd e1 encBits
    have hprepM : IsOraclePPTOn (Operation := DeviceOp) e2 encUnit
        (fun r => prepareBitsAt 0 r.2) :=
      isOraclePPTOn_prepareBitsAt (.const 0) hm2
    have hr3 := ComputableInPolyTime.fst e2 encUnit
    have hp3 := (ComputableInPolyTime.fst e1 encBits).comp hr3
    have hlam3 := hlam1.comp hp3
    have hsk3 := hsk1.comp hp3
    have hm3 := hm2.comp hr3
    have huL := ComputableInPolyTime.fst e3 encUnary
    have hidxL := ComputableInPolyTime.snd e3 encUnary
    have hlamL := hlam3.comp huL
    have hskL := hsk3.comp huL
    have hmL := hm3.comp huL
    have hbitL : ComputableInPolyTime
        (fun s : (((List Bool × List Bool) × List Bool) × Unit) × ℕ =>
          if mode then false else s.1.1.2.getD s.2 false) eL encBool := by
      cases mode
      · exact ComputableInPolyTime.bitsGetDWithInput hmL hidxL false
      · exact .const false
    have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
    have hinpL : ComputableInPolyTime
        (fun s : (((List Bool × List Bool) × List Bool) × Unit) × ℕ =>
          encPair encBits encBits (s.1.1.1.2, [if mode then false else s.1.1.2.getD s.2 false]))
        eL encBits :=
      ComputableInPolyTime.encoding_comp (hskL.prod (hsing.comp hbitL))
    have hoffL : ComputableInPolyTime
        (fun s : (((List Bool × List Bool) × List Bool) × Unit) × ℕ =>
          outW s.1.1.1.1.length + S.gen.width s.1.1.1.1.length + s.2 * W_enc s.1.1.1.1.length)
        eL encUnary :=
      ((houtW_pt.comp hlamL).unary_add' (S.gen.polyTime_width.comp hlamL)).unary_add'
        (hidxL.unary_mul' (hW_enc_pt.comp hlamL))
    have hencStep : IsOraclePPTOn (Operation := DeviceOp) eL encUnit
        (fun s => shiftProgram
          (outW s.1.1.1.1.length + S.gen.width s.1.1.1.1.length + s.2 * W_enc s.1.1.1.1.length)
          (S.enc.width (encPair encBits encBits
            (s.1.1.1.2, [if mode then false else s.1.1.2.getD s.2 false])).length)
          (S.enc.program (encPair encBits encBits
            (s.1.1.1.2, [if mode then false else s.1.1.2.getD s.2 false])))) :=
      isOraclePPTOn_shiftProgram S.enc.oraclePPT hinpL hoffL
        (S.enc.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinpL))
    have hs1 := ComputableInPolyTime.fst eL encUnit
    have hswapStep : IsOraclePPTOn (Operation := DeviceOp) eL1 encUnit
        (fun t => swapBlock
          (K t.1.1.1.1.1.length + t.1.2 * Q_cap t.1.1.1.1.1.length)
          (outW t.1.1.1.1.1.length + S.gen.width t.1.1.1.1.1.length +
            t.1.2 * W_enc t.1.1.1.1.1.length)
          (S.enc.outWidth (encPair encBits encBits
            (t.1.1.1.1.2, [if mode then false else t.1.1.1.2.getD t.1.2 false])).length)) :=
      isOraclePPTOn_swapBlock
        ((hK_pt.comp (hlamL.comp hs1)).unary_add'
          ((hidxL.comp hs1).unary_mul' (hQ_cap_pt.comp (hlamL.comp hs1))))
        (hoffL.comp hs1)
        (S.enc.polyTime_outWidth.comp (ComputableInPolyTime.length_bits.comp (hinpL.comp hs1)))
    have hpureNext : IsOraclePPTOn (Operation := DeviceOp) eL2 encUnary
        (fun t => pure (t.1.1.2 + 1)) :=
      ((hidxL.comp (hs1.comp (ComputableInPolyTime.fst eL1 encUnit))).unary_add'
        (.const 1)).isOraclePPTOn
    let stepSwap (s : (((List Bool × List Bool) × List Bool) × Unit) × ℕ) (_ : Unit) :
        WordOracleComp DeviceOp ℕ :=
      (swapBlock (K s.1.1.1.1.length + s.2 * Q_cap s.1.1.1.1.length)
        (outW s.1.1.1.1.length + S.gen.width s.1.1.1.1.length + s.2 * W_enc s.1.1.1.1.length)
        (S.enc.outWidth (encPair encBits encBits
          (s.1.1.1.2, [if mode then false else s.1.1.2.getD s.2 false])).length)).bind
        fun _ => pure (s.2 + 1)
    have hstepSwap : IsOraclePPTOn (Operation := DeviceOp) eL1 encUnary
        (fun t => stepSwap t.1 t.2) :=
      hswapStep.bind_with hpureNext
    let loopStep (u : ((List Bool × List Bool) × List Bool) × Unit) (idx : ℕ) :
        WordOracleComp DeviceOp ℕ :=
      (shiftProgram (outW u.1.1.1.length + S.gen.width u.1.1.1.length + idx * W_enc u.1.1.1.length)
        (S.enc.width (encPair encBits encBits
          (u.1.1.2, [if mode then false else u.1.2.getD idx false])).length)
        (S.enc.program (encPair encBits encBits
          (u.1.1.2, [if mode then false else u.1.2.getD idx false])))).bind
        (stepSwap (u, idx))
    have hloopStep : IsOraclePPTOn (Operation := DeviceOp) eL encUnary
        (fun s => loopStep s.1 s.2) :=
      hencStep.bind_with (second := stepSwap) hstepSwap
    have hiter : IsOraclePPTOn (Operation := DeviceOp) e3 encUnary
        (fun u => OracleComp.iterate (K u.1.1.1.length) (loopStep u) 0) :=
      IsOraclePPTOn.iterateWith_of_bounded_growth
        (Operation := DeviceOp) (input := e3) (stateEncoding := encUnary)
        (count := fun u => K u.1.1.1.length) (initial := fun _ => 0)
        (step := loopStep) (hK_pt.comp hlam3) (.const 0) hloopStep
        (growth := fun _ => 1) (PolyBounded.const 1)
        (fun u idx next hnext => by
          obtain ⟨_, -, h1⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
          obtain ⟨_, -, h2⟩ := OracleComp.mem_supportWith_bind_iff.mp h1
          rw [OracleComp.eq_of_mem_supportWith_pure h2]; simp [encUnary_apply])
    let afterPrep (r : (List Bool × List Bool) × List Bool) (u : Unit) :
        WordOracleComp DeviceOp Unit :=
      (OracleComp.iterate (K r.1.1.length) (loopStep (r, u)) 0).bind fun _ => pure ()
    have hafterPrep : IsOraclePPTOn (Operation := DeviceOp) e3 encUnit
        (fun v => afterPrep v.1 v.2) :=
      hiter.bind_with (ComputableInPolyTime.const ()).isOraclePPTOn
    let afterM (p : List Bool × List Bool) (m : List Bool) : WordOracleComp DeviceOp Unit :=
      (prepareBitsAt 0 m).bind (afterPrep (p, m))
    have hafterM : IsOraclePPTOn (Operation := DeviceOp) e2 encUnit (fun r => afterM r.1 r.2) :=
      hprepM.bind_with (second := afterPrep) hafterPrep
    let afterGen (x : List Bool) (sk : List Bool) : WordOracleComp DeviceOp Unit :=
      if decide (sk.length ≤ L_sk x.length) = true then
        (ProbOracleComp.sample (BitString.sampleList (K x.length))).bind (afterM (x, sk))
      else pure ()
    have hafterGen : IsOraclePPTOn (Operation := DeviceOp) e1 encUnit
        (fun p => afterGen p.1 p.2) :=
      IsOraclePPTOn.cond hguard
        (hsampM.bind_with (second := afterM) hafterM)
        (ComputableInPolyTime.const ()).isOraclePPTOn
    exact (hgen.bind_with (second := afterGen) hafterGen).congr fun x => by
      dsimp only [efiProg, afterGen, afterM, afterPrep, loopStep, stepSwap, Function.comp_apply]
      intro _ _ _; rfl
  let g (mode : Bool) : QuantumOutputQPT :=
    { width := M
      outWidth := outW
      program := efiProg mode
      polyTime_width := hM_pt
      polyTime_outWidth := houtW_pt
      outWidth_le := fun lam => by dsimp [M]; omega
      oraclePPT := hefi_pt mode }
  -- Exact evaluation law for `g mode` on `encUnary lam`.
  have heval_g (mode : Bool) (lam : ℕ) :
      ((g mode).eval (encUnary lam)).map (QuantumState.cast (by
        simp [g, encUnary_apply, outW, K])) =
      (S.gen.eval (encUnary lam)).bind fun sk =>
        (PMF.uniformOfFintype (BitString (K lam))).bind fun m =>
          if hsk : sk.length ≤ L_sk lam then
            (pmfPi fun i : Fin (K lam) =>
              (S.enc.eval (encPair encBits encBits (sk, [if mode then false else m i]))).map
                fun ct => ct.embedPrefix (henc_out_le lam sk _ hsk)).map
              fun cts => efiState m cts
          else PMF.pure (QuantumState.zero (outW lam)) := by
    have hlen_u : (encUnary lam).length = lam := by simp [encUnary_apply]
    have hcast_id :
        ((g mode).eval (encUnary lam)).map (QuantumState.cast (by
          simp [g, encUnary_apply, outW, K])) =
        (ProbOracleComp.runWith (qHandler (M lam)) (efiProg mode (encUnary lam))
          (zeroDevice (M lam))).map fun p =>
            (deviceToQuantumState p.2).traceSuffix (by dsimp [M]; omega : outW lam ≤ M lam) := by
      rw [QuantumOutputQPT.eval_eq]
      dsimp only [g]
      generalize_proofs h1 h2 h3
      revert h1 h2 h3
      rw [hlen_u]
      intro h1 h2 h3
      rw [PMF.map_comp]
      congr 1
    rw [hcast_id]
    dsimp only [efiProg]
    simp only [hlen_u]
    have hgen_fit : outW lam + S.gen.width lam ≤ M lam := by dsimp [M]; omega
    rw [ProbOracleComp.runWith_bind, ← productDevice_zero hgen_fit,
      runWith_shiftProgram_product hgen_fit, PMF.bind_map, PMF.map_bind]
    have hgen_rhs :
        (S.gen.eval (encUnary lam)).bind (fun sk =>
          (PMF.uniformOfFintype (BitString (K lam))).bind fun m =>
            if hsk : sk.length ≤ L_sk lam then
              (pmfPi fun i : Fin (K lam) =>
                (S.enc.eval (encPair encBits encBits (sk, [if mode then false else m i]))).map
                  fun ct => ct.embedPrefix (henc_out_le lam sk _ hsk)).map
                fun cts => efiState m cts
            else PMF.pure (QuantumState.zero (outW lam))) =
        (ProbOracleComp.runWith (qHandler (S.gen.width lam)) (S.gen.program (encUnary lam))
          (zeroDevice (S.gen.width lam))).bind fun p =>
          (PMF.uniformOfFintype (BitString (K lam))).bind fun m =>
            if hsk : p.1.length ≤ L_sk lam then
              (pmfPi fun i : Fin (K lam) =>
                (S.enc.eval (encPair encBits encBits (p.1, [if mode then false else m i]))).map
                  fun ct => ct.embedPrefix (henc_out_le lam p.1 _ hsk)).map
                fun cts => efiState m cts
            else PMF.pure (QuantumState.zero (outW lam)) := by
      rw [ClassicalQPT.eval_eq]
      generalize_proofs h1
      revert h1
      rw [hlen_u]
      intro _
      rw [PMF.bind_map]; rfl
    rw [hgen_rhs]
    refine pmf_bind_congr_support _ _ _ fun p hp_supp => ?_
    dsimp only [Function.comp_apply]
    have hsk_supp : p.1 ∈ (S.gen.eval (encUnary lam)).support := by
      rw [ClassicalQPT.eval_eq, PMF.mem_support_map_iff]
      exact ⟨⟨p.1, hlen_u.symm ▸ p.2⟩, by
        generalize_proofs he; revert he; rw [hlen_u]; intro _; exact hp_supp, rfl⟩
    have hsk : p.1.length ≤ L_sk lam := hsk_bound lam p.1 hsk_supp
    rw [ite_eq_left (decide_eq_true hsk), ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample,
      BitString.eval_sampleList, BitString.uniformList, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    refine pmf_bind_congr_support _ _ _ fun m _ => ?_
    dsimp only [Function.comp_apply]
    rw [dite_eq_left hsk]
    have hprep0 : 0 + (List.ofFn m).length ≤ M lam := by
      rw [List.length_ofFn]; dsimp [M, outW]; omega
    rw [ProbOracleComp.runWith_bind, runWith_prepareBitsAt 0 (List.ofFn m) hprep0, PMF.pure_bind]
    -- Represent state after `prepareBitsAt 0 (List.ofFn m)` on `[0, off 0)`.
    let off (step : ℕ) : ℕ := outW lam + S.gen.width lam + step * W_enc lam
    have hoff_le (step : ℕ) (hst : step ≤ K lam) : off step ≤ M lam := by
      have : step * W_enc lam ≤ K lam * W_enc lam := Nat.mul_le_mul_right _ hst
      dsimp [off, M]; omega
    have hout_off (step : ℕ) : outW lam ≤ off step := by dsimp [off]; omega
    have hoff0_sub : off 0 - S.gen.width lam = outW lam := by dsimp [off]; omega
    let s0 : DeviceState (off 0) Unit Unit :=
      xorRangeDevice 0 (List.ofFn m)
        (productDevice (off := outW lam) (by dsimp [off]; omega) p.2
          (QuantumState.zero (off 0 - S.gen.width lam)))
    have hs0_toDev :
        xorRangeDevice 0 (List.ofFn m)
          (productDevice (off := outW lam) hgen_fit p.2
            (QuantumState.zero (M lam - S.gen.width lam))) =
        (deviceToQuantumState s0).toDevice (hoff_le 0 (Nat.zero_le _)) := by
      apply DeviceState.ext
      · ext u v
        simp only [xorRangeDevice_density, s0, QuantumState.toDevice_density,
          QuantumState.embedPrefix_density, productDevice_density, deviceToQuantumState_density,
          Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          QuantumState.zero_density, pureState_apply, ket_apply]
        have h_gen (x : Fin (M lam) → Bool) :
            (splitBlock hgen_fit (xorRangeBits 0 (List.ofFn m) x)).1 =
            (splitBlock (by dsimp [off]; omega : outW lam + S.gen.width lam ≤ off 0)
              (xorRangeBits 0 (List.ofFn m)
                (QuantumState.splitPrefix (hoff_le 0 (Nat.zero_le _)) x).1)).1 := by
          funext i
          simp only [splitBlock_apply, QuantumState.splitPrefix_apply, xorRangeBits_apply,
            List.length_ofFn,
            show ¬ (0 ≤ outW lam + i.val ∧ outW lam + i.val < 0 + K lam) by dsimp [outW]; omega,
            ↓reduceIte]
          exact congrArg x (Fin.ext rfl)
        have h_zero (x : Fin (M lam) → Bool) :
            ((splitBlock hgen_fit (xorRangeBits 0 (List.ofFn m) x)).2 = fun _ => false) ↔
            ((splitBlock (by dsimp [off]; omega : outW lam + S.gen.width lam ≤ off 0)
                (xorRangeBits 0 (List.ofFn m)
                  (QuantumState.splitPrefix (hoff_le 0 (Nat.zero_le _)) x).1)).2 =
                (fun _ => false) ∧
             (QuantumState.splitPrefix (hoff_le 0 (Nat.zero_le _)) x).2 = fun _ => false) := by
          constructor
          · intro h
            refine ⟨funext fun j => ?_, funext fun j => ?_⟩
            · have hj_lt : j.val < outW lam := by have := j.isLt; omega
              have hj := congrFun h ⟨j.val, by dsimp [M, outW] at *; omega⟩
              simp only [splitBlock_apply, QuantumState.splitPrefix_apply, xorRangeBits_apply,
                List.length_ofFn, hj_lt, ↓reduceIte] at hj ⊢
              have hfx : x (Fin.castLE (hoff_le 0 (Nat.zero_le _)) ⟨j.val, by dsimp [off]; omega⟩) =
                  x ⟨j.val, lt_of_lt_of_le hj_lt ((hout_off 0).trans (hoff_le 0 (Nat.zero_le _)))⟩
                    :=
                congrArg x (Fin.ext rfl)
              simpa only [hfx] using hj
            · have hj := congrFun h ⟨outW lam + j.val, by dsimp [off, M] at *; omega⟩
              simp only [splitBlock_apply, QuantumState.splitPrefix_apply, xorRangeBits_apply,
                List.length_ofFn, show ¬ (outW lam + j.val < outW lam) by omega,
                show ¬ (0 ≤ outW lam + j.val + S.gen.width lam ∧
                  outW lam + j.val + S.gen.width lam < 0 + K lam) by dsimp [outW]; omega,
                ↓reduceIte] at hj ⊢
              exact (congrArg x (Fin.ext (by dsimp [off]; omega))).trans hj
          · rintro ⟨ha, hb⟩; funext j
            simp only [splitBlock_apply]
            by_cases hj : j.val < outW lam
            · have := congrFun ha ⟨j.val, by omega⟩
              simp only [splitBlock_apply, QuantumState.splitPrefix_apply, xorRangeBits_apply,
                List.length_ofFn, hj, ↓reduceIte] at this ⊢
              have hfx : x (Fin.castLE (hoff_le 0 (Nat.zero_le _)) ⟨j.val, by dsimp [off]; omega⟩) =
                  x ⟨j.val, lt_of_lt_of_le hj ((hout_off 0).trans (hoff_le 0 (Nat.zero_le _)))⟩ :=
                congrArg x (Fin.ext rfl)
              simpa only [hfx] using this
            · have := congrFun hb ⟨j.val - outW lam, by dsimp [off, M] at *; omega⟩
              simp only [QuantumState.splitPrefix_apply] at this
              simp only [xorRangeBits_apply, List.length_ofFn, hj,
                show ¬ (0 ≤ j.val + S.gen.width lam ∧ j.val + S.gen.width lam < 0 + K lam) by
                  dsimp [outW] at hj; omega, ↓reduceIte]
              exact (congrArg x (Fin.ext (by dsimp [off]; omega))).trans this
        rw [h_gen u.1, h_gen v.1]
        by_cases hu : (splitBlock hgen_fit (xorRangeBits 0 (List.ofFn m) u.1)).2 = fun _ => false
        · have hu' := (h_zero u.1).mp hu
          by_cases hv : (splitBlock hgen_fit (xorRangeBits 0 (List.ofFn m) v.1)).2 = fun _ => false
          · have hv' := (h_zero v.1).mp hv
            rw [ite_eq_left hu, ite_eq_left hv, ite_eq_left hu'.1, ite_eq_left hu'.2,
              ite_eq_left hv'.1, ite_eq_left hv'.2, star_one]; ring
          · have hv' := mt (h_zero v.1).mpr hv
            by_cases hva : (splitBlock (by dsimp [off]; omega : outW lam + S.gen.width lam ≤ off 0)
                (xorRangeBits 0 (List.ofFn m)
                  (QuantumState.splitPrefix (hoff_le 0 (Nat.zero_le _)) v.1).1)).2 =
                fun _ => false
            · have hvb : (QuantumState.splitPrefix (hoff_le 0 (Nat.zero_le _)) v.1).2 ≠
                  fun _ => false := fun hb => hv' ⟨hva, hb⟩
              rw [ite_eq_right hv, ite_eq_right hvb, star_zero]; ring
            · rw [ite_eq_right hv, ite_eq_right hva, star_zero]; ring
        · have hu' := mt (h_zero u.1).mpr hu
          by_cases hua : (splitBlock (by dsimp [off]; omega : outW lam + S.gen.width lam ≤ off 0)
              (xorRangeBits 0 (List.ofFn m)
                (QuantumState.splitPrefix (hoff_le 0 (Nat.zero_le _)) u.1).1)).2 =
              fun _ => false
          · have hub : (QuantumState.splitPrefix (hoff_le 0 (Nat.zero_le _)) u.1).2 ≠
                fun _ => false := fun hb => hu' ⟨hua, hb⟩
            rw [ite_eq_right hu, ite_eq_right hub]; ring
          · rw [ite_eq_right hu, ite_eq_right hua]; ring
      · rfl
    have hs0_zero : ∀ a b : (Fin (off 0) → Bool) × Unit,
        (∃ i : Fin (off 0), K lam ≤ i.val ∧ i.val < outW lam ∧ (a.1 i = true ∨ b.1 i = true)) →
        s0.density a b = 0 := by
      rintro a b ⟨i, hi1, hi2, hab⟩
      simp only [s0, xorRangeDevice_density, productDevice_density, QuantumState.zero_density,
        pureState_apply, ket_apply]
      have hbad (x : Fin (off 0) → Bool) (hx : x i = true) :
          (splitBlock (by dsimp [off]; omega : outW lam + S.gen.width lam ≤ off 0)
            (xorRangeBits 0 (List.ofFn m) x)).2 ≠ fun _ => false := by
        intro heq
        have h := congrFun heq ⟨i.val, by omega⟩
        simp only [splitBlock_apply, xorRangeBits_apply, List.length_ofFn, hi2,
          show ¬ (0 ≤ i.val ∧ i.val < 0 + K lam) by omega, ↓reduceIte] at h
        rw [hx] at h; exact Bool.noConfusion h
      rcases hab with ha | hb
      · rw [ite_eq_right (hbad a.1 ha)]; ring
      · rw [ite_eq_right (hbad b.1 hb), star_zero]; ring
    have hs0_trace :
        (deviceToQuantumState s0).traceSuffix (hout_off 0) =
          efiState m (fun _ => QuantumState.zero (Q_cap lam)) := by
      apply QuantumState.ext; ext u v
      simp only [QuantumState.traceSuffix_density, partialTraceRight_apply, Matrix.reindex_apply,
        Equiv.symm_symm, Matrix.submatrix_apply, deviceToQuantumState_density, s0,
        xorRangeDevice_density, productDevice_density, QuantumState.zero_density, pureState_apply,
        ket_apply, efiState_eq_tensor, QuantumState.tensor_density, QuantumState.basis_density,
        tensorTuple_density, Matrix.kroneckerMap_apply]
      have hp_arg (x : Fin (outW lam) → Bool) (z : Fin (off 0 - outW lam) → Bool) :
          (splitBlock (by dsimp [off]; omega : outW lam + S.gen.width lam ≤ off 0)
            (xorRangeBits 0 (List.ofFn m)
              ((QuantumState.splitPrefix (hout_off 0)).symm (x, z)))).1 =
          fun j => z ⟨j.val, by dsimp [off]; omega⟩ := by
        funext j
        simp only [splitBlock_apply, xorRangeBits_apply,
          QuantumState.splitPrefix_symm_apply,
          List.length_ofFn,
          show ¬ (0 ≤ outW lam + j.val ∧ outW lam + j.val < 0 + K lam) by dsimp [outW]; omega,
          show ¬ (outW lam + j.val < outW lam) by omega, ↓reduceIte, ↓reduceDIte]
        exact congrArg z (Fin.ext (by dsimp; omega))
      have hx_iff (x : Fin (outW lam) → Bool) (z : Fin (off 0 - outW lam) → Bool) :
          ((splitBlock (by dsimp [off]; omega : outW lam + S.gen.width lam ≤ off 0)
            (xorRangeBits 0 (List.ofFn m)
              ((QuantumState.splitPrefix (hout_off 0)).symm (x, z)))).2 = fun _ => false) ↔
          ((QuantumState.splitAdd (K lam) (K lam * Q_cap lam) x).1 = m ∧
           ∀ i : Fin (K lam), (fun j : Fin (Q_cap lam) =>
             (QuantumState.splitAdd (K lam) (K lam * Q_cap lam) x).2 ⟨i.val * Q_cap lam + j.val, by
               calc i.val * Q_cap lam + j.val < i.val * Q_cap lam + Q_cap lam :=
                     Nat.add_lt_add_left j.isLt _
                 _ = (i.val + 1) * Q_cap lam := by ring
                 _ ≤ K lam * Q_cap lam := Nat.mul_le_mul_right _ i.isLt⟩) = fun _ => false) := by
        constructor
        · intro h
          refine ⟨funext fun i => ?_, fun i => funext fun j => ?_⟩
          · have hi := congrFun h ⟨i.val, by have := i.isLt; dsimp [outW] at *; omega⟩
            simp only [splitBlock_apply, xorRangeBits_apply,
              QuantumState.splitPrefix_symm_apply,
              List.length_ofFn, show i.val < outW lam by dsimp [outW]; omega,
              show 0 ≤ i.val ∧ i.val < 0 + K lam by omega, and_self, ↓reduceIte, ↓reduceDIte] at hi
            have hget : (List.ofFn m).getD (i.val - 0) false = m i := by
              rw [Nat.sub_zero, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
                List.getElem_ofFn, Option.getD_some]
            rw [hget] at hi
            simp only [QuantumState.splitAdd_apply]
            have hcast_i : x (Fin.castAdd (K lam * Q_cap lam) i) =
                x ⟨i.val, by dsimp [outW]; omega⟩ := congrArg x (Fin.ext rfl)
            rw [hcast_i]
            cases hx' : x ⟨i.val, by dsimp [outW]; omega⟩ <;> cases hm' : m i <;> simp_all
          · have hlt : i.val * Q_cap lam + j.val < K lam * Q_cap lam := by
              calc i.val * Q_cap lam + j.val < i.val * Q_cap lam + Q_cap lam :=
                    Nat.add_lt_add_left j.isLt _
                _ = (i.val + 1) * Q_cap lam := by ring
                _ ≤ K lam * Q_cap lam := Nat.mul_le_mul_right _ i.isLt
            have hi := congrFun h ⟨K lam + (i.val * Q_cap lam + j.val), by
              dsimp [outW] at *; omega⟩
            simp only [splitBlock_apply, xorRangeBits_apply,
              QuantumState.splitPrefix_symm_apply,
              List.length_ofFn,
              show K lam + (i.val * Q_cap lam + j.val) < outW lam by dsimp [outW]; omega,
              show ¬ (0 ≤ K lam + (i.val * Q_cap lam + j.val) ∧
                K lam + (i.val * Q_cap lam + j.val) < 0 + K lam) by omega, ↓reduceIte,
              ↓reduceDIte] at hi
            simp only [QuantumState.splitAdd_apply]
            exact (congrArg x (Fin.ext rfl)).trans hi
        · rintro ⟨hm1, hrest⟩; funext a
          have ha_out : a.val < outW lam := by have := a.isLt; omega
          simp only [splitBlock_apply, xorRangeBits_apply,
            QuantumState.splitPrefix_symm_apply,
            List.length_ofFn, ha_out, ↓reduceIte, ↓reduceDIte]
          by_cases ha : a.val < K lam
          · simp only [show 0 ≤ a.val ∧ a.val < 0 + K lam by omega, and_self, ↓reduceIte]
            have hget : (List.ofFn m).getD (a.val - 0) false = m ⟨a.val, ha⟩ := by
              rw [Nat.sub_zero, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact ha),
                List.getElem_ofFn, Option.getD_some]
            rw [hget]
            have := congrFun hm1 ⟨a.val, ha⟩
            simp only [QuantumState.splitAdd_apply] at this
            have hcast_a : x ⟨a.val, ha_out⟩ = x (Fin.castAdd (K lam * Q_cap lam) ⟨a.val, ha⟩) :=
              congrArg x (Fin.ext rfl)
            rw [hcast_a, this, Bool.xor_self]
          · simp only [show ¬ (0 ≤ a.val ∧ a.val < 0 + K lam) by omega, ↓reduceIte]
            have hQpos : 0 < Q_cap lam := by
              by_contra h0; push Not at h0
              have : Q_cap lam = 0 := by omega
              dsimp [outW] at ha_out; rw [this, mul_zero, add_zero] at ha_out; omega
            have hdiv : (a.val - K lam) / Q_cap lam < K lam :=
              Nat.div_lt_of_lt_mul (by
                rw [Nat.mul_comm]; dsimp [outW] at ha_out; omega)
            have hmod : (a.val - K lam) % Q_cap lam < Q_cap lam := Nat.mod_lt _ hQpos
            have := congrFun (hrest ⟨(a.val - K lam) / Q_cap lam, hdiv⟩)
              ⟨(a.val - K lam) % Q_cap lam, hmod⟩
            simp only [QuantumState.splitAdd_apply] at this
            convert this using 2; apply Fin.ext
            have hdm := Nat.div_add_mod (a.val - K lam) (Q_cap lam)
            rw [Nat.mul_comm] at hdm; dsimp; omega
      simp_rw [hp_arg]
      have hoff0_w : off 0 - outW lam = S.gen.width lam := by dsimp [off]; omega
      let ez : (Fin (off 0 - outW lam) → Bool) ≃ (Fin (S.gen.width lam) → Bool) :=
        Equiv.arrowCongr (finCongr hoff0_w) (Equiv.refl Bool)
      have htr1 : ∑ z : Fin (off 0 - outW lam) → Bool,
          p.2.density ((fun j => z ⟨j.val, by dsimp [off]; omega⟩), ())
            ((fun j => z ⟨j.val, by dsimp [off]; omega⟩), ()) = 1 := by
        have h1 : (∑ z : (Fin (S.gen.width lam) → Bool) × Unit, p.2.density z z) = 1 :=
          p.2.isDensityMatrix.trace_eq_one
        rw [Fintype.sum_prod_type] at h1
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h1
        rw [← h1, ← Equiv.sum_comp ez]
        rfl
      have hprod_ite (P : Fin (K lam) → Prop) [DecidablePred P] :
          (∏ i : Fin (K lam), if P i then (1 : ℂ) else 0) = if ∀ i : Fin (K lam), P i then 1 else 0
          := by
        by_cases h : ∀ i : Fin (K lam), P i
        · simp [h]
        · rw [ite_eq_right h]; push Not at h; obtain ⟨i, hi⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp_rw [hx_iff]
      have h_star_ite (A : Prop) [Decidable A] :
          star (if A then (1 : ℂ) else 0) = if A then (1 : ℂ) else 0 := by
        by_cases hA : A <;> simp [hA]
      have h_and_ite (A B : Prop) [Decidable A] [Decidable B] :
          (if A ∧ B then (1 : ℂ) else 0) = (if A then 1 else 0) * (if B then 1 else 0) := by
        by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
      rw [← Finset.sum_mul, htr1, one_mul, Finset.prod_mul_distrib]
      simp_rw [h_star_ite, h_and_ite]
      rw [hprod_ite, hprod_ite]
      ring
    -- Loop invariant by induction on `step ≤ K lam`.
    let encBit (i : Fin (K lam)) : Bool := if mode then false else m i
    let encDist (i : Fin (K lam)) : PMF (QuantumState (Q_cap lam)) :=
      (S.enc.eval (encPair encBits encBits (p.1, [encBit i]))).map fun ct =>
        ct.embedPrefix (henc_out_le lam p.1 (encBit i) hsk)
    have hloop : ∀ (step : ℕ) (hst : step ≤ K lam),
        ∃ μ_st : PMF (DeviceState (off step) Unit Unit),
          ProbOracleComp.runWith (qHandler (M lam))
            (OracleComp.iterate step
              (fun idx => do
                let bit := if mode then false else (List.ofFn m).getD idx false
                let inp := encPair encBits encBits (p.1, [bit])
                let off_i := outW lam + S.gen.width lam + idx * W_enc lam
                let _ ← shiftProgram off_i (S.enc.width inp.length) (S.enc.program inp)
                swapBlock (K lam + idx * Q_cap lam) off_i (S.enc.outWidth inp.length)
                pure (idx + 1)) 0)
            ((deviceToQuantumState s0).toDevice (hoff_le 0 (Nat.zero_le _))) =
          μ_st.map (fun s_pre => (step, (deviceToQuantumState s_pre).toDevice (hoff_le step hst))) ∧
          (∀ s_pre ∈ μ_st.support, ∀ a b : (Fin (off step) → Bool) × Unit,
            (∃ i : Fin (off step), K lam + step * Q_cap lam ≤ i.val ∧ i.val < outW lam ∧
              (a.1 i = true ∨ b.1 i = true)) → s_pre.density a b = 0) ∧
          μ_st.map (fun s_pre => (deviceToQuantumState s_pre).traceSuffix (hout_off step)) =
            (pmfPi fun i : Fin step => encDist ⟨i.val, lt_of_lt_of_le i.isLt hst⟩).map
              fun cts => efiState m (efiPadCts step cts) := by
      intro step
      induction step with
      | zero =>
        intro _
        refine ⟨PMF.pure s0, ?_, ?_, ?_⟩
        · simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
        · intro s_pre hs_pre a b hi
          rw [PMF.mem_support_pure_iff] at hs_pre; subst hs_pre
          exact hs0_zero a b (by simpa using hi)
        · rw [pmf_map_pure]
          simp only [pmfPi_zero, pmf_map_pure, hs0_trace]
          have hpad0 : efiPadCts (K := K lam) 0 Fin.elim0 =
              fun _ => QuantumState.zero (Q_cap lam) := by
            funext i; simp [efiPadCts]
          rw [hpad0]
      | succ step ih =>
        intro hst
        obtain ⟨μ_st, hrun_st, hzero_st, htr_st⟩ := ih (by omega)
        let cur : Fin (K lam) := ⟨step, by omega⟩
        have hbit_eq : (if mode then false else (List.ofFn m).getD step false) = encBit cur := by
          cases mode
          · dsimp only [encBit, cur]
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
            rfl
          · rfl
        let inp := encPair encBits encBits (p.1, [encBit cur])
        let w_e := S.enc.width inp.length
        let q_ct := S.enc.outWidth inp.length
        have hwe : w_e ≤ W_enc lam := henc_w_le lam p.1 (encBit cur) hsk
        have hqcap : q_ct ≤ Q_cap lam := henc_out_le lam p.1 (encBit cur) hsk
        have hqw : q_ct ≤ w_e := S.enc.outWidth_le inp.length
        have hslot_out : (K lam + step * Q_cap lam) + q_ct ≤ outW lam := by
          have : (step + 1) * Q_cap lam ≤ K lam * Q_cap lam := Nat.mul_le_mul_right _ hst
          dsimp [outW]; linarith
        have hoff_we_small : off step + w_e ≤ off (step + 1) := by
          dsimp [off]; have : (step + 1) * W_enc lam = step * W_enc lam + W_enc lam := by ring
          omega
        have hoff_we_M : off step + w_e ≤ M lam := hoff_we_small.trans (hoff_le (step + 1) hst)
        have hdisj : (K lam + step * Q_cap lam) + q_ct ≤ off step ∨
            off step + q_ct ≤ K lam + step * Q_cap lam := Or.inl (hslot_out.trans (hout_off step))
        have hsw_b1 : (K lam + step * Q_cap lam) + q_ct ≤ off (step + 1) :=
          (hslot_out.trans (hout_off step)).trans (by omega)
        have hsw_b2 : off step + q_ct ≤ off (step + 1) := by omega
        let swS := blockSwapEquiv (m := off (step + 1)) (K lam + step * Q_cap lam) (off step) q_ct
          hsw_b1 hsw_b2 hdisj
        let encRun := ProbOracleComp.runWith (qHandler w_e) (S.enc.program inp) (zeroDevice w_e)
        let combine (s_pre : DeviceState (off step) Unit Unit) (s_e : DeviceState w_e Unit Unit) :
            DeviceState (off (step + 1)) Unit Unit :=
          permDevice swS (productDevice (off := off step) hoff_we_small s_e
            ((deviceToQuantumState s_pre).embedPrefix (by omega : off step ≤ off (step + 1) - w_e)))
        let μ_next : PMF (DeviceState (off (step + 1)) Unit Unit) :=
          μ_st.bind fun s_pre => encRun.map fun r => combine s_pre r.2
        refine ⟨μ_next, ?_, ?_, ?_⟩
        · rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, hrun_st, PMF.bind_map,
            PMF.map_bind]
          refine pmf_bind_congr_support _ _ _ fun s_pre _ => ?_
          dsimp only [Function.comp_apply]
          simp only [hbit_eq]
          rw [toDevice_eq_productDevice_zero hoff_we_M s_pre, ProbOracleComp.runWith_bind,
            runWith_shiftProgram_product hoff_we_M, PMF.bind_map, PMF.map_comp]
          congr 1; funext r
          dsimp only [Function.comp_apply]
          rw [ProbOracleComp.runWith_bind, runWith_swapBlock _ _ _
              (hsw_b1.trans (hoff_le (step + 1) hst)) (hsw_b2.trans (hoff_le (step + 1) hst)) hdisj,
            PMF.pure_bind, ProbOracleComp.runWith_pure]
          congr 2
          exact permDevice_swap_toDevice (hslot_out.trans (hout_off step)) hqw hoff_we_small
            (hoff_le (step + 1) hst) s_pre r.2
        · intro s_next hs_next a b ⟨i, hi1, hi2, hab⟩
          rw [PMF.mem_support_bind_iff] at hs_next
          obtain ⟨s_pre, hs_pre, h2⟩ := hs_next
          rw [PMF.mem_support_map_iff] at h2
          obtain ⟨r, -, rfl⟩ := h2
          simp only [combine, permDevice_density, productDevice_density,
            QuantumState.embedPrefix_density, deviceToQuantumState_density, Matrix.reindex_apply,
            Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
          have hstQ : (step + 1) * Q_cap lam = step * Q_cap lam + Q_cap lam := by ring
          have hsw_fix : swS i = i := by
            have hn1 : ¬ (K lam + step * Q_cap lam ≤ i.val ∧
                i.val < K lam + step * Q_cap lam + q_ct) := by omega
            have hn2 : ¬ (off step ≤ i.val ∧ i.val < off step + q_ct) := by
              have := hout_off step; omega
            simp only [swS, blockSwapEquiv_apply, hn1, hn2, ↓reduceDIte]
          have hzero_val : s_pre.density
              ((QuantumState.splitPrefix (by omega : off step ≤ off (step + 1) - w_e)
                (splitBlock hoff_we_small (a.1 ∘ swS)).2).1, ())
              ((QuantumState.splitPrefix (by omega : off step ≤ off (step + 1) - w_e)
                (splitBlock hoff_we_small (b.1 ∘ swS)).2).1, ()) = 0 := by
            apply hzero_st s_pre hs_pre
            have hi_off : i.val < off step := lt_of_lt_of_le hi2 (hout_off step)
            refine ⟨⟨i.val, hi_off⟩, by dsimp; omega, hi2, ?_⟩
            have heval (x : Fin (off (step + 1)) → Bool) :
                (QuantumState.splitPrefix (by omega : off step ≤ off (step + 1) - w_e)
                  (splitBlock hoff_we_small (x ∘ swS)).2).1 ⟨i.val, hi_off⟩ = x i := by
              simp only [QuantumState.splitPrefix_apply, splitBlock_apply,
                Function.comp_apply,
                Fin.val_castLE, hi_off, ↓reduceIte]
              exact congrArg x hsw_fix
            simpa only [heval] using hab
          rw [hzero_val]; simp
        · -- Trace-suffix image equals `pmfPi` on `Fin (step + 1)` via `traceSuffix_swap_zero_slot`!
          have hpair_dens (cts : Fin step → QuantumState (Q_cap lam)) (ct_raw : QuantumState q_ct)
              (u v : Fin (outW lam) → Bool) :
              (efiState m (efiPadCts (step + 1) (Fin.snoc cts (ct_raw.embedPrefix hqcap)))).density
                u v =
              (efiState m (efiPadCts step cts)).density
                (fun a : Fin (outW lam) =>
                  if K lam + step * Q_cap lam ≤ a.val ∧
                     a.val < K lam + step * Q_cap lam + q_ct then false else u a)
                (fun a : Fin (outW lam) =>
                  if K lam + step * Q_cap lam ≤ a.val ∧
                     a.val < K lam + step * Q_cap lam + q_ct then false else v a) *
              ct_raw.density
                (fun j : Fin q_ct => u ⟨K lam + step * Q_cap lam + j.val, by omega⟩)
                (fun j : Fin q_ct => v ⟨K lam + step * Q_cap lam + j.val, by omega⟩) :=
            efi_pair_dens_eq (by omega) hqcap m cts ct_raw u v
          classical
          let mergeRaw (ρ : QuantumState (outW lam)) (ct_raw : QuantumState q_ct) :
              QuantumState (outW lam) :=
            if h : ∃ cts : Fin step → QuantumState (Q_cap lam),
                ρ = efiState m (efiPadCts step cts) then
              efiState m (efiPadCts (step + 1)
                (Fin.snoc (Classical.choose h) (ct_raw.embedPrefix hqcap)))
            else ρ
          have hmerge_efi (cts : Fin step → QuantumState (Q_cap lam)) (ct_raw : QuantumState q_ct) :
              mergeRaw (efiState m (efiPadCts step cts)) ct_raw =
                efiState m (efiPadCts (step + 1) (Fin.snoc cts (ct_raw.embedPrefix hqcap))) := by
            have hex : ∃ cts', efiState m (efiPadCts step cts) =
                efiState m (efiPadCts step cts') := ⟨cts, rfl⟩
            dsimp only [mergeRaw]
            rw [dite_eq_left hex]
            apply QuantumState.ext; ext u v
            rw [hpair_dens, hpair_dens, ← Classical.choose_spec hex]
          have hcombine_tr (s_pre : DeviceState (off step) Unit Unit)
            (hs_pre : s_pre ∈ μ_st.support)
              (s_e : DeviceState w_e Unit Unit) :
              (deviceToQuantumState (combine s_pre s_e)).traceSuffix (hout_off (step + 1)) =
                mergeRaw ((deviceToQuantumState s_pre).traceSuffix (hout_off step))
                  ((deviceToQuantumState s_e).traceSuffix hqw) := by
            have hmem : (deviceToQuantumState s_pre).traceSuffix (hout_off step) ∈
                (μ_st.map fun s =>
                  (deviceToQuantumState s).traceSuffix (hout_off step)).support := by
              rw [PMF.mem_support_map_iff]; exact ⟨s_pre, hs_pre, rfl⟩
            rw [htr_st, PMF.mem_support_map_iff] at hmem
            obtain ⟨cts, -, hcts⟩ := hmem
            have hslot_lt (j : Fin q_ct) : K lam + step * Q_cap lam + j.val < off step :=
              lt_of_lt_of_le (by have := j.isLt; omega) (hslot_out.trans (hout_off step))
            have hzs : ∀ p' q' : (Fin (off step) → Bool) × Unit,
                (∃ j : Fin q_ct, p'.1 ⟨K lam + step * Q_cap lam + j.val, hslot_lt j⟩ = true ∨
                  q'.1 ⟨K lam + step * Q_cap lam + j.val, hslot_lt j⟩ = true) →
                s_pre.density p' q' = 0 := by
              rintro p' q' ⟨j, hj⟩
              exact hzero_st s_pre hs_pre p' q'
                ⟨⟨K lam + step * Q_cap lam + j.val, hslot_lt j⟩, by dsimp; omega,
                  by dsimp; have := j.isLt; omega, hj⟩
            have hts := traceSuffix_swap_zero_slot (hout_off step) hoff_we_small hslot_out hqw
              s_pre s_e hzs
            apply QuantumState.ext; ext u v
            rw [hts u v, ← hcts, hmerge_efi, hpair_dens]
          dsimp only [μ_next]
          rw [PMF.map_bind]
          have hstep1 :
              (μ_st.bind fun s_pre =>
                (encRun.map fun r => combine s_pre r.2).map
                  fun s => (deviceToQuantumState s).traceSuffix (hout_off (step + 1))) =
              (μ_st.bind fun s_pre =>
                (S.enc.eval inp).map fun ct_raw =>
                  mergeRaw ((deviceToQuantumState s_pre).traceSuffix (hout_off step)) ct_raw) := by
            refine pmf_bind_congr_support _ _ _ fun s_pre hs_pre => ?_
            rw [PMF.map_comp, QuantumOutputQPT.eval_eq, PMF.map_comp]
            congr 1; funext r
            exact hcombine_tr s_pre hs_pre r.2
          rw [hstep1]
          have hstep2 :
              (μ_st.bind fun s_pre =>
                (S.enc.eval inp).map fun ct_raw =>
                  mergeRaw ((deviceToQuantumState s_pre).traceSuffix (hout_off step)) ct_raw) =
              ((μ_st.map fun s_pre =>
                (deviceToQuantumState s_pre).traceSuffix (hout_off step)).bind fun ρ_pre =>
                  (S.enc.eval inp).map fun ct_raw => mergeRaw ρ_pre ct_raw) := by
            rw [PMF.bind_map]; rfl
          rw [hstep2, htr_st, PMF.bind_map]
          rw [pmfPi_snoc (fun i : Fin (step + 1) => encDist ⟨i.val, lt_of_lt_of_le i.isLt hst⟩),
            PMF.map_bind]
          congr 1; funext cts
          dsimp only [encDist, Function.comp_apply]
          rw [PMF.map_comp, PMF.map_comp]
          congr 1; funext ct_raw
          exact hmerge_efi cts ct_raw
    rw [hs0_toDev]
    obtain ⟨μ_fin, hrun_fin, -, htr_fin⟩ := hloop (K lam) le_rfl
    rw [ProbOracleComp.runWith_bind, hrun_fin, PMF.bind_map, PMF.map_bind]
    have hfin_map :
        (μ_fin.bind fun s_pre =>
          (ProbOracleComp.runWith (qHandler (M lam)) (pure ())
            ((deviceToQuantumState s_pre).toDevice (hoff_le (K lam) le_rfl))).map fun p =>
              (deviceToQuantumState p.2).traceSuffix (by dsimp [M]; omega : outW lam ≤ M lam)) =
        μ_fin.map fun s_pre => (deviceToQuantumState s_pre).traceSuffix (hout_off (K lam)) := by
      rw [← PMF.bind_pure_comp]
      congr 1; funext s_pre
      rw [ProbOracleComp.runWith_pure, pmf_map_pure]
      exact congrArg PMF.pure (traceSuffix_toDevice_eq (hout_off (K lam)) (hoff_le (K lam) le_rfl)
        s_pre)
    dsimp only [Function.comp_apply]
    rw [hfin_map, htr_fin]
    have hpi_eq :
        (pmfPi fun i : Fin (K lam) => encDist ⟨i.val, lt_of_lt_of_le i.isLt le_rfl⟩) =
        pmfPi fun i : Fin (K lam) =>
          (S.enc.eval (encPair encBits encBits (p.1, [if mode then false else m i]))).map
            fun ct => ct.embedPrefix (henc_out_le lam p.1 _ hsk) := rfl
    rw [hpi_eq]
    congr 1; funext cts
    congr 1; funext i
    simp only [efiPadCts, i.isLt, ↓reduceDIte]
  -- Statistical farness (`traceDistance ≥ 1 / 2`) for sufficiently large `λ`.
  have hstatFar : ∃ N : ℕ, ∀ lam ≥ N,
      (1 / 2 : ℝ) ≤
        traceDistance
          (QuantumState.mixDensity (((g false).eval (encUnary lam)).map (QuantumState.cast
            (show (g false).outWidth (encUnary lam).length =
                (L_sk lam + 10) + (L_sk lam + 10) * Q_cap lam by
              simp [g, encUnary_apply, outW, K]))))
          (QuantumState.mixDensity (((g true).eval (encUnary lam)).map (QuantumState.cast
            (show (g true).outWidth (encUnary lam).length =
                (L_sk lam + 10) + (L_sk lam + 10) * Q_cap lam by
              simp [g, encUnary_apply, outW, K])))) := by
    have hcorrF := S.correct (fun _ => [false]) (PolynomiallyBounded.const 1)
    have hcorrT := S.correct (fun _ => [true]) (PolynomiallyBounded.const 1)
    let errF_nn (lam : ℕ) : ℝ≥0 :=
      (((S.gen.eval (encUnary lam)).bind fun sk =>
        (S.enc.eval (encPair encBits encBits (sk, [false]))).bind fun ct =>
          (S.dec.eval sk ct).map fun msg' => decide (msg' ≠ [false])) true).toNNReal
    let errT_nn (lam : ℕ) : ℝ≥0 :=
      (((S.gen.eval (encUnary lam)).bind fun sk =>
        (S.enc.eval (encPair encBits encBits (sk, [true]))).bind fun ct =>
          (S.dec.eval sk ct).map fun msg' => decide (msg' ≠ [true])) true).toNNReal
    have hneg : Negligible (fun lam => errF_nn lam + errT_nn lam) := hcorrF.add hcorrT
    let Ck : ℝ≥0 := (cg * 2 ^ dg + 11 : ℕ)
    have hCk_pos : (0 : ℝ≥0) < Ck := by dsimp [Ck]; positivity
    have hev := (hneg (dg + 1)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ≥0) < 1 / (8 * Ck)))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N0, hN0⟩ := hev
    refine ⟨max N0 1, fun lam hlam => ?_⟩
    have hlam_ge1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
    have hlam_N0 : N0 ≤ lam := le_trans (le_max_left _ _) hlam
    have hlen_bit (sk : List Bool) (b : Bool) :
        (encPair encBits encBits (sk, [b])).length =
          (encPair encBits encBits (sk, [false])).length := by
      simp [encBits_apply]
    let trivPOVM : POVM (Option Bool) (Fin (Q_cap lam) → Bool) :=
      { effect := fun o => if o = none then 1 else 0
        posSemidef := fun o => by
          split_ifs
          · exact Matrix.PosSemidef.one
          · exact Matrix.PosSemidef.zero
        sum_effect := by rw [Fintype.sum_option, Fintype.sum_bool]; simp }
    let E (sk : List Bool) : POVM (Option Bool) (Fin (Q_cap lam) → Bool) :=
      if hsk : sk.length ≤ L_sk lam then
        Classical.choose (exists_decPOVM S.dec sk (henc_out_le lam sk false hsk))
      else trivPOVM
    let encD (sk : List Bool) (b : Bool) : PMF (QuantumState (Q_cap lam)) :=
      if hsk : sk.length ≤ L_sk lam then
        (S.enc.eval (encPair encBits encBits (sk, [b]))).map
          fun ct => ct.embedPrefix (henc_out_le lam sk b hsk)
      else PMF.pure (QuantumState.zero (Q_cap lam))
    have herr_eq (b : Bool) :
        ((((S.gen.eval (encUnary lam)).bind fun sk =>
          (S.enc.eval (encPair encBits encBits (sk, [b]))).bind fun ct =>
            (S.dec.eval sk ct).map fun msg' => decide (msg' ≠ [b])) true).toNNReal : ℝ) =
        ∑' sk, ((S.gen.eval (encUnary lam)) sk).toReal *
          (1 - (E sk).densityProb (QuantumState.mixDensity (encD sk b)) (some b)) := by
      have htoR : ∀ x : ENNReal, (x.toNNReal : ℝ) = x.toReal := fun _ => rfl
      rw [htoR, PMF.bind_apply, ENNReal.tsum_toReal_eq (fun sk =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine tsum_congr fun sk => ?_
      rw [ENNReal.toReal_mul]
      by_cases hsk_s : sk ∈ (S.gen.eval (encUnary lam)).support
      · have hsk : sk.length ≤ L_sk lam := hsk_bound lam sk hsk_s
        congr 1
        let q_f := S.enc.outWidth (encPair encBits encBits (sk, [false])).length
        let q_b := S.enc.outWidth (encPair encBits encBits (sk, [b])).length
        have hq_eq : q_b = q_f := congrArg S.enc.outWidth (hlen_bit sk b)
        have hE_spec : ∀ ct : QuantumState q_f,
            (E sk).densityProb (ct.embedPrefix (henc_out_le lam sk false hsk)).density (some b) =
              (((S.dec.eval sk ct).map fun w => decide (w = [b])) true).toReal := by
          intro ct
          simp only [E, hsk, ↓reduceDIte]
          exact Classical.choose_spec (exists_decPOVM S.dec sk (henc_out_le lam sk false hsk)) ct b
        have hct_eq (ct : QuantumState q_b) :
            (((S.dec.eval sk ct).map fun msg' => decide (msg' ≠ [b])) true).toReal =
              1 - (E sk).densityProb
                (ct.embedPrefix (henc_out_le lam sk b hsk)).density (some b) := by
          have hcomp :
              (((S.dec.eval sk ct).map fun msg' => decide (msg' ≠ [b])) true).toReal +
              (((S.dec.eval sk ct).map fun msg' => decide (msg' = [b])) true).toReal = 1 := by
            let ν := (S.dec.eval sk ct).map fun msg' => decide (msg' = [b])
            have hnot : ((S.dec.eval sk ct).map fun msg' => decide (msg' ≠ [b])) true =
              ν false := by
              rw [PMF.map_apply, PMF.map_apply]
              refine tsum_congr fun w => ?_
              by_cases hw : w = [b] <;> simp [hw]
            rw [hnot, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
            have hsum1 : ν false + ν true = 1 := by
              have h := ν.tsum_coe
              rw [tsum_fintype, Fintype.sum_bool, add_comm] at h
              exact h
            rw [hsum1, ENNReal.toReal_one]
          have hcast :
              (E sk).densityProb (ct.embedPrefix (henc_out_le lam sk b hsk)).density (some b) =
                (((S.dec.eval sk ct).map fun w => decide (w = [b])) true).toReal := by
            have hcast_both (q1 q2 : ℕ) (hq : q1 = q2) (h1 : q1 ≤ Q_cap lam) (h2 : q2 ≤ Q_cap lam)
                (ct' : QuantumState q1) :
                (ct'.cast hq).embedPrefix h2 = ct'.embedPrefix h1 ∧
                S.dec.eval sk (ct'.cast hq) = S.dec.eval sk ct' := by
              subst hq; exact ⟨rfl, rfl⟩
            have h1 := hE_spec (ct.cast hq_eq)
            obtain ⟨hemb, hdec_cast⟩ := hcast_both q_b q_f hq_eq
              (henc_out_le lam sk b hsk) (henc_out_le lam sk false hsk) ct
            rw [hemb, hdec_cast] at h1
            exact h1
          linarith
        let encRaw := S.enc.eval (encPair encBits encBits (sk, [b]))
        rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun ct =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
        simp_rw [ENNReal.toReal_mul, hct_eq]
        have hbd (ct : QuantumState q_b) :
            0 ≤ (E sk).densityProb (ct.embedPrefix (henc_out_le lam sk b hsk)).density (some b) ∧
            (E sk).densityProb (ct.embedPrefix (henc_out_le lam sk b hsk)).density (some b) ≤
              1 := by
          have hdm := (ct.embedPrefix (henc_out_le lam sk b hsk)).isDensityMatrix
          refine ⟨(E sk).densityProb_nonneg hdm.posSemidef _, ?_⟩
          have hsum := (E sk).sum_densityProb (ct.embedPrefix (henc_out_le lam sk b hsk)).density
          rw [hdm.trace_eq_one, Complex.one_re] at hsum
          rw [← hsum]
          exact Finset.single_le_sum (fun o _ => (E sk).densityProb_nonneg hdm.posSemidef o)
            (Finset.mem_univ (some b))
        have hsumm_p : Summable fun ct : QuantumState q_b =>
            (encRaw ct).toReal *
              (E sk).densityProb (ct.embedPrefix (henc_out_le lam sk b hsk)).density (some b) :=
          Summable.of_nonneg_of_le
            (fun ct => mul_nonneg ENNReal.toReal_nonneg (hbd ct).1)
            (fun ct => mul_le_of_le_one_right ENNReal.toReal_nonneg (hbd ct).2)
            (summable_pmf_toReal encRaw)
        have hsplit :
            (∑' ct, (encRaw ct).toReal *
              (1 - (E sk).densityProb
                (ct.embedPrefix (henc_out_le lam sk b hsk)).density (some b))) =
            1 - ∑' ct, (encRaw ct).toReal *
              (E sk).densityProb (ct.embedPrefix (henc_out_le lam sk b hsk)).density (some b) := by
          simp_rw [mul_sub, mul_one]
          rw [Summable.tsum_sub (summable_pmf_toReal encRaw) hsumm_p, tsum_pmf_toReal]
        rw [hsplit]
        congr 1
        have hencD_eq : encD sk b =
          encRaw.map fun ct => ct.embedPrefix (henc_out_le lam sk b hsk) := by
          simp only [encD, hsk, ↓reduceDIte, encRaw]
        rw [hencD_eq, densityProb_mixDensity_map]
      · have h0 : (S.gen.eval (encUnary lam)) sk = 0 := by
          simpa [PMF.mem_support_iff] using hsk_s
        rw [h0]; simp
    have hK_le : ((L_sk lam + 10 : ℕ) : ℝ) ≤ (Ck : ℝ) * (lam : ℝ) ^ (dg + 1) := by
      have hlam_pos : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_ge1
      have h1 : ((lam + 1 : ℕ) : ℝ) ≤ 2 * (lam : ℝ) := by push_cast; linarith
      have hpow1 : ((lam + 1 : ℕ) : ℝ) ^ dg ≤ (2 : ℝ) ^ dg * (lam : ℝ) ^ dg := by
        calc ((lam + 1 : ℕ) : ℝ) ^ dg ≤ (2 * (lam : ℝ)) ^ dg :=
              pow_le_pow_left₀ (by positivity) h1 dg
          _ = (2 : ℝ) ^ dg * (lam : ℝ) ^ dg := mul_pow _ _ _
      have hpow_le : (lam : ℝ) ^ dg ≤ (lam : ℝ) ^ (dg + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ lam) dg]
      have h1_le : (1 : ℝ) ≤ (lam : ℝ) ^ (dg + 1) := one_le_pow₀ hlam_pos
      dsimp only [L_sk, Ck]
      push_cast at hpow1 ⊢
      have hterm1 : (cg : ℝ) * ((lam : ℝ) + 1) ^ dg ≤
        (cg : ℝ) * (2 : ℝ) ^ dg * (lam : ℝ) ^ (dg + 1) := by
        calc (cg : ℝ) * ((lam : ℝ) + 1) ^ dg
            ≤ (cg : ℝ) * ((2 : ℝ) ^ dg * (lam : ℝ) ^ dg) :=
              mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)
          _ = (cg : ℝ) * (2 : ℝ) ^ dg * (lam : ℝ) ^ dg := by ring
          _ ≤ (cg : ℝ) * (2 : ℝ) ^ dg * (lam : ℝ) ^ (dg + 1) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
      linarith
    have herr_small : ((L_sk lam + 10 : ℕ) : ℝ) * ((errF_nn lam : ℝ) + (errT_nn lam : ℝ)) ≤
        1 / 8 := by
      have hlt0 := hN0 lam hlam_N0
      dsimp only at hlt0
      have hlt : (((lam : ℝ≥0) ^ (dg + 1) * (errF_nn lam + errT_nn lam) : ℝ≥0) : ℝ) <
          ((1 / (8 * Ck) : ℝ≥0) : ℝ) := by
        exact_mod_cast hlt0
      have hCkR : (0 : ℝ) < (Ck : ℝ) := by exact_mod_cast hCk_pos
      have hmul : (Ck : ℝ) * ((lam : ℝ) ^ (dg + 1) * ((errF_nn lam : ℝ) + (errT_nn lam : ℝ))) <
          1 / 8 := by
        have h1 : (Ck : ℝ) * (1 / (8 * (Ck : ℝ))) = 1 / 8 := by field_simp
        have hlt' : (lam : ℝ) ^ (dg + 1) * ((errF_nn lam : ℝ) + (errT_nn lam : ℝ)) <
            1 / (8 * (Ck : ℝ)) := by simpa using hlt
        calc (Ck : ℝ) * ((lam : ℝ) ^ (dg + 1) * ((errF_nn lam : ℝ) + (errT_nn lam : ℝ)))
            < (Ck : ℝ) * (1 / (8 * (Ck : ℝ))) := mul_lt_mul_of_pos_left hlt' hCkR
          _ = 1 / 8 := h1
      have hnn : 0 ≤ (errF_nn lam : ℝ) + (errT_nn lam : ℝ) := by positivity
      calc ((L_sk lam + 10 : ℕ) : ℝ) * ((errF_nn lam : ℝ) + (errT_nn lam : ℝ))
          ≤ ((Ck : ℝ) * (lam : ℝ) ^ (dg + 1)) * ((errF_nn lam : ℝ) + (errT_nn lam : ℝ)) :=
            mul_le_mul_of_nonneg_right hK_le hnn
        _ = (Ck : ℝ) * ((lam : ℝ) ^ (dg + 1) * ((errF_nn lam : ℝ) + (errT_nn lam : ℝ))) := by ring
        _ ≤ 1 / 8 := le_of_lt hmul
    have hdist := efi_traceDistance_ge (S.gen.eval (encUnary lam)) (hsk_bound lam) encD E
      (errF_nn lam : ℝ) (errT_nn lam : ℝ) (herr_eq false) (herr_eq true) herr_small
    rw [heval_g false lam, heval_g true lam]
    have hpmf0 :
        ((S.gen.eval (encUnary lam)).bind fun sk =>
          (PMF.uniformOfFintype (BitString (K lam))).bind fun m =>
            if hsk : sk.length ≤ L_sk lam then
              (pmfPi fun i : Fin (K lam) =>
                (S.enc.eval (encPair encBits encBits (sk, [if false then false else m i]))).map
                  fun ct => ct.embedPrefix (henc_out_le lam sk _ hsk)).map
                fun cts => efiState m cts
            else PMF.pure (QuantumState.zero (outW lam))) =
        ((S.gen.eval (encUnary lam)).bind fun sk =>
          (PMF.uniformOfFintype (BitString (L_sk lam + 10))).bind fun m =>
            (pmfPi fun i : Fin (L_sk lam + 10) => encD sk (m i)).map
              fun cts => efiState m cts) := by
      refine pmf_bind_congr_support _ _ _ fun sk hsk_s => ?_
      have hsk : sk.length ≤ L_sk lam := hsk_bound lam sk hsk_s
      congr 1; funext m
      dsimp only [encD]
      rw [dite_eq_left hsk]
      congr 1
      refine congrArg pmfPi (funext fun i => ?_)
      rw [dite_eq_left hsk]
      rfl
    have hpmf1 :
        ((S.gen.eval (encUnary lam)).bind fun sk =>
          (PMF.uniformOfFintype (BitString (K lam))).bind fun m =>
            if hsk : sk.length ≤ L_sk lam then
              (pmfPi fun i : Fin (K lam) =>
                (S.enc.eval (encPair encBits encBits (sk, [if true then false else m i]))).map
                  fun ct => ct.embedPrefix (henc_out_le lam sk _ hsk)).map
                fun cts => efiState m cts
            else PMF.pure (QuantumState.zero (outW lam))) =
        ((S.gen.eval (encUnary lam)).bind fun sk =>
          (PMF.uniformOfFintype (BitString (L_sk lam + 10))).bind fun m =>
            (pmfPi fun _ : Fin (L_sk lam + 10) => encD sk false).map
              fun cts => efiState m cts) := by
      refine pmf_bind_congr_support _ _ _ fun sk hsk_s => ?_
      have hsk : sk.length ≤ L_sk lam := hsk_bound lam sk hsk_s
      congr 1; funext m
      dsimp only [encD]
      rw [dite_eq_left hsk]
      congr 1
      refine congrArg pmfPi (funext fun i => ?_)
      rw [dite_eq_left hsk]
      rfl
    rw [hpmf0, hpmf1]
    exact hdist
  exact ⟨{
    L_sk := L_sk
    polyTime_L_sk := hL_sk_pt
    mono_L_sk := hL_sk_mono
    sk_bound := hsk_bound
    Q_cap := Q_cap
    polyTime_Q_cap := hQ_cap_pt
    mono_Q_cap := hQ_cap_mono
    enc_out_le := henc_out_le
    g₀ := g false
    g₁ := g true
    outWidth_g₀ := fun _ => rfl
    outWidth_g₁ := fun _ => rfl
    eval_g₀ := fun lam => by simpa [K, outW] using heval_g false lam
    eval_g₁ := fun lam => by simpa [K, outW] using heval_g true lam
    statFar := hstatFar }⟩

/-- Helper proving `QSKEIndCpaAdversary.HasPolyResource false` for the `QSKEToEFI` hybrid
adversary. -/
theorem hasPolyResource_qskeEFIHybridAdv
    (L_sk : ℕ → ℕ) (hL_sk_pt : ComputableInPolyTime L_sk encUnary encUnary)
    (fin : QuantumInputQPT)
    (hquery_ppt : IsPPTOn (encPair encBits encUnary) encBits
      (fun p : List Bool × ℕ =>
        let K (lam : ℕ) : ℕ := L_sk lam + 10
        let encSt := encPair encUnary (encPair encUnary
          (encPair encUnary (encPair encUnary encBits)))
        let decSt := Decoder.unary.pair (Decoder.unary.pair
          (Decoder.unary.pair (Decoder.unary.pair Decoder.bits)))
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
          pure (encPair encBits encBits ([bit], encSt (lam, (idx + 1, (r, (q_ct, m))))))))
    (hchoose_ppt : IsPPTOn (encPair encBits encUnary) encBits
      (fun p : List Bool × ℕ =>
        let K (lam : ℕ) : ℕ := L_sk lam + 10
        let decSt := Decoder.unary.pair (Decoder.unary.pair
          (Decoder.unary.pair (Decoder.unary.pair Decoder.bits)))
        let st := decSt.decode p.1
        let lam := st.1
        let r := st.2.2.1
        let m := st.2.2.2.2
        let m0 := [if decide (r < K lam) then m.getD r false else false]
        pure (encPair encBits (encPair encBits encBits) (m0, ([false], p.1))))) :
    ({ q₁ := fun lam => L_sk lam + 9
       q₂ := fun _ => 0
       polyTime_q₁ := ComputableInPolyTime.unary_add' hL_sk_pt (.const 9)
       polyTime_q₂ := ComputableInPolyTime.const 0
       queryStep := QuantumChannelQPT.ofProbCompWithQ _ hquery_ppt
       chooseChallenge := QuantumChannelQPT.ofProbCompWithQ _ hchoose_ppt
       finish := fin } : QSKEIndCpaAdversary).HasPolyResource false := by
  let K (lam : ℕ) : ℕ := L_sk lam + 10
  let encSt := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encBits)))
  let decSt := Decoder.unary.pair (Decoder.unary.pair (Decoder.unary.pair
    (Decoder.unary.pair Decoder.bits)))
  obtain ⟨cL, dL, hL_pb⟩ := exists_poly_bound hL_sk_pt
  let pK : Polynomial ℕ := Polynomial.C cL * (Polynomial.X + Polynomial.C 1) ^ dL + Polynomial.C 10
  let pCls : Polynomial ℕ := Polynomial.C 12 * pK + Polynomial.C 4 * Polynomial.X + Polynomial.C 20
  let pQ : Polynomial ℕ := pK * Polynomial.X
  refine QSKEIndCpaAdversary.hasPolyResource_of_q₂_zero (fun _ => rfl)
    (Polynomial.C 1) pCls pQ ?_ ?_
  · intro lam Lc Wq t ht cls q hr
    have hK_le : K lam ≤ pK.eval (lam + Lc + Wq) := by
      have h1 := hL_pb lam
      simp only [encUnary_apply, List.length_replicate] at h1
      simp only [K, pK, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      have h2 := Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (show lam + 1 ≤
        lam + Lc + Wq + 1 by omega) dL)
      omega
    have hinv : ∀ k ≤ L_sk lam + 9, ∀ c q',
        IndCpaReachPre false (QuantumChannelQPT.ofProbCompWithQ _ hquery_ppt) lam Lc Wq k c q' →
          q' ≤ k * Wq ∧ (k = 0 ∧ c = encUnary lam ∨
            ∃ r q_ct m, c = encSt (lam, (k, (r, (q_ct, m)))) ∧
              r < dyadicSize (K lam) ∧ q_ct ≤ Wq ∧ m.length = K lam) := by
      intro k
      induction k with
      | zero =>
        intro _ c q' h0; cases h0; exact ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
      | succ k ih =>
        intro hk c q' hstep
        cases hstep with
        | @step _ cls0 q0 out0 ρ0 ρ0' hprev hmem ct wct hct =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hct ⊢
          obtain ⟨hq0, h0⟩ := ih (by omega) cls0 q0 hprev
          have hq' : (QuantumChannelQPT.ofProbCompWithQ _ hquery_ppt).outWidth cls0.length q0 =
              q0 :=
            QuantumChannelQPT.outWidth_ofProbCompWithQ _ _ _ _
          have hout := QuantumChannelQPT.mem_support_ofProbCompWithQ hmem
          rcases h0 with ⟨hk0, rfl⟩ | ⟨r, q_ct, m, rfl, hr_lt, hqct, hm⟩
          · subst hk0
            dsimp only at hout
            rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
              ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, PMF.mem_support_bind_iff] at hout
            obtain ⟨r0, hr0, hout⟩ := hout
            rw [PMF.mem_support_map_iff] at hr0
            obtain ⟨rFin, _, rfl⟩ := hr0
            rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
            obtain ⟨m0, hm0, hout⟩ := hout
            rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
            subst hout
            refine ⟨by rw [hq']; nlinarith, Or.inr ⟨rFin.val, 0, m0,
              by rw [dropFrame_encPair_encBits], rFin.isLt, Nat.zero_le _,
              BitString.length_of_mem_support_uniformList hm0⟩⟩
          · dsimp only at hout
            rw [all_id_encPair, ite_eq_right Bool.false_ne_true, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hout
            simp only [encSt, Decoder.decode_enc] at hout
            subst hout
            have hqct' : (if (k == 1) = true then q0 else q_ct) ≤ Wq := by
              by_cases hk1 : k = 1
              · subst hk1; simp only [beq_self_eq_true, ↓reduceIte]; nlinarith
              · simp only [beq_iff_eq, hk1, ↓reduceIte]; exact hqct
            refine ⟨by rw [hq']; nlinarith, Or.inr ⟨r, if (k == 1) = true then q0 else q_ct, m,
              by rw [dropFrame_encPair_encBits], hr_lt, hqct', hm⟩⟩
    change t ≤ L_sk lam + 9 at ht
    have htK : t ≤ K lam := by dsimp only [K]; omega
    obtain ⟨hq0, hshape⟩ := hinv t ht cls q hr
    refine ⟨?_, ?_, fun _ ρ out ρ' hmem => ?_⟩
    · rcases hshape with ⟨_, rfl⟩ | ⟨r, q_ct, m, rfl, hr_lt, hqct, hm⟩
      · simp only [encUnary_apply, List.length_replicate, pCls, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      · have hdyad : dyadicSize (K lam) ≤ 2 * (K lam + 1) := dyadicSize_le (K lam)
        have hst_len : (encSt (lam, (t, (r, (q_ct, m))))).length ≤
            2 * lam + 1 + (2 * t + 1 + (2 * r + 1 + (2 * q_ct + 1 + m.length))) := by
          simp only [encSt, length_encPair, encUnary_apply, encBits_apply, List.length_replicate]
          omega
        simp only [pCls, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        omega
    · simp only [pQ, Polynomial.eval_mul, Polynomial.eval_X]
      exact hq0.trans (Nat.mul_le_mul (by omega) (by omega))
    · have hout := QuantumChannelQPT.mem_support_ofProbCompWithQ hmem
      rcases hshape with ⟨_, rfl⟩ | ⟨r, q_ct, m, rfl, _, _, _⟩
      · dsimp only at hout
        rw [all_id_encUnary, ite_eq_left rfl, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
        obtain ⟨r0, _, hout⟩ := hout
        rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
        obtain ⟨m0, _, hout⟩ := hout
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
        subst hout
        rw [unframe_encPair_encBits]; simp
      · dsimp only at hout
        rw [all_id_encPair, ite_eq_right Bool.false_ne_true, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hout
        subst hout
        rw [unframe_encPair_encBits]; simp
  · intro lam Lc Wq cls q _ ρ chOut ρc hmem _
    have hout := QuantumChannelQPT.mem_support_ofProbCompWithQ hmem
    dsimp only at hout
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    rw [unframe_encPair_encBits]; simp

end Papers.arxiv_2506_19542
