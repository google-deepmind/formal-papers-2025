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


public import Papers.arxiv_2506_19542.DiOExtractor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind

/-!
# Single-Point Differing-Inputs Obfuscation from Quantum iO (`lem:diO`)

This module proves Lemma `lem:diO` (`def_obf.tex:92-94`) of Morimae, Shirakawa, and Yamakawa
(`arXiv:2506.19542`) and the unpadded hybrid-sized single-copy extraction lemmas
(`ClassicalEncObf.lem_diO_of_hybrids`, `QuantumEncObf.lem_diO_of_hybrids`).

## Main results

* `ClassicalEncObf.lem_diO_of_hybrids`, `QuantumEncObf.lem_diO_of_hybrids`: single-point diO
  extraction on unpadded `(X, Y, Z)`-iO for hybrid-sized circuits `C_b ≡ B_b`.
* `lem_diO`: every `(X, Y, Z)`-iO (with Boyle–Chung–Pass `2|C| + 4n + 8` padding `O.pad`) is a
  `(X, Y, Z)`-single-point diO.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Quantum Cslib.Probability Cslib.Crypto
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Hybrid-Sized Single-Point diO Extraction and Lemma `lem:diO` -/

/-- Helper: embedding a `q`-qubit state into `M` qubits matches `productDevice` at offset `0`
of its `w`-qubit embedding alongside `M - w` zero ancillas (`q ≤ w ≤ M`). -/
private theorem toDevice_eq_productDevice_zero {q w M : ℕ} (hqw : q ≤ w) (hwM : w ≤ M)
    (ρ : QuantumState q) :
    ρ.toDevice (le_trans hqw hwM) =
      productDevice (off :=
        0) (by simpa using hwM) (ρ.toDevice hqw) (QuantumState.zero (M - w)) := by
  have h0wM : 0 + w ≤ M := by simpa using hwM
  apply DeviceState.ext
  · ext p r
    simp only [QuantumState.toDevice_density, productDevice_density,
      QuantumState.embedPrefix_density,
      Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      QuantumState.zero_density, pureState_apply, ket_apply]
    have hp1 : (QuantumState.splitPrefix hqw (splitBlock (off := 0) h0wM p.1).1).1 =
        (QuantumState.splitPrefix (le_trans hqw hwM) p.1).1 := by
      funext i; simp only [QuantumState.splitPrefix_apply,
        splitBlock_apply]
      exact congrArg p.1 (Fin.ext (by simp))
    have hr1 : (QuantumState.splitPrefix hqw (splitBlock (off := 0) h0wM r.1).1).1 =
        (QuantumState.splitPrefix (le_trans hqw hwM) r.1).1 := by
      funext i; simp only [QuantumState.splitPrefix_apply, splitBlock_apply]
      exact congrArg r.1 (Fin.ext (by simp))
    have hiff (y : Fin M → Bool) :
        (QuantumState.splitPrefix (le_trans hqw hwM) y).2 = (fun _ => false) ↔
        (QuantumState.splitPrefix hqw (splitBlock (off := 0) h0wM y).1).2 = (fun _ => false) ∧
          (splitBlock (off := 0) h0wM y).2 = (fun _ => false) := by
      constructor
      · intro hy
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using congrFun hy ⟨i.val,
          by omega⟩
        · have hiLt := i.isLt
          have := congrFun hy ⟨w - q + i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
            show q + (w - q + i.val) = i.val + w by omega] using this
      · rintro ⟨h1, h2⟩
        funext i
        by_cases hi : q + i.val < w
        · simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using congrFun h1 ⟨i.val,
          by omega⟩
        · have hiLt := i.isLt
          have := congrFun h2 ⟨q + i.val - w, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
            show q + i.val - w + w = q + i.val by omega] using this
    rw [hp1, hr1]
    by_cases hp : (QuantumState.splitPrefix (le_trans hqw hwM) p.1).2 = fun _ => false <;>
      by_cases hr : (QuantumState.splitPrefix (le_trans hqw hwM) r.1).2 = fun _ => false
    · have hp' := (hiff p.1).mp hp; have hr' := (hiff r.1).mp hr
      simp [hp, hr, hp'.1, hp'.2, hr'.1, hr'.2]
    · have hr' := mt (hiff r.1).mpr hr
      by_cases h1 : (QuantumState.splitPrefix hqw (splitBlock (off := 0) h0wM r.1).1).2 =
          fun _ => false
      · have h2 : (splitBlock (off := 0) h0wM r.1).2 ≠ fun _ => false := fun h2 => hr' ⟨h1, h2⟩
        simp [hp, hr, h2]
      · simp [hp, hr, h1]
    · have hp' := mt (hiff p.1).mpr hp
      by_cases h1 : (QuantumState.splitPrefix hqw (splitBlock (off := 0) h0wM p.1).1).2 =
          fun _ => false
      · have h2 : (splitBlock (off := 0) h0wM p.1).2 ≠ fun _ => false := fun h2 => hp' ⟨h1, h2⟩
        simp [hp, hr, h2]
      · simp [hp, hr, h1]
    · have hp' := mt (hiff p.1).mpr hp
      by_cases h1 : (QuantumState.splitPrefix hqw (splitBlock (off := 0) h0wM p.1).1).2 =
          fun _ => false
      · have h2 : (splitBlock (off := 0) h0wM p.1).2 ≠ fun _ => false := fun h2 => hp' ⟨h1, h2⟩
        simp [hp, hr, h2]
      · simp [hp, hr, h1]
  · exact Subsingleton.elim _ _

/-- Helper: given any `O : ClassicalEncObf X Y` with `O.IsIOSecure` and any `A : ClassicalQPT`,
same-size functionally equivalent families `(D₀, D₁)` have negligible distinguishing gap under
`A(O.obf(D_b), cls(λ))`. -/
private theorem classical_io_gap_negligible {X Y : Mode} {O : ClassicalEncObf X Y}
    (hsec : O.IsIOSecure) (A : ClassicalQPT)
    {n : ℕ → ℕ} (D₀ D₁ : ∀ lam, Circuit Boolean.signature (n lam) 1)
    (hn : PolynomiallyBounded n)
    (hs : PolynomiallyBounded (fun lam => (D₀ lam).size))
    (hsize : ∀ lam, (D₀ lam).size = (D₁ lam).size)
    (hequiv : ∀ lam x, (D₀ lam).eval Boolean.interpretation x 0 =
      (D₁ lam).eval Boolean.interpretation x 0)
    (cls : ℕ → List Bool) (hcls : PolynomiallyBounded (fun lam => (cls lam).length)) :
    Negligible fun lam =>
      Real.toNNReal
        |(((O.obfEval lam ⟨n lam, D₀ lam⟩).bind fun obfC =>
            A.evalBit (encPair encBits encBits (obfC, cls lam))) true).toReal -
         (((O.obfEval lam ⟨n lam, D₁ lam⟩).bind fun obfC =>
            A.evalBit (encPair encBits encBits (obfC, cls lam))) true).toReal| := by
  -- Wrap `A` to ignore the leading unary `lam` expected by
  -- `exists_nonUniformQPT_classical_of_classicalAdvice`.
  let EIn := encPair encUnary (encPair encBits encBits)
  have hdrop : ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool) => encPair encBits encBits p.2) EIn encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.snd encUnary (encPair encBits encBits))
  obtain ⟨cA, dA, hpbA⟩ := exists_poly_bound A.polyTime_width
  let W (L : ℕ) : ℕ := cA * (L + 1) ^ dA
  have hW : ComputableInPolyTime W encUnary encUnary :=
    (ComputableInPolyTime.const cA).unary_mul'
      ((ComputableInPolyTime.unary_pow dA).comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))
  obtain ⟨Alam, hAlam⟩ := exists_classicalQPT_ofOraclePPTOn W hW
    (fun p : ℕ × (List Bool × List Bool) =>
      let inp := encPair encBits encBits p.2
      shiftProgram 0 (A.width inp.length) (A.program inp))
    (isOraclePPTOn_shiftProgram A.oraclePPT hdrop (.const 0)
      (A.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hdrop)))
  obtain ⟨B, hB⟩ := exists_nonUniformQPT_classical_of_classicalAdvice Alam cls hcls
  have h := hsec n D₀ D₁ hn hs hsize hequiv B
  have heq : ∀ lam (C : Circuit Boolean.signature (n lam) 1),
      ((O.obfEval lam ⟨n lam, C⟩).bind fun obfC =>
        A.evalBit (encPair encBits encBits (obfC, cls lam))) =
      ((O.obfEval lam ⟨n lam, C⟩).bind fun obfC =>
        B.evalBit lam obfC (QuantumState.zero 0)) := fun lam C => by
    congr 1; funext obfC
    rw [ClassicalQPT.evalBit_eq, NonUniformQPT.evalBit_eq, hB lam obfC, hAlam (lam, (obfC,
      cls lam))]
    have hw := hpbA (encPair encBits encBits (obfC, cls lam)).length
    simp only [encUnary_apply, List.length_replicate] at hw
    have hlen : (encPair encBits encBits (obfC, cls lam)).length ≤
        (EIn (lam, (obfC, cls lam))).length := by
      simp only [EIn, length_encPair]; omega
    have hw_le : A.width (encPair encBits encBits (obfC, cls lam)).length ≤
        W (EIn (lam, (obfC, cls lam))).length :=
      le_trans hw (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) dA))
    rw [runWith_shiftProgram_zero_classical A _ hw_le]
  simpa only [heq] using h

/-- Helper: given any `O : QuantumEncObf` with `O.IsIOSecure` and any `A : QuantumInputQPT`,
same-size functionally equivalent families `(D₀, D₁)` have negligible distinguishing gap under
`A(cls(λ), O.obf(D_b))`. -/
private theorem quantum_io_gap_negligible {O : QuantumEncObf}
    (hsec : O.IsIOSecure) (A : QuantumInputQPT)
    {n : ℕ → ℕ} (D₀ D₁ : ∀ lam, Circuit Boolean.signature (n lam) 1)
    (hn : PolynomiallyBounded n)
    (hs : PolynomiallyBounded (fun lam => (D₀ lam).size))
    (hsize : ∀ lam, (D₀ lam).size = (D₁ lam).size)
    (hequiv : ∀ lam x, (D₀ lam).eval Boolean.interpretation x 0 =
      (D₁ lam).eval Boolean.interpretation x 0)
    (cls : ℕ → List Bool) (hcls : PolynomiallyBounded (fun lam => (cls lam).length)) :
    Negligible fun lam =>
      Real.toNNReal
        |(((O.obfEval lam ⟨n lam, D₀ lam⟩).bind fun ρ => A.evalBit (cls lam) ρ) true).toReal -
         (((O.obfEval lam ⟨n lam, D₁ lam⟩).bind fun ρ => A.evalBit (cls lam) ρ) true).toReal| := by
  let EIn := encPair encUnary encBits
  obtain ⟨cA, dA, hpbA⟩ := exists_poly_bound A.polyTime_width
  let W (L q : ℕ) : ℕ := max q (cA * (2 * L + 1 + q + 1) ^ dA)
  have hW : ComputableInPolyTime (fun p : ℕ × ℕ => W p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hL := ComputableInPolyTime.fst encUnary encUnary
    have hq := ComputableInPolyTime.snd encUnary encUnary
    have harg := ((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
      hq).unary_add' (.const 1)
    exact ComputableInPolyTime.unary_max.comp
      (hq.prod ((ComputableInPolyTime.const cA).unary_mul'
        ((ComputableInPolyTime.unary_pow dA).comp harg)))
  have hdrop : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => (p.1.2, p.2))
      (encPair EIn encUnary) (encPair encBits encUnary) :=
    ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst EIn encUnary)).prod
      (ComputableInPolyTime.snd EIn encUnary)
  have hlen_w : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.2.length)
      (encPair EIn encUnary) encUnary :=
    ComputableInPolyTime.length_bits.comp
      ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst EIn encUnary))
  obtain ⟨Alam, hAlam⟩ := exists_quantumInputQPT_ofOraclePPTOn W hW (fun _ _ => le_max_left _ _)
    (fun p : (ℕ × List Bool) × ℕ =>
      shiftProgram 0 (A.width p.1.2.length p.2) (A.program (p.1.2, p.2)))
    (isOraclePPTOn_shiftProgram A.oraclePPT hdrop (.const 0)
      (A.polyTime_width.comp (hlen_w.prod (ComputableInPolyTime.snd EIn encUnary))))
  obtain ⟨B, hB⟩ := exists_nonUniformQPT_of_classicalAdvice Alam cls hcls
  have h := hsec n D₀ D₁ hn hs hsize hequiv B
  have heq : ∀ lam (C : Circuit Boolean.signature (n lam) 1),
      ((O.obfEval lam ⟨n lam, C⟩).bind fun ρ => A.evalBit (cls lam) ρ) =
      ((O.obfEval lam ⟨n lam, C⟩).bind fun ρ => B.evalBit lam [] ρ) := fun lam C => by
    congr 1; funext ρ
    rw [QuantumInputQPT.evalBit_eq, NonUniformQPT.evalBit_eq, hB lam ρ, hAlam (lam, cls lam) ρ]
    have hw := hpbA ((cls lam).length, O.outWidth lam (n lam) (C.size))
    simp only [length_encPair, encUnary_apply, List.length_replicate] at hw
    have hlen : (cls lam).length ≤ (EIn (lam, cls lam)).length := by
      simp only [EIn, length_encPair, encBits, Function.Embedding.coe_refl, id_eq]; omega
    have hw_le : A.width (cls lam).length (O.outWidth lam (n lam) C.size) ≤
        W (EIn (lam, cls lam)).length (O.outWidth lam (n lam) C.size) :=
      le_trans hw (le_trans (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) dA))
        (le_max_right _ _))
    have h0wM : 0 + A.width (cls lam).length (O.outWidth lam (n lam) C.size) ≤
        W (EIn (lam, cls lam)).length (O.outWidth lam (n lam) C.size) := by simpa using hw_le
    rw [toDevice_eq_productDevice_zero (A.inWidth_le _ _) hw_le ρ,
      runWith_shiftProgram_product (off := 0) h0wM, PMF.map_comp, PMF.map_comp,
      QuantumInputQPT.eval_eq, PMF.map_comp]
    rfl
  simpa only [heq] using h

/-- Shared extraction core for any single-copy feeder `F` whose obfuscator satisfies iO
indistinguishability on same-size equivalent families. -/
private theorem extract_of_feed_io
    (F : ClassicalQPT) (p : Polynomial ℕ)
    (hio : ∀ (n : ℕ → ℕ) (D₀ D₁ : ∀ lam, Circuit Boolean.signature (n lam) 1),
      PolynomiallyBounded n →
      PolynomiallyBounded (fun lam => (D₀ lam).size) →
      (∀ lam, (D₀ lam).size = (D₁ lam).size) →
      (∀ lam x, (D₀ lam).eval Boolean.interpretation x 0 =
        (D₁ lam).eval Boolean.interpretation x 0) →
      ∀ (cls : ℕ → List Bool), PolynomiallyBounded (fun lam => (cls lam).length) →
      Negligible fun lam =>
        Real.toNNReal
          |F.acceptProb (encPair encUnary (encPair (Boolean.encCircuit 1) encBits)
              (lam, (⟨n lam, D₀ lam⟩, cls lam))) -
           F.acceptProb (encPair encUnary (encPair (Boolean.encCircuit 1) encBits)
              (lam, (⟨n lam, D₁ lam⟩, cls lam)))|) :
    ∃ Ext : ClassicalQPT,
      ∀ (n : ℕ → ℕ) (B₀ B₁ C₀ C₁ : ∀ lam, Circuit Boolean.signature (n lam) 1),
        PolynomiallyBounded n →
        PolynomiallyBounded (fun lam => (B₀ lam).size) →
        PolynomiallyBounded (fun lam => (B₁ lam).size) →
        (∀ lam, (C₀ lam).size = (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8) →
        (∀ lam, (C₁ lam).size = (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8) →
        (∀ lam x, (C₀ lam).eval Boolean.interpretation x 0 =
          (B₀ lam).eval Boolean.interpretation x 0) →
        (∀ lam x, (C₁ lam).eval Boolean.interpretation x 0 =
          (B₁ lam).eval Boolean.interpretation x 0) →
        (∀ lam (x y : BitString (n lam)),
          (B₀ lam).eval Boolean.interpretation x 0 ≠ (B₁ lam).eval Boolean.interpretation x 0 →
          (B₀ lam).eval Boolean.interpretation y 0 ≠ (B₁ lam).eval Boolean.interpretation y 0 →
          x = y) →
        ∀ (cls : ℕ → List Bool), PolynomiallyBounded (fun lam => (cls lam).length) →
        ∃ N : ℕ, ∀ lam ≥ N,
          2 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
            F.acceptProb (encPair encUnary (encPair (Boolean.encCircuit 1) encBits)
              (lam, (⟨n lam, C₁ lam⟩, cls lam))) -
            F.acceptProb (encPair encUnary (encPair (Boolean.encCircuit 1) encBits)
              (lam, (⟨n lam, C₀ lam⟩, cls lam))) →
          (1 / 2 : ℝ) ≤
            ((Ext.eval (encPair encUnary
                (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
                (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, cls lam))))).toOuterMeasure
              { w | ∃ x : BitString (n lam), w = List.ofFn x ∧
                (B₀ lam).eval Boolean.interpretation x 0 ≠
                  (B₁ lam).eval Boolean.interpretation x 0 }).toReal := by
  classical
  obtain ⟨Ext, hExt⟩ := exists_prefixExtractor_of_feed F p
  refine ⟨Ext, fun n B₀ B₁ C₀ C₁ hn hB0 hB1 hsz0 hsz1 hev0 hev1 huniq cls hcls => ?_⟩
  have hhyb_sz_pb : PolynomiallyBounded
      (fun lam => (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8) := by
    obtain ⟨c0, d0, h0⟩ := polynomiallyBounded_iff_le.mp hB0
    obtain ⟨c1, d1, h1⟩ := polynomiallyBounded_iff_le.mp hB1
    obtain ⟨cn, dn, hnb⟩ := polynomiallyBounded_iff_le.mp hn
    rw [polynomiallyBounded_iff_le]
    let D := max (max d0 d1) dn
    refine ⟨c0 + c1 + 4 * cn + 8, D, fun lam => ?_⟩
    have h0' := (h0 lam).trans (Nat.mul_le_mul_left c0
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left d0 d1) (le_max_left _ dn))))
    have h1' := (h1 lam).trans (Nat.mul_le_mul_left c1
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right d0 d1) (le_max_left _ dn))))
    have hn' := (hnb lam).trans (Nat.mul_le_mul_left cn
      (Nat.pow_le_pow_right (by omega) (le_max_right (max d0 d1) dn)))
    have h1D : 1 ≤ (lam + 1) ^ D := one_le_pow₀ (by omega)
    nlinarith
  let H0 (lam : ℕ) : Circuit Boolean.signature (n lam) 1 :=
    hybridCircuit (B₀ lam) (B₁ lam) true (List.replicate (n lam) false)
  let H1 (lam : ℕ) : Circuit Boolean.signature (n lam) 1 :=
    hybridCircuit (B₀ lam) (B₁ lam) false (List.replicate (n lam) false)
  have hH0_eq (lam : ℕ) :
      mkHybridBoolCircuit ⟨n lam, B₀ lam⟩ ⟨n lam, B₁ lam⟩ true (List.replicate (n lam) false) =
        ⟨n lam, H0 lam⟩ :=
    mkHybridBoolCircuit_eq (B₀ lam) (B₁ lam) true (List.replicate (n lam) false)
  have hH1_eq (lam : ℕ) :
      mkHybridBoolCircuit ⟨n lam, B₀ lam⟩ ⟨n lam, B₁ lam⟩ false (List.replicate (n lam) false) =
        ⟨n lam, H1 lam⟩ :=
    mkHybridBoolCircuit_eq (B₀ lam) (B₁ lam) false (List.replicate (n lam) false)
  have hH0_sz (lam : ℕ) : (H0 lam).size = (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8 := by
    simp only [H0, size_hybridCircuit]; omega
  have hH1_sz (lam : ℕ) : (H1 lam).size = (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8 := by
    simp only [H1, size_hybridCircuit]; omega
  have hH0_ev (lam : ℕ) (x : BitString (n lam)) :
      (H0 lam).eval Boolean.interpretation x 0 = (B₀ lam).eval Boolean.interpretation x 0 := by
    simp [H0, eval_hybridCircuit _ _ _ (List.length_replicate)]
  have hH1_ev (lam : ℕ) (x : BitString (n lam)) :
      (H1 lam).eval Boolean.interpretation x 0 = (B₁ lam).eval Boolean.interpretation x 0 := by
    rw [show H1 lam = hybridCircuit (B₀ lam) (B₁ lam) false (List.replicate (n lam) false) from rfl,
      eval_hybridCircuit _ _ _ (List.length_replicate), toNatBE_replicate_false]
    simp
  have hneg0 := hio n C₀ H0 hn (by simpa only [hsz0] using hhyb_sz_pb)
    (fun lam => by rw [hsz0, hH0_sz]) (fun lam x => by rw [hev0, hH0_ev]) cls hcls
  have hneg1 := hio n C₁ H1 hn (by simpa only [hsz1] using hhyb_sz_pb)
    (fun lam => by rw [hsz1, hH1_sz]) (fun lam x => by rw [hev1, hH1_ev]) cls hcls
  -- Family testing whether `B₀ lam ≡ B₁ lam` (used to guarantee `∃ xStar` for large `lam`):
  let Eq1 (lam : ℕ) : Circuit Boolean.signature (n lam) 1 :=
    if ∀ x, (B₀ lam).eval Boolean.interpretation x 0 = (B₁ lam).eval Boolean.interpretation x 0
    then C₁ lam else C₀ lam
  have hnegEq := hio n C₀ Eq1 hn (by simpa only [hsz0] using hhyb_sz_pb)
    (fun lam => by
      have hs0 := hsz0 lam; have hs1 := hsz1 lam
      dsimp only [Eq1]; split_ifs <;> omega)
    (fun lam x => by
      dsimp only [Eq1]
      split_ifs with hall
      · rw [hev0, hev1, hall x]
      · rfl) cls hcls
  -- Worst-case midpoint circuit family along the unique differing point `xStar lam`:
  let acc (lam : ℕ) (C : Circuit Boolean.signature (n lam) 1) : ℝ :=
    F.acceptProb (encPair encUnary (encPair (Boolean.encCircuit 1) encBits)
      (lam, (⟨n lam, C⟩, cls lam)))
  let midC (lam : ℕ) (xStar : BitString (n lam)) (i : Fin (n lam)) :
      Circuit Boolean.signature (n lam) 1 :=
    hybridCircuit (B₀ lam) (B₁ lam) false
      ((List.ofFn xStar).take i.val ++ true :: List.replicate (n lam - 1 - i.val) false)
  let pickMid (lam : ℕ) :
      Circuit Boolean.signature (n lam) 1 × Circuit Boolean.signature (n lam) 1 :=
    if h : ∃ xStar : BitString (n lam),
        (B₀ lam).eval Boolean.interpretation xStar 0 ≠
          (B₁ lam).eval Boolean.interpretation xStar 0 then
      if hn0 : 0 < n lam then
        let xStar := Classical.choose h
        let score (i : Fin (n lam)) : ℝ :=
          |acc lam (midC lam xStar i) - if xStar i then acc lam (H1 lam) else acc lam (H0 lam)|
        let iStar := Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin (n lam)))
          score ⟨⟨0, hn0⟩, Finset.mem_univ _⟩)
        (midC lam xStar iStar, if xStar iStar then H1 lam else H0 lam)
      else (H0 lam, H0 lam)
    else (H0 lam, H0 lam)
  have hnegMid := hio n (fun lam => (pickMid lam).1) (fun lam => (pickMid lam).2) hn
    (by
      have hsz : ∀ lam, (pickMid lam).1.size = (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8 := by
        intro lam; dsimp only [pickMid]
        by_cases hex : ∃ xStar : BitString (n lam),
            (B₀ lam).eval Boolean.interpretation xStar 0 ≠
              (B₁ lam).eval Boolean.interpretation xStar 0
        · simp only [hex, ↓reduceDIte]
          by_cases hn0 : 0 < n lam
          · simp only [hn0, ↓reduceDIte, midC, size_hybridCircuit]; omega
          · simp only [hn0, ↓reduceDIte]; exact hH0_sz lam
        · simp only [hex, ↓reduceDIte]; exact hH0_sz lam
      simpa only [hsz] using hhyb_sz_pb)
    (fun lam => by
      dsimp only [pickMid]
      by_cases hex : ∃ xStar : BitString (n lam),
          (B₀ lam).eval Boolean.interpretation xStar 0 ≠
            (B₁ lam).eval Boolean.interpretation xStar 0
      · simp only [hex, ↓reduceDIte]
        by_cases hn0 : 0 < n lam
        · simp only [hn0, ↓reduceDIte]
          split_ifs <;> simp only [midC, H0, H1, size_hybridCircuit]
        · simp only [hn0, ↓reduceDIte]
      · simp only [hex, ↓reduceDIte])
    (fun lam x => by
      dsimp only [pickMid]
      by_cases hex : ∃ xStar : BitString (n lam),
          (B₀ lam).eval Boolean.interpretation xStar 0 ≠
            (B₁ lam).eval Boolean.interpretation xStar 0
      · simp only [hex, ↓reduceDIte]
        by_cases hn0 : 0 < n lam
        · simp only [hn0, ↓reduceDIte]
          let xStar := Classical.choose hex
          have hxStar : (B₀ lam).eval Boolean.interpretation xStar 0 ≠
              (B₁ lam).eval Boolean.interpretation xStar 0 := Classical.choose_spec hex
          let iStar := Classical.choose (Finset.exists_max_image
            (Finset.univ : Finset (Fin (n lam)))
            (fun i : Fin (n lam) => |acc lam (midC lam xStar i) -
              if xStar i then acc lam (H1 lam) else acc lam (H0 lam)|)
            ⟨⟨0, hn0⟩, Finset.mem_univ _⟩)
          have hlen_m : ((List.ofFn xStar).take iStar.val ++
              true :: List.replicate (n lam - 1 - iStar.val) false).length = n lam := by
            simp only [List.length_append, List.length_take, List.length_ofFn, List.length_cons,
              List.length_replicate]
            have := iStar.isLt; omega
          change (midC lam xStar iStar).eval Boolean.interpretation x 0 =
            (if xStar iStar then H1 lam else H0 lam).eval Boolean.interpretation x 0
          rw [show midC lam xStar iStar = hybridCircuit (B₀ lam) (B₁ lam) false _ from rfl,
            eval_hybridCircuit _ _ _ hlen_m]
          by_cases hxx : x = xStar
          · subst hxx
            have hlt := toNatBE_lt_midBits_iff (List.ofFn xStar) (by
              rw [List.length_ofFn]; exact iStar.isLt)
            simp only [List.length_ofFn, List.getElem_ofFn] at hlt
            cases hxi : xStar iStar
            · have hlt_t : toNatBE (List.ofFn xStar) < toNatBE ((List.ofFn xStar).take iStar.val ++
                  true :: List.replicate (n lam - 1 - iStar.val) false) := hlt.mpr hxi
              simp [hlt_t, hH0_ev]
            · have hlt_f : ¬ (toNatBE (List.ofFn xStar) <
                  toNatBE ((List.ofFn xStar).take iStar.val ++
                    true :: List.replicate (n lam - 1 - iStar.val) false)) := by
                rw [hlt]; simp [hxi]
              simp [hlt_f, hH1_ev]
          · have heq_x : (B₀ lam).eval Boolean.interpretation x 0 =
                (B₁ lam).eval Boolean.interpretation x 0 := by
              by_contra hne
              exact hxx (huniq lam x xStar hne hxStar)
            split_ifs
            · simp [hH1_ev, heq_x]
            · simp [hH0_ev]
            · simp [hH1_ev]
            · simp [hH0_ev, heq_x]
        · simp only [hn0, ↓reduceDIte]
      · simp only [hex, ↓reduceDIte]) cls hcls
  -- Combine all four negligible bounds below `1 / (16 * (p.eval lam + 1))`.
  have hpoly16 : PolynomiallyBounded (fun lam => 16 * (p.eval lam + 1)) := by
    have hp_pb := (computableInPolyTime_poly_eval p).polyBounded
    obtain ⟨g, hg, hle⟩ := hp_pb
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hg
    rw [polynomiallyBounded_iff_le]
    refine ⟨16 * c + 16, d, fun lam => ?_⟩
    have h1 := hle lam
    simp only [encUnary_apply, List.length_replicate] at h1
    have h2 := hcd lam
    have hpow : 1 ≤ (lam + 1) ^ d := one_le_pow₀ (by omega)
    nlinarith
  have hpos16 : ∀ lam, 0 < 16 * (p.eval lam + 1) := fun lam => by omega
  have hev0' := Filter.eventually_atTop.mp (hneg0.eventually_le_inv_polynomial hpoly16 hpos16)
  have hev1' := Filter.eventually_atTop.mp (hneg1.eventually_le_inv_polynomial hpoly16 hpos16)
  have hevEq' := Filter.eventually_atTop.mp (hnegEq.eventually_le_inv_polynomial hpoly16 hpos16)
  have hevMid' := Filter.eventually_atTop.mp (hnegMid.eventually_le_inv_polynomial hpoly16 hpos16)
  obtain ⟨N0, hN0⟩ := hev0'
  obtain ⟨N1, hN1⟩ := hev1'
  obtain ⟨NEq, hNEq⟩ := hevEq'
  obtain ⟨NMid, hNMid⟩ := hevMid'
  refine ⟨max (max N0 N1) (max NEq NMid), fun lam hlam hdist => ?_⟩
  have h0_le : |acc lam (C₀ lam) - acc lam (H0 lam)| ≤ 1 / (16 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
    have h := hN0 lam (le_trans (le_trans (le_max_left N0 N1) (le_max_left _ _)) hlam)
    rw [Real.coe_toNNReal _ (abs_nonneg _)] at h
    simpa only [acc, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h
  have h1_le : |acc lam (C₁ lam) - acc lam (H1 lam)| ≤ 1 / (16 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
    have h := hN1 lam (le_trans (le_trans (le_max_right N0 N1) (le_max_left _ _)) hlam)
    rw [Real.coe_toNNReal _ (abs_nonneg _)] at h
    simpa only [acc, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h
  have hEq_le : |acc lam (C₀ lam) - acc lam (Eq1 lam)| ≤
      1 / (16 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
    have h := hNEq lam (le_trans (le_trans (le_max_left NEq NMid) (le_max_right _ _)) hlam)
    rw [Real.coe_toNNReal _ (abs_nonneg _)] at h
    simpa only [acc, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h
  have hMid_le : |acc lam (pickMid lam).1 - acc lam (pickMid lam).2| ≤
      1 / (16 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
    have h := hNMid lam (le_trans (le_trans (le_max_right NEq NMid) (le_max_right _ _)) hlam)
    rw [Real.coe_toNNReal _ (abs_nonneg _)] at h
    simpa only [acc, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h
  have hdist' : 2 / (((p.eval lam : ℕ) : ℝ) + 1) ≤ acc lam (C₁ lam) - acc lam (C₀ lam) := hdist
  have hex : ∃ xStar : BitString (n lam),
      (B₀ lam).eval Boolean.interpretation xStar 0 ≠
        (B₁ lam).eval Boolean.interpretation xStar 0 := by
    by_contra hno
    push Not at hno
    have hEq1 : Eq1 lam = C₁ lam := ite_eq_left hno
    rw [hEq1] at hEq_le
    have hpos_p : (0 : ℝ) < ((p.eval lam : ℕ) : ℝ) + 1 := by positivity
    have hlt : 1 / (16 * (((p.eval lam : ℕ) : ℝ) + 1)) < 2 / (((p.eval lam : ℕ) : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by positivity) hpos_p]; linarith
    have hab := (abs_le.mp hEq_le).1
    linarith
  set xStar := Classical.choose hex
  have hxStar : (B₀ lam).eval Boolean.interpretation xStar 0 ≠
      (B₁ lam).eval Boolean.interpretation xStar 0 := Classical.choose_spec hex
  have hgapH : 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤ acc lam (H1 lam) - acc lam (H0 lam) := by
    have ha0 := abs_le.mp h0_le
    have ha1 := abs_le.mp h1_le
    have hpos_p : (0 : ℝ) < ((p.eval lam : ℕ) : ℝ) + 1 := by positivity
    have h2 : (2 : ℝ) / (((p.eval lam : ℕ) : ℝ) + 1) =
        2 * (1 / (((p.eval lam : ℕ) : ℝ) + 1)) := by ring
    have h16 : 2 * (1 / (16 * (((p.eval lam : ℕ) : ℝ) + 1))) ≤
        1 / (((p.eval lam : ℕ) : ℝ) + 1) := by
      have heq : 2 * (1 / (16 * (((p.eval lam : ℕ) : ℝ) + 1))) =
          2 / (16 * (((p.eval lam : ℕ) : ℝ) + 1)) := by ring
      rw [heq, div_le_div_iff₀ (by positivity) hpos_p]; linarith
    linarith
  have hmid_all : ∀ i : Fin (n lam),
      let mid := (List.ofFn xStar).take i.val ++ true :: List.replicate (n lam - 1 - i.val) false
      |F.acceptProb (encPair encUnary (encPair (Boolean.encCircuit 1) encBits)
        (lam, (mkHybridBoolCircuit ⟨n lam, B₀ lam⟩ ⟨n lam, B₁ lam⟩ false mid, cls lam))) -
        if xStar i then acc lam (H1 lam) else acc lam (H0 lam)| ≤
        1 / (16 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
    intro i
    dsimp only
    have hn0 : 0 < n lam := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hpm : pickMid lam =
        (midC lam xStar (Classical.choose (Finset.exists_max_image
            (Finset.univ : Finset (Fin (n lam)))
            (fun j : Fin (n lam) => |acc lam (midC lam xStar j) -
              if xStar j then acc lam (H1 lam) else acc lam (H0 lam)|)
            ⟨⟨0, hn0⟩, Finset.mem_univ _⟩)),
         if xStar (Classical.choose (Finset.exists_max_image
            (Finset.univ : Finset (Fin (n lam)))
            (fun j : Fin (n lam) => |acc lam (midC lam xStar j) -
              if xStar j then acc lam (H1 lam) else acc lam (H0 lam)|)
            ⟨⟨0, hn0⟩, Finset.mem_univ _⟩))
         then H1 lam else H0 lam) := by
      dsimp only [pickMid]
      rw [dite_eq_left hex, dite_eq_left hn0]
    have hmax := (Classical.choose_spec (Finset.exists_max_image
      (Finset.univ : Finset (Fin (n lam)))
      (fun j : Fin (n lam) => |acc lam (midC lam xStar j) -
        if xStar j then acc lam (H1 lam) else acc lam (H0 lam)|)
      ⟨⟨0, hn0⟩, Finset.mem_univ _⟩)).2 i (Finset.mem_univ i)
    have hmid_eq : mkHybridBoolCircuit ⟨n lam, B₀ lam⟩ ⟨n lam, B₁ lam⟩ false
        ((List.ofFn xStar).take i.val ++ true :: List.replicate (n lam - 1 - i.val) false) =
        ⟨n lam, midC lam xStar i⟩ :=
      mkHybridBoolCircuit_eq (B₀ lam) (B₁ lam) false _
    rw [hmid_eq]
    have hpick_val : |acc lam (pickMid lam).1 - acc lam (pickMid lam).2| =
        |acc lam (midC lam xStar (Classical.choose (Finset.exists_max_image
            (Finset.univ : Finset (Fin (n lam)))
            (fun j : Fin (n lam) => |acc lam (midC lam xStar j) -
              if xStar j then acc lam (H1 lam) else acc lam (H0 lam)|)
            ⟨⟨0, hn0⟩, Finset.mem_univ _⟩))) -
          if xStar (Classical.choose (Finset.exists_max_image
            (Finset.univ : Finset (Fin (n lam)))
            (fun j : Fin (n lam) => |acc lam (midC lam xStar j) -
              if xStar j then acc lam (H1 lam) else acc lam (H0 lam)|)
            ⟨⟨0, hn0⟩, Finset.mem_univ _⟩))
          then acc lam (H1 lam) else acc lam (H0 lam)| := by
      rw [hpm]; split_ifs <;> rfl
    rw [hpick_val] at hMid_le
    exact le_trans hmax hMid_le
  have hextr := hExt lam (n lam) (B₀ lam) (B₁ lam) (cls lam) xStar
    (by simpa only [hH0_eq, hH1_eq] using hgapH)
    (fun i => by simpa only [hH0_eq, hH1_eq] using hmid_all i)
  let S : Set (List Bool) := { w | ∃ x : BitString (n lam), w = List.ofFn x ∧
      (B₀ lam).eval Boolean.interpretation x 0 ≠ (B₁ lam).eval Boolean.interpretation x 0 }
  have hmem : List.ofFn xStar ∈ S := ⟨xStar, rfl, hxStar⟩
  set μE := Ext.eval (encPair encUnary
    (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
    (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, cls lam))))
  have hle_out : μE (List.ofFn xStar) ≤ μE.toOuterMeasure S := by
    rw [PMF.toOuterMeasure_apply]
    have := Summable.le_tsum CompleteLattice.summable
      (f := Set.indicator S μE) (List.ofFn xStar) (fun _ _ => bot_le)
    rwa [Set.indicator_of_mem hmem] at this
  have htopE : μE.toOuterMeasure S ≠ ⊤ := by
    have h1 : μE.toOuterMeasure S ≤ 1 := by
      calc μE.toOuterMeasure S ≤ μE.toOuterMeasure Set.univ :=
          μE.toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
    exact ne_of_lt (lt_of_le_of_lt h1 ENNReal.one_lt_top)
  exact le_trans hextr (ENNReal.toReal_mono htopE hle_out)

/-- Single-point diO extraction on an unpadded `ClassicalEncObf` for hybrid-sized circuits
`C_b ≡ B_b` of size `|B₀| + |B₁| + 4n + 8`. -/
theorem ClassicalEncObf.lem_diO_of_hybrids {X Y : Mode} {O : ClassicalEncObf X Y}
    (hsec : O.IsIOSecure) (A : ClassicalQPT) (p : Polynomial ℕ) :
    ∃ Ext : ClassicalQPT,
      ∀ (n : ℕ → ℕ) (B₀ B₁ C₀ C₁ : ∀ lam, Circuit Boolean.signature (n lam) 1),
        PolynomiallyBounded n →
        PolynomiallyBounded (fun lam => (B₀ lam).size) →
        PolynomiallyBounded (fun lam => (B₁ lam).size) →
        (∀ lam, (C₀ lam).size = (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8) →
        (∀ lam, (C₁ lam).size = (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8) →
        (∀ lam x, (C₀ lam).eval Boolean.interpretation x 0 =
          (B₀ lam).eval Boolean.interpretation x 0) →
        (∀ lam x, (C₁ lam).eval Boolean.interpretation x 0 =
          (B₁ lam).eval Boolean.interpretation x 0) →
        (∀ lam (x y : BitString (n lam)),
          (B₀ lam).eval Boolean.interpretation x 0 ≠ (B₁ lam).eval Boolean.interpretation x 0 →
          (B₀ lam).eval Boolean.interpretation y 0 ≠ (B₁ lam).eval Boolean.interpretation y 0 →
          x = y) →
        ∀ (cls : ℕ → List Bool), PolynomiallyBounded (fun lam => (cls lam).length) →
        ∃ N : ℕ, ∀ lam ≥ N,
          2 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
            (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun obfC =>
              A.evalBit (encPair encBits encBits (obfC, cls lam))) true).toReal -
            (((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun obfC =>
              A.evalBit (encPair encBits encBits (obfC, cls lam))) true).toReal →
          (1 / 2 : ℝ) ≤
            ((Ext.eval (encPair encUnary
                (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
                (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, cls lam))))).toOuterMeasure
              { w | ∃ x : BitString (n lam), w = List.ofFn x ∧
                (B₀ lam).eval Boolean.interpretation x 0 ≠
                  (B₁ lam).eval Boolean.interpretation x 0 }).toReal := by
  obtain ⟨F, hF⟩ := O.exists_feedSingle A
  have hF_acc (lam : ℕ) (C : BoolCircuit) (cls : List Bool) :
      F.acceptProb (encPair encUnary (encPair (Boolean.encCircuit 1) encBits) (lam, (C, cls))) =
        (((O.obfEval lam C).bind fun obfC =>
          A.evalBit (encPair encBits encBits (obfC, cls))) true).toReal := by
    rw [ClassicalQPT.acceptProb_eq, ClassicalQPT.evalBit_eq, hF lam C cls, PMF.map_bind]
    simp_rw [← ClassicalQPT.evalBit_eq]
  obtain ⟨Ext, hExt⟩ := extract_of_feed_io F p (fun n D₀ D₁ hn hs hsize hequiv cls hcls => by
    simpa only [hF_acc] using classical_io_gap_negligible hsec A D₀ D₁ hn hs hsize hequiv cls hcls)
  refine ⟨Ext, fun n B₀ B₁ C₀ C₁ hn hB0 hB1 hsz0 hsz1 hev0 hev1 huniq cls hcls => ?_⟩
  obtain ⟨N, hN⟩ := hExt n B₀ B₁ C₀ C₁ hn hB0 hB1 hsz0 hsz1 hev0 hev1 huniq cls hcls
  exact ⟨N, fun lam hlam hdist => hN lam hlam (by simpa only [hF_acc] using hdist)⟩

/-- Single-point diO extraction on an unpadded `QuantumEncObf` for hybrid-sized circuits
`C_b ≡ B_b` of size `|B₀| + |B₁| + 4n + 8`. -/
theorem QuantumEncObf.lem_diO_of_hybrids {O : QuantumEncObf}
    (hsec : O.IsIOSecure) (A : QuantumInputQPT) (p : Polynomial ℕ) :
    ∃ Ext : ClassicalQPT,
      ∀ (n : ℕ → ℕ) (B₀ B₁ C₀ C₁ : ∀ lam, Circuit Boolean.signature (n lam) 1),
        PolynomiallyBounded n →
        PolynomiallyBounded (fun lam => (B₀ lam).size) →
        PolynomiallyBounded (fun lam => (B₁ lam).size) →
        (∀ lam, (C₀ lam).size = (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8) →
        (∀ lam, (C₁ lam).size = (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8) →
        (∀ lam x, (C₀ lam).eval Boolean.interpretation x 0 =
          (B₀ lam).eval Boolean.interpretation x 0) →
        (∀ lam x, (C₁ lam).eval Boolean.interpretation x 0 =
          (B₁ lam).eval Boolean.interpretation x 0) →
        (∀ lam (x y : BitString (n lam)),
          (B₀ lam).eval Boolean.interpretation x 0 ≠ (B₁ lam).eval Boolean.interpretation x 0 →
          (B₀ lam).eval Boolean.interpretation y 0 ≠ (B₁ lam).eval Boolean.interpretation y 0 →
          x = y) →
        ∀ (cls : ℕ → List Bool), PolynomiallyBounded (fun lam => (cls lam).length) →
        ∃ N : ℕ, ∀ lam ≥ N,
          2 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
            (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun ρ => A.evalBit (cls lam) ρ) true).toReal -
            (((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun ρ => A.evalBit (cls lam) ρ) true).toReal →
          (1 / 2 : ℝ) ≤
            ((Ext.eval (encPair encUnary
                (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
                (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, cls lam))))).toOuterMeasure
              { w | ∃ x : BitString (n lam), w = List.ofFn x ∧
                (B₀ lam).eval Boolean.interpretation x 0 ≠
                  (B₁ lam).eval Boolean.interpretation x 0 }).toReal := by
  obtain ⟨F, hF⟩ := O.exists_feedSingle A
  have hF_acc (lam : ℕ) (C : BoolCircuit) (cls : List Bool) :
      F.acceptProb (encPair encUnary (encPair (Boolean.encCircuit 1) encBits) (lam, (C, cls))) =
        (((O.obfEval lam C).bind fun ρ => A.evalBit cls ρ) true).toReal := by
    rw [ClassicalQPT.acceptProb_eq, ClassicalQPT.evalBit_eq, hF lam C cls, PMF.map_bind]
    simp_rw [← QuantumInputQPT.evalBit_eq]
  obtain ⟨Ext, hExt⟩ := extract_of_feed_io F p (fun n D₀ D₁ hn hs hsize hequiv cls hcls => by
    simpa only [hF_acc] using quantum_io_gap_negligible hsec A D₀ D₁ hn hs hsize hequiv cls hcls)
  refine ⟨Ext, fun n B₀ B₁ C₀ C₁ hn hB0 hB1 hsz0 hsz1 hev0 hev1 huniq cls hcls => ?_⟩
  obtain ⟨N, hN⟩ := hExt n B₀ B₁ C₀ C₁ hn hB0 hB1 hsz0 hsz1 hev0 hev1 huniq cls hcls
  exact ⟨N, fun lam hlam hdist => hN lam hlam (by simpa only [hF_acc] using hdist)⟩

/-- Helper: duplicate `x : ℕ × (BoolCircuit × (BoolCircuit × List Bool))` into the `(lam, (B₀,
(B₁, EDiO x)))` format expected by `lem_diO_of_hybrids`'s extractor. -/
theorem wrap_diO_extractor (Ext : ClassicalQPT) :
    ∃ Ext' : ClassicalQPT,
      ∀ (lam : ℕ) (B₀ B₁ : BoolCircuit) (z : List Bool),
        let EDiO := encPair encUnary
          (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
        Ext'.eval (EDiO (lam, (B₀, (B₁, z)))) =
          Ext.eval (EDiO (lam, (B₀, (B₁, EDiO (lam, (B₀, (B₁, z))))))) := by
  let EDiO := encPair encUnary
    (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
  have hdup : ComputableInPolyTime
      (fun p : ℕ × (BoolCircuit × (BoolCircuit × List Bool)) =>
        EDiO (p.1, (p.2.1, (p.2.2.1, EDiO p)))) EDiO encBits := by
    have hlam := ComputableInPolyTime.fst encUnary
      (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
    have hr1 := ComputableInPolyTime.snd encUnary
      (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
    have hB₀ := (ComputableInPolyTime.fst (Boolean.encCircuit 1)
      (encPair (Boolean.encCircuit 1) encBits)).comp hr1
    have hr2 := (ComputableInPolyTime.snd (Boolean.encCircuit 1)
      (encPair (Boolean.encCircuit 1) encBits)).comp hr1
    have hB₁ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) encBits).comp hr2
    have hself := ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := EDiO))
    exact ComputableInPolyTime.encoding_comp
      (hlam.prod (ComputableInPolyTime.encoding_comp
        (hB₀.prod (ComputableInPolyTime.encoding_comp (hB₁.prod hself)))))
  obtain ⟨cD, dD, hpbD⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp hdup)
  obtain ⟨cE, dE, hpbE⟩ := exists_poly_bound Ext.polyTime_width
  let W (L : ℕ) : ℕ := cE * (cD * (L + 1) ^ dD + 1) ^ dE
  have hW : ComputableInPolyTime W encUnary encUnary :=
    (ComputableInPolyTime.const cE).unary_mul'
      ((ComputableInPolyTime.unary_pow dE).comp
        (((ComputableInPolyTime.const cD).unary_mul'
          ((ComputableInPolyTime.unary_pow dD).comp
            ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))).unary_add'
          (.const 1)))
  have hprog : IsOraclePPTOn (Operation := DeviceOp) EDiO encBits
      (fun p =>
        let inp := EDiO (p.1, (p.2.1, (p.2.2.1, EDiO p)))
        shiftProgram 0 (Ext.width inp.length) (Ext.program inp)) :=
    isOraclePPTOn_shiftProgram Ext.oraclePPT hdup (.const 0)
      (Ext.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hdup))
  obtain ⟨Ext', hExt'⟩ := exists_classicalQPT_ofOraclePPTOn W hW _ hprog
  refine ⟨Ext', fun lam B₀ B₁ z => ?_⟩
  dsimp only
  rw [hExt' (lam, (B₀, (B₁, z)))]
  have hlen := hpbD (lam, (B₀, (B₁, z)))
  dsimp only [Function.comp_apply] at hlen
  have hw := hpbE (EDiO (lam, (B₀, (B₁, EDiO (lam, (B₀, (B₁, z))))))).length
  simp only [encUnary_apply, List.length_replicate] at hw
  have hw_le : Ext.width (EDiO (lam, (B₀, (B₁, EDiO (lam, (B₀, (B₁, z))))))).length ≤
      W (EDiO (lam, (B₀, (B₁, z)))).length :=
    le_trans hw (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by omega) dE))
  exact runWith_shiftProgram_zero_classical Ext _ hw_le

/-- Helper: polynomial bound on `EDiO (lam, (C₀ lam, (C₁ lam, z lam)))` length. -/
theorem polyBounded_EDiO_length {n : ℕ → ℕ}
    (C₀ C₁ : ∀ lam, Circuit Boolean.signature (n lam) 1)
    (hn : PolynomiallyBounded n)
    (hs0 : PolynomiallyBounded (fun lam => (C₀ lam).size))
    (hs1 : PolynomiallyBounded (fun lam => (C₁ lam).size))
    (z : ℕ → List Bool) (hz : PolynomiallyBounded (fun lam => (z lam).length)) :
    PolynomiallyBounded fun lam =>
      (encPair encUnary (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
        (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))).length := by
  obtain ⟨c0, d0, h0⟩ := polynomiallyBounded_iff_le.mp (polyBounded_length_encCircuit C₀ hn hs0)
  obtain ⟨c1, d1, h1⟩ := polynomiallyBounded_iff_le.mp (polyBounded_length_encCircuit C₁ hn hs1)
  obtain ⟨cz, dz, hzb⟩ := polynomiallyBounded_iff_le.mp hz
  rw [polynomiallyBounded_iff_le]
  let D := max (max d0 d1) (max dz 1)
  refine ⟨2 + 2 * c0 + 2 * c1 + cz + 6, D, fun lam => ?_⟩
  simp only [length_encPair, encUnary_apply, List.length_replicate, encBits,
    Function.Embedding.coe_refl, id_eq]
  have hlamD : lam ≤ (lam + 1) ^ D :=
    le_trans (show lam ≤ (lam + 1) ^ 1 by simp) (Nat.pow_le_pow_right (by omega)
      (le_trans (le_max_right dz 1) (le_max_right (max d0 d1) (max dz 1))))
  have h1D : 1 ≤ (lam + 1) ^ D := one_le_pow₀ (by omega)
  have h0' := (h0 lam).trans (Nat.mul_le_mul_left c0
    (Nat.pow_le_pow_right (by omega)
      (le_trans (le_max_left d0 d1) (le_max_left (max d0 d1) (max dz 1)))))
  have h1' := (h1 lam).trans (Nat.mul_le_mul_left c1
    (Nat.pow_le_pow_right (by omega)
      (le_trans (le_max_right d0 d1) (le_max_left (max d0 d1) (max dz 1)))))
  have hz' := (hzb lam).trans (Nat.mul_le_mul_left cz
    (Nat.pow_le_pow_right (by omega)
      (le_trans (le_max_left dz 1) (le_max_right (max d0 d1) (max dz 1)))))
  nlinarith

/-- Lemma `lem:diO` (`def_obf.tex:92-94`): for every `(X, Y, Z) ∈ {Q, C}^3`, any `(X, Y, Z)`-iO
for classical circuits (with the standard Boyle–Chung–Pass `2|C| + 4n + 8` padding `O.pad`) is a
`(X, Y, Z)`-single-point diO for classical circuits. -/
theorem lem_diO {X Y Z : Mode} {O : ObfScheme X Y Z} (hO : O.IsIO) :
    O.pad.IsSinglePointDiO := by
  refine ⟨(ObfScheme.isIO_pad hO).1, ?_⟩
  let EDiO := encPair encUnary
    (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
  cases Z with
  | C =>
    change ClassicalEncObf X Y at O
    intro A p
    have hreord : ComputableInPolyTime
        (fun q : List Bool × (ℕ × (BoolCircuit × (BoolCircuit × List Bool))) =>
          encPair encUnary (encPair encBits
            (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits)))
            (q.2.1, (q.1, q.2.2)))
        (encPair encBits EDiO) encBits := by
      have hobf := ComputableInPolyTime.fst encBits EDiO
      have hrest := ComputableInPolyTime.snd encBits EDiO
      have hlam := (ComputableInPolyTime.fst encUnary _).comp hrest
      have htail := (ComputableInPolyTime.snd encUnary _).comp hrest
      exact ComputableInPolyTime.encoding_comp
        (hlam.prod (ComputableInPolyTime.encoding_comp (hobf.prod htail)))
    obtain ⟨cR, dR, hpbR⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp hreord)
    obtain ⟨cA, dA, hpbA⟩ := exists_poly_bound A.polyTime_width
    let W (L : ℕ) : ℕ := cA * (cR * (L + 1) ^ dR + 1) ^ dA
    have hW : ComputableInPolyTime W encUnary encUnary :=
      (ComputableInPolyTime.const cA).unary_mul'
        ((ComputableInPolyTime.unary_pow dA).comp
          (((ComputableInPolyTime.const cR).unary_mul'
            ((ComputableInPolyTime.unary_pow dR).comp
              ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))).unary_add'
            (.const 1)))
    obtain ⟨A', hA'⟩ := exists_classicalQPT_ofOraclePPTOn W hW
      (fun q : List Bool × (ℕ × (BoolCircuit × (BoolCircuit × List Bool))) =>
        let inp := encPair encUnary (encPair encBits
          (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits)))
          (q.2.1, (q.1, q.2.2))
        shiftProgram 0 (A.width inp.length) (A.program inp))
      (isOraclePPTOn_shiftProgram A.oraclePPT hreord (.const 0)
        (A.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hreord)))
    have hA'_eval (obfC : List Bool) (lam : ℕ) (C₀ C₁ : BoolCircuit) (z : List Bool) :
        A'.evalBit (encPair encBits encBits (obfC, EDiO (lam, (C₀, (C₁, z))))) =
        A.evalBit (encPair encUnary (encPair encBits
          (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits)))
          (lam, (obfC, (C₀, (C₁, z))))) := by
      have henc : encPair encBits encBits (obfC, EDiO (lam, (C₀, (C₁, z)))) =
          encPair encBits EDiO (obfC, (lam, (C₀, (C₁, z)))) := by simp [encPair_apply]
      rw [ClassicalQPT.evalBit_eq, ClassicalQPT.evalBit_eq, henc, hA']
      have hlen := hpbR (obfC, (lam, (C₀, (C₁, z))))
      dsimp only [Function.comp_apply] at hlen
      have hw := hpbA (encPair encUnary (encPair encBits
        (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits)))
        (lam, (obfC, (C₀, (C₁, z))))).length
      simp only [encUnary_apply, List.length_replicate] at hw
      have hw_le : A.width _ ≤ W (encPair encBits EDiO (obfC, (lam, (C₀, (C₁, z))))).length :=
        le_trans hw (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) dA))
      rw [runWith_shiftProgram_zero_classical A _ hw_le]
    obtain ⟨Ext, hExt⟩ := O.lem_diO_of_hybrids hO.2 A' p
    obtain ⟨Ext', hExt'⟩ := wrap_diO_extractor Ext
    refine ⟨Ext', 1, fun n C₀ C₁ hn hs hsize huniq z hz => ?_⟩
    have hs1 : PolynomiallyBounded (fun lam => (C₁ lam).size) := by simpa only [← hsize] using hs
    have hcls_pb := polyBounded_EDiO_length C₀ C₁ hn hs hs1 z hz
    obtain ⟨N, hN⟩ := hExt n C₀ C₁
      (fun lam => (BoolCircuit.padDiO ⟨n lam, C₀ lam⟩).2)
      (fun lam => (BoolCircuit.padDiO ⟨n lam, C₁ lam⟩).2)
      hn hs hs1
      (fun lam => by rw [BoolCircuit.size_padDiO, hsize lam]; dsimp only; omega)
      (fun lam => by rw [BoolCircuit.size_padDiO, hsize lam]; dsimp only; omega)
      (fun lam x => BoolCircuit.eval_padDiO ⟨n lam, C₀ lam⟩ x)
      (fun lam x => BoolCircuit.eval_padDiO ⟨n lam, C₁ lam⟩ x)
      huniq (fun lam => EDiO (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))) hcls_pb
    refine ⟨N, fun lam hlam hdist => ?_⟩
    have hgap : 2 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
        (((O.obfEval lam ⟨n lam, (BoolCircuit.padDiO ⟨n lam, C₁ lam⟩).2⟩).bind fun obfC =>
          A'.evalBit (encPair encBits encBits
            (obfC, EDiO (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))))) true).toReal -
        (((O.obfEval lam ⟨n lam, (BoolCircuit.padDiO ⟨n lam, C₀ lam⟩).2⟩).bind fun obfC =>
          A'.evalBit (encPair encBits encBits
            (obfC, EDiO (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))))) true).toReal := by
      simp_rw [hA'_eval]
      have hp0 : (ClassicalEncObf.pad O).obfEval lam ⟨n lam, C₀ lam⟩ =
          O.obfEval lam ⟨n lam, (BoolCircuit.padDiO ⟨n lam, C₀ lam⟩).2⟩ :=
        O.obfEval_pad lam ⟨n lam, C₀ lam⟩
      have hp1 : (ClassicalEncObf.pad O).obfEval lam ⟨n lam, C₁ lam⟩ =
          O.obfEval lam ⟨n lam, (BoolCircuit.padDiO ⟨n lam, C₁ lam⟩).2⟩ :=
        O.obfEval_pad lam ⟨n lam, C₁ lam⟩
      change (1 / 2 : ℝ) + 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
        (1 / 2 : ℝ) * (1 - ((((ClassicalEncObf.pad O).obfEval lam ⟨n lam, C₀ lam⟩).bind fun obfC =>
          A.evalBit (encPair encUnary (encPair encBits
            (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits)))
            (lam, (obfC, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))))) true).toReal) +
        (1 / 2 : ℝ) * ((((ClassicalEncObf.pad O).obfEval lam ⟨n lam, C₁ lam⟩).bind fun obfC =>
          A.evalBit (encPair encUnary (encPair encBits
            (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits)))
            (lam, (obfC, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))))) true).toReal at hdist
      rw [hp0, hp1] at hdist
      have h2 : (2 : ℝ) / (((p.eval lam : ℕ) : ℝ) + 1) =
          2 * (1 / (((p.eval lam : ℕ) : ℝ) + 1)) := by ring
      linarith
    have hres := hN lam hlam hgap
    rw [hExt' lam ⟨n lam, C₀ lam⟩ ⟨n lam, C₁ lam⟩ (z lam)]
    have hq1 : (1 : ℝ) / ((((1 : Polynomial ℕ).eval lam : ℕ) : ℝ) + 1) = 1 / 2 := by
      simp; norm_num
    rw [hq1]
    exact hres
  | Q =>
    intro A p
    obtain ⟨Ext, hExt⟩ := O.2.lem_diO_of_hybrids hO.2 A p
    obtain ⟨Ext', hExt'⟩ := wrap_diO_extractor Ext
    refine ⟨Ext', 1, fun n C₀ C₁ hn hs hsize huniq z hz => ?_⟩
    have hs1 : PolynomiallyBounded (fun lam => (C₁ lam).size) := by simpa only [← hsize] using hs
    have hcls_pb := polyBounded_EDiO_length C₀ C₁ hn hs hs1 z hz
    obtain ⟨N, hN⟩ := hExt n C₀ C₁
      (fun lam => (BoolCircuit.padDiO ⟨n lam, C₀ lam⟩).2)
      (fun lam => (BoolCircuit.padDiO ⟨n lam, C₁ lam⟩).2)
      hn hs hs1
      (fun lam => by rw [BoolCircuit.size_padDiO, hsize lam]; dsimp only; omega)
      (fun lam => by rw [BoolCircuit.size_padDiO, hsize lam]; dsimp only; omega)
      (fun lam x => BoolCircuit.eval_padDiO ⟨n lam, C₀ lam⟩ x)
      (fun lam x => BoolCircuit.eval_padDiO ⟨n lam, C₁ lam⟩ x)
      huniq (fun lam => EDiO (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))) hcls_pb
    refine ⟨N, fun lam hlam hdist => ?_⟩
    have hcast_bind (C : BoolCircuit) (x : List Bool) :
        ((O.2.pad.obfEval lam C).bind fun ρ => A.evalBit x ρ) =
        ((O.2.obfEval lam C.padDiO).bind fun ρ => A.evalBit x ρ) := by
      rw [← O.2.obfEval_pad lam C, PMF.bind_map]
      congr 1; funext ρ
      have : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (σ : QuantumState q₁),
          A.evalBit x (σ.cast hq) = A.evalBit x σ := by
        intro q₁ q₂ hq σ; subst hq; rfl
      exact (this _ ρ).symm
    have hgap : 2 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
        (((O.2.obfEval lam ⟨n lam, (BoolCircuit.padDiO ⟨n lam, C₁ lam⟩).2⟩).bind fun ρ =>
          A.evalBit (EDiO (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))) ρ) true).toReal -
        (((O.2.obfEval lam ⟨n lam, (BoolCircuit.padDiO ⟨n lam, C₀ lam⟩).2⟩).bind fun ρ =>
          A.evalBit (EDiO (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))) ρ) true).toReal := by
      change (1 / 2 : ℝ) + 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
        (1 / 2 : ℝ) * (1 - (((O.2.pad.obfEval lam ⟨n lam, C₀ lam⟩).bind fun ρ =>
          A.evalBit (EDiO (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))) ρ) true).toReal) +
        (1 / 2 : ℝ) * (((O.2.pad.obfEval lam ⟨n lam, C₁ lam⟩).bind fun ρ =>
          A.evalBit (EDiO (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩,
            z lam)))) ρ) true).toReal at hdist
      rw [hcast_bind ⟨n lam, C₀ lam⟩, hcast_bind ⟨n lam, C₁ lam⟩] at hdist
      have hpad_eta (C : Circuit Boolean.signature (n lam) 1) :
          BoolCircuit.padDiO ⟨n lam, C⟩ = ⟨n lam, (BoolCircuit.padDiO ⟨n lam, C⟩).2⟩ := rfl
      rw [hpad_eta (C₀ lam), hpad_eta (C₁ lam)] at hdist
      have h2 : (2 : ℝ) / (((p.eval lam : ℕ) : ℝ) + 1) =
          2 * (1 / (((p.eval lam : ℕ) : ℝ) + 1)) := by ring
      linarith
    have hres := hN lam hlam hgap
    rw [hExt' lam ⟨n lam, C₀ lam⟩ ⟨n lam, C₁ lam⟩ (z lam)]
    have hq1 : (1 : ℝ) / ((((1 : Polynomial ℕ).eval lam : ℕ) : ℝ) + 1) = 1 / 2 := by
      simp; norm_num
    rw [hq1]
    exact hres


end Papers.arxiv_2506_19542
