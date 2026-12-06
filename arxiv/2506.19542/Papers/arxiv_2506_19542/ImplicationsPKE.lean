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
public import Papers.arxiv_2506_19542.FixedRandIO
public import Papers.arxiv_2506_19542.PKEUpgrade
public import Papers.arxiv_2506_19542.EncryptionConsequences
public import Papers.arxiv_2506_19542.QCCCToOWSG
import Papers.arxiv_2506_19542.CircuitGadgets
import Papers.arxiv_2506_19542.NonUniformHybrid
import Papers.arxiv_2506_19542.ClassicalQPTLoop
import Papers.arxiv_2506_19542.ImplicationsHelpers
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event

/-!
# Implications of $(\QQ, \CC, \CC)$-iO: QCCC PKE and Microcrypt Primitives

This module formalizes Section 5.3 (`implication.tex:160-211`) of Morimae, Shirakawa, and
Yamakawa (`arXiv:2506.19542`): assuming `NP ⊈ i.o.BQP` and $(\QQ, \CC, \CC)$-iO for classical
circuits, there exists an IND-CPA secure QCCC public-key encryption scheme (`QCCCPKE`), and hence
`EVOWPuzz`, `OWPuzz`, `MixedOWSG`, `QEFIDPair`, and `EFIPair`.

## Main results

* `finsetBitsEq`, `finsetBitsLe`: finite sets of bit strings of exact / bounded length.
* `exists_nonUniformQPT_of_classicalQPT_advice`: embeds a `ClassicalQPT` with polynomially bounded
  classical advice into `NonUniformQPT`.
* `abs_bind_sub_le_bad_add_good`, `bind_err_le_bad_add_good`: good/bad event decomposition bounds.
* `thm_QCC_QCCC_PKE`: Theorem `thm:QCC_QCCC_PKE` (`implication.tex:160-206`).
* `cor_QCC_EVOWPuzz`: Corollary `cor:QCC_EVOWPuzz` (`implication.tex:208-210`).
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Quantum
open Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ENNReal BigOperators

/-! ### Finite Bit-String Sets, Good/Bad Decomposition, and Classical-Advice `NonUniformQPT` -/

/-- The finite set of all bit strings of exact length `n`. -/
def finsetBitsEq : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (finsetBitsEq n).biUnion fun l => {false :: l, true :: l}

/-- Membership in `finsetBitsEq n` is equivalent to having length `n`. -/
theorem mem_finsetBitsEq {n : ℕ} {w : List Bool} :
    w ∈ finsetBitsEq n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [finsetBitsEq]
  | succ n ih =>
    simp only [finsetBitsEq, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, ih]
    constructor
    · rintro ⟨l, hl, rfl | rfl⟩ <;> simp [hl]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons b ws =>
        refine ⟨ws, by simpa using hw, ?_⟩
        cases b <;> simp

/-- The finite set of all bit strings of length at most `B`. -/
def finsetBitsLe (B : ℕ) : Finset (List Bool) :=
  (Finset.range (B + 1)).biUnion finsetBitsEq

/-- Membership in `finsetBitsLe B` is equivalent to having length at most `B`. -/
theorem mem_finsetBitsLe {B : ℕ} {w : List Bool} :
    w ∈ finsetBitsLe B ↔ w.length ≤ B := by
  simp only [finsetBitsLe, Finset.mem_biUnion, Finset.mem_range, mem_finsetBitsEq]
  constructor
  · rintro ⟨n, hn, rfl⟩; omega
  · intro h; exact ⟨w.length, by omega, rfl⟩

/-- Good/bad event bound for error probabilities: if `Pr[K a = true] ≤ M` on a good event `G`,
then `Pr[μ.bind K = true] ≤ Pr_μ[Gᶜ] + M`. -/
theorem bind_err_le_bad_add_good {α : Type*} (μ : PMF α) (K : α → PMF Bool) (G : Set α)
    {M : ℝ} (hM : 0 ≤ M) (hG : ∀ a ∈ G, (K a true).toReal ≤ M) :
    ((μ.bind K) true).toReal ≤ (μ.toOuterMeasure Gᶜ).toReal + M := by
  classical
  have hGc_ne_top : μ.toOuterMeasure Gᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one μ Gᶜ)
  have hbound : (μ.bind K) true ≤ μ.toOuterMeasure Gᶜ + ENNReal.ofReal M := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    have hconst : ENNReal.ofReal M = ∑' a, μ a * ENNReal.ofReal M := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hconst, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ G
    · simp only [Set.indicator, Set.mem_compl_iff, ha, not_true_eq_false, ↓reduceIte, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hM).mpr (hG a ha)
    · simp only [Set.indicator, Set.mem_compl_iff, ha, not_false_eq_true, ↓reduceIte]
      calc μ a * K a true ≤ μ a * 1 := mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
        _ = μ a := mul_one _
        _ ≤ μ a + μ a * ENNReal.ofReal M := le_self_add
  have hne : μ.toOuterMeasure Gᶜ + ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hGc_ne_top, ENNReal.ofReal_ne_top⟩
  calc ((μ.bind K) true).toReal
      ≤ (μ.toOuterMeasure Gᶜ + ENNReal.ofReal M).toReal := ENNReal.toReal_mono hne hbound
    _ = (μ.toOuterMeasure Gᶜ).toReal + M := by
        rw [ENNReal.toReal_add hGc_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hM]

/-- Good/bad event bound for distinguishing advantage: if `|Pr[K₁ a = 1] - Pr[K₂ a = 1]| ≤ M` on a
good event `G`, then `|Pr[μ.bind K₁ = 1] - Pr[μ.bind K₂ = 1]| ≤ Pr_μ[Gᶜ] + M`. -/
theorem abs_bind_sub_le_bad_add_good {α : Type*} (μ : PMF α) (K₁ K₂ : α → PMF Bool) (G : Set α)
    {M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ a ∈ G, |(K₁ a true).toReal - (K₂ a true).toReal| ≤ M) :
    |((μ.bind K₁) true).toReal - ((μ.bind K₂) true).toReal| ≤
      (μ.toOuterMeasure Gᶜ).toReal + M := by
  classical
  have hrepr (K : α → PMF Bool) :
      ((μ.bind K) true).toReal = ∑' a : α, (μ a).toReal * (K a true).toReal := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun a =>
      ENNReal.mul_ne_top (μ.apply_ne_top a) (PMF.apply_ne_top _ _)]
    exact tsum_congr fun a => ENNReal.toReal_mul
  have hsumK (K : α → PMF Bool) : Summable (fun a => (μ a).toReal * (K a true).toReal) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by
          rw [ENNReal.ofReal_one]; exact PMF.coe_le_one (K a) true)))
      (summable_pmf_toReal μ)
  have hsub_sum : Summable (fun a => (μ a).toReal * ((K₁ a true).toReal - (K₂ a true).toReal)) := by
    simpa only [mul_sub] using (hsumK K₁).sub (hsumK K₂)
  have habs_sum : Summable (fun a => |(μ a).toReal * ((K₁ a true).toReal - (K₂ a true).toReal)|) :=
    hsub_sum.abs
  have hind_sum : Summable (fun a => Gᶜ.indicator (fun x => (μ x).toReal) a) :=
    Summable.of_nonneg_of_le
      (fun a => by by_cases ha : a ∈ Gᶜ <;> simp [Set.indicator, ha, ENNReal.toReal_nonneg])
      (fun a => by by_cases ha : a ∈ Gᶜ <;> simp [Set.indicator, ha, ENNReal.toReal_nonneg])
      (summable_pmf_toReal μ)
  have hM_sum : Summable (fun a => (μ a).toReal * M) := (summable_pmf_toReal μ).mul_right M
  have hbad_eq : (μ.toOuterMeasure Gᶜ).toReal =
      ∑' a, Gᶜ.indicator (fun x => (μ x).toReal) a := by
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun a => by
      by_cases ha : a ∈ Gᶜ <;> simp [Set.indicator, ha, μ.apply_ne_top]]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ Gᶜ <;> simp [Set.indicator, ha]
  rw [hrepr K₁, hrepr K₂, ← Summable.tsum_sub (hsumK K₁) (hsumK K₂)]
  have hrew : (∑' a, ((μ a).toReal * (K₁ a true).toReal - (μ a).toReal * (K₂ a true).toReal)) =
      ∑' a, (μ a).toReal * ((K₁ a true).toReal - (K₂ a true).toReal) :=
    tsum_congr fun a => by ring
  rw [hrew]
  calc |∑' a, (μ a).toReal * ((K₁ a true).toReal - (K₂ a true).toReal)|
      ≤ ∑' a, |(μ a).toReal * ((K₁ a true).toReal - (K₂ a true).toReal)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub_sum.norm
    _ ≤ ∑' a, (Gᶜ.indicator (fun x => (μ x).toReal) a + (μ a).toReal * M) := by
        refine Summable.tsum_le_tsum (fun a => ?_) habs_sum (hind_sum.add hM_sum)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        by_cases ha : a ∈ G
        · simp only [Set.indicator, Set.mem_compl_iff, ha, not_true_eq_false, ↓reduceIte, zero_add]
          exact mul_le_mul_of_nonneg_left (hG a ha) ENNReal.toReal_nonneg
        · simp only [Set.indicator, Set.mem_compl_iff, ha, not_false_eq_true, ↓reduceIte]
          have h1 : (K₁ a true).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
            rw [ENNReal.ofReal_one]; exact PMF.coe_le_one (K₁ a) true)
          have h2 : (K₂ a true).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
            rw [ENNReal.ofReal_one]; exact PMF.coe_le_one (K₂ a) true)
          have hdiff : |(K₁ a true).toReal - (K₂ a true).toReal| ≤ 1 :=
            abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := K₁ a true)],
              by linarith [ENNReal.toReal_nonneg (a := K₂ a true)]⟩
          have hmul1 : (μ a).toReal * |(K₁ a true).toReal - (K₂ a true).toReal| ≤ (μ a).toReal :=
            mul_le_of_le_one_right ENNReal.toReal_nonneg hdiff
          have hnn : 0 ≤ (μ a).toReal * M := mul_nonneg ENNReal.toReal_nonneg hM
          linarith
    _ = (μ.toOuterMeasure Gᶜ).toReal + M := by
        rw [Summable.tsum_add hind_sum hM_sum, ← hbad_eq, tsum_mul_right, tsum_pmf_toReal, one_mul]

/-- Wrap any uniform `ClassicalQPT` `D` together with polynomially bounded classical advice `z lam`
into a `NonUniformQPT` `B` satisfying
`B.evalBit lam x (QuantumState.zero 0) =
  D.evalBit (encPair encUnary (encPair encBits encBits) (lam, (z lam, x)))`. -/
theorem exists_nonUniformQPT_of_classicalQPT_advice
    (D : ClassicalQPT) (z : ℕ → List Bool)
    (hz : PolynomiallyBounded (fun lam => (z lam).length)) :
    ∃ B : NonUniformQPT, ∀ (lam : ℕ) (x : List Bool),
      B.evalBit lam x (QuantumState.zero 0) =
        D.evalBit (encPair encUnary (encPair encBits encBits) (lam, (z lam, x))) := by
  obtain ⟨cD, dD, hpbD⟩ := exists_poly_bound D.polyTime_width
  let decNZ : Decoder (encPair encUnary encBits) := Decoder.unary.pair Decoder.bits
  let Q : QuantumInputQPT :=
    { width := fun m q => max q (cD * (5 * m + 3) ^ dD)
      program := fun p =>
        let x := unframe p.1
        let lz := decNZ.decode (dropFrame p.1)
        let inp := encPair encUnary (encPair encBits encBits) (lz.1, (lz.2, x))
        shiftProgram 0 (D.width inp.length) (D.program inp)
      polyTime_width := by
        have hm := ComputableInPolyTime.fst encUnary encUnary
        have hq := ComputableInPolyTime.snd encUnary encUnary
        have harg := ((ComputableInPolyTime.const 5).unary_mul' hm).unary_add' (.const 3)
        exact ComputableInPolyTime.unary_max.comp
          (hq.prod ((ComputableInPolyTime.const cD).unary_mul'
            ((ComputableInPolyTime.unary_pow dD).comp harg)))
      inWidth_le := fun _ _ => le_max_left _ _
      oraclePPT := by
        have hp1 := ComputableInPolyTime.fst encBits encUnary
        have hx := ComputableInPolyTime.unframe.comp hp1
        have hlz := decNZ.computableInPolyTime.comp (ComputableInPolyTime.dropFrame.comp hp1)
        have hlam := (ComputableInPolyTime.fst encUnary encBits).comp hlz
        have hz' := (ComputableInPolyTime.snd encUnary encBits).comp hlz
        have hinp := ComputableInPolyTime.encoding_comp
          (hlam.prod (ComputableInPolyTime.encoding_comp (hz'.prod hx)))
        exact isOraclePPTOn_shiftProgram D.oraclePPT hinp (.const 0)
          (D.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp)) }
  let Qtriv : QuantumInputQPT :=
    { width := fun _ q => q
      program := fun _ => pure []
      polyTime_width := ComputableInPolyTime.snd encUnary encUnary
      inWidth_le := fun _ _ => le_rfl
      oraclePPT := (ComputableInPolyTime.const []).isOraclePPTOn }
  let Atriv : NonUniformQPT :=
    { alg := Qtriv
      advWidth := fun _ => 0
      poly_advWidth := PolynomiallyBounded.const 0
      advice := fun _ => QuantumState.zero 0 }
  let z' (lam : ℕ) : List Bool := encPair encUnary encBits (lam, z lam)
  have hz' : PolynomiallyBounded (fun lam => (z' lam).length) := by
    obtain ⟨cz, dz, hcz⟩ := polynomiallyBounded_iff_le.mp hz
    rw [polynomiallyBounded_iff_le]
    refine ⟨cz + 3, max dz 1, fun lam => ?_⟩
    have h1 : (z lam).length ≤ cz * (lam + 1) ^ max dz 1 :=
      (hcz lam).trans (Nat.mul_le_mul_left cz (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    have h2 : lam ≤ (lam + 1) ^ max dz 1 :=
      le_trans (by simp : lam ≤ (lam + 1) ^ 1) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have h3 : 1 ≤ (lam + 1) ^ max dz 1 := one_le_pow₀ (by omega)
    have hlen : (z' lam).length = 2 * lam + 1 + (z lam).length := by
      simp [z', encUnary_apply, encBits_apply]
    nlinarith
  obtain ⟨B, hB⟩ := exists_nonUniformQPT_with_extraAdvice Q Atriv z' hz'
  refine ⟨B, fun lam x => ?_⟩
  rw [NonUniformQPT.evalBit_eq, hB lam x]
  dsimp only [Atriv]
  rw [QuantumInputQPT.eval_eq, ClassicalQPT.evalBit_eq, ClassicalQPT.eval_eq]
  set raw := encPair encBits encBits (x, z' lam)
  set inp := encPair encUnary (encPair encBits encBits) (lam, (z lam, x))
  have hdec_un : unframe raw = x := unframe_encPair_encBits encBits x (z' lam)
  have hdec_dr : dropFrame raw = z' lam := dropFrame_encPair_encBits encBits x (z' lam)
  have hdec_lz : decNZ.decode (z' lam) = (lam, z lam) := decNZ.decode_enc _
  have hraw_ge : lam ≤ raw.length ∧ (z lam).length ≤ raw.length ∧ x.length ≤ raw.length := by
    have h1 : raw.length = 2 * x.length + 1 + (2 * lam + 1 + (z lam).length) := by
      simp [raw, z', encUnary_apply, encBits_apply]
    omega
  have hinp_le : inp.length ≤ 5 * raw.length + 2 := by
    have h1 : inp.length = 2 * lam + 1 + (2 * (z lam).length + 1 + x.length) := by
      simp [inp, encUnary_apply, encBits_apply]
    omega
  have hwD : D.width inp.length ≤ Q.width raw.length 0 := by
    have h1 := hpbD inp.length
    rw [encUnary_apply, List.length_replicate] at h1
    have h2 : D.width inp.length ≤ cD * (5 * raw.length + 3) ^ dD :=
      h1.trans (Nat.mul_le_mul_left cD (Nat.pow_le_pow_left (by omega) dD))
    exact le_trans h2 (le_max_right _ _)
  have h0wD : 0 + D.width inp.length ≤ Q.width raw.length 0 := by simpa using hwD
  have hzero00 : (QuantumState.zero 0).tensor (QuantumState.zero 0) = QuantumState.zero 0 := by
    ext u v
    simp only [QuantumState.tensor_density, QuantumState.zero_density, Matrix.reindex_apply,
      Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pureState_apply,
        ket_apply]
    have h0 (f : Fin 0 → Bool) : f = fun _ => false := funext fun i => Fin.elim0 i
    simp [h0]
  have hz0 : ((QuantumState.zero 0).tensor (QuantumState.zero 0)).toDevice
      (Q.inWidth_le raw.length 0) = zeroDevice (Q.width raw.length 0) := by
    rw [hzero00]
    apply DeviceState.ext
    · ext u v
      rw [QuantumState.toDevice_density, zeroDevice_density, QuantumState.embedPrefix_zero]
    · exact Subsingleton.elim _ _
  change (((ProbOracleComp.runWith (qHandler (Q.width raw.length (0 + 0)))
      (Q.program (raw, 0 + 0))
      (((QuantumState.zero 0).tensor (QuantumState.zero 0)).toDevice
        (Q.inWidth_le raw.length (0 + 0)))).map Prod.fst).map fun w => w.headD false) = _
  simp only [Nat.zero_add]
  dsimp only [Q]
  rw [hdec_un, hdec_dr, hdec_lz, hz0, runWith_shiftProgram_zeroDevice h0wD]

/-! ### Main Theorem (`thm:QCC_QCCC_PKE`) and Corollary (`cor:QCC_EVOWPuzz`) -/

/-- **Theorem `thm:QCC_QCCC_PKE`** (`implication.tex:160-206`): assuming `NP ⊈ i.o.BQP` and the
existence of $(\QQ, \CC, \CC)$-iO for classical circuits, there exists an IND-CPA secure QCCC
public-key encryption scheme (`QCCCPKE`). -/
theorem thm_QCC_QCCC_PKE {O : ClassicalEncObf .Q .C} (hO : O.IsIO)
    (hNP : ¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) :
    Nonempty QCCCPKE := by
  classical
  -- Step 1: Amplify to fixed-randomness correctness (`lem:fixed_randomness_correctness`).
  obtain ⟨O', hO', cR, dR, evalDet, hevalDet, hlaw, hsimul⟩ :=
    lem_fixed_randomness_correctness O hO
  -- Step 2: Apply Theorem `thm:main` to `O'`.
  obtain ⟨m, s, hm_pt, hs_pt, hs_ge, hmain⟩ := thm_main_classical hO' hNP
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
  -- Step 3: Polynomial bounds on `O'.obfEval` output length, `rLen`, and `Bpref`.
  obtain ⟨coL, doL, hlenO⟩ := O'.obfOraclePPT.length_le
  have hcircP_pt : ComputableInPolyTime
      (fun p : ℕ × List Bool => (⟨p.2.length, pointCircuit p.2 (s p.1)⟩ : BoolCircuit))
      (encPair encUnary encBits) (Boolean.encCircuit 1) :=
    computableInPolyTime_pointCircuit.comp
      ((ComputableInPolyTime.snd encUnary encBits).prod
        (hs_pt.comp (ComputableInPolyTime.fst encUnary encBits)))
  have hcircZ_pt : ComputableInPolyTime
      (fun lam : ℕ => (⟨m lam, zeroCircuit (m lam) (s lam)⟩ : BoolCircuit))
      encUnary (Boolean.encCircuit 1) :=
    computableInPolyTime_zeroCircuit.comp (hm_pt.prod hs_pt)
  obtain ⟨cP, dP, hpbP⟩ := exists_poly_bound
    (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_enc_eq hcircP_pt fun _ => rfl))
  obtain ⟨cZ, dZ, hpbZ⟩ := exists_poly_bound
    (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_enc_eq hcircZ_pt fun _ => rfl))
  let encInB (lam : ℕ) : ℕ := max (cP * (2 * lam + 1 + m lam + 1) ^ dP) (cZ * (lam + 1) ^ dZ)
  let obfB (lam : ℕ) : ℕ := coL * (2 * lam + 1 + encInB lam + 1) ^ doL
  let rLen (lam : ℕ) : ℕ := cR * (2 * obfB lam + 1 + m lam + 1) ^ dR
  let Bpref (lam : ℕ) : ℕ := 2 * obfB lam + 1 + rLen lam
  have hencInB_pt : ComputableInPolyTime encInB encUnary encUnary := by
    have hl := ComputableInPolyTime.id' (encIn := encUnary)
    have h1 := (ComputableInPolyTime.const cP).unary_mul'
      ((ComputableInPolyTime.unary_pow dP).comp
        ((((ComputableInPolyTime.const 2).unary_mul' hl).unary_add' (.const 1)).unary_add'
          (hm_pt.unary_add' (.const 1))))
    have h2 := (ComputableInPolyTime.const cZ).unary_mul'
      ((ComputableInPolyTime.unary_pow dZ).comp (hl.unary_add' (.const 1)))
    exact ComputableInPolyTime.unary_max.comp (h1.prod h2)
  have hobfB_pt : ComputableInPolyTime obfB encUnary encUnary := by
    have hl := ComputableInPolyTime.id' (encIn := encUnary)
    exact (ComputableInPolyTime.const coL).unary_mul'
      ((ComputableInPolyTime.unary_pow doL).comp
        ((((ComputableInPolyTime.const 2).unary_mul' hl).unary_add' (.const 1)).unary_add'
          (hencInB_pt.unary_add' (.const 1))))
  have hrLen_pt : ComputableInPolyTime rLen encUnary encUnary :=
    (ComputableInPolyTime.const cR).unary_mul'
      ((ComputableInPolyTime.unary_pow dR).comp
        ((((ComputableInPolyTime.const 2).unary_mul' hobfB_pt).unary_add' (.const 1)).unary_add'
          (hm_pt.unary_add' (.const 1))))
  have hBpref_pt : ComputableInPolyTime Bpref encUnary encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul' hobfB_pt).unary_add' (.const 1)).unary_add'
      hrLen_pt
  have hobfB_pb : PolynomiallyBounded obfB := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hobfB_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  have hlen_obfP (lam : ℕ) (k : BitString (m lam)) (pkObf : List Bool)
      (h : pkObf ∈ (O'.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).support) :
      pkObf.length ≤ obfB lam := by
    rw [ClassicalEncObf.obfEval_eq, PMF.mem_support_map_iff] at h
    obtain ⟨⟨y, s1⟩, hrun, hy⟩ := h
    subst hy
    have h1 := hlenO (lam, ⟨m lam, pointCircuitBit k (s lam)⟩) _ (qHandler _)
      (zeroDevice _) s1 y hrun
    have h2 : (Boolean.encCircuit 1 ⟨m lam, pointCircuitBit k (s lam)⟩).length ≤ encInB lam := by
      have h0 := hpbP (lam, List.ofFn k)
      dsimp only [Function.comp_apply] at h0
      have hclen :
          (Boolean.encCircuit 1 ⟨m lam, pointCircuitBit k (s lam)⟩).length =
            (Boolean.encCircuit 1 ⟨(List.ofFn k).length, pointCircuit (List.ofFn k) (s lam)⟩).length
          := congrArg (fun c => (Boolean.encCircuit 1 c).length)
            (boolCircuit_pointCircuitBit k (s lam))
      rw [hclen]
      have hlen_in : (encPair encUnary encBits (lam, List.ofFn k)).length =
        2 * lam + 1 + m lam := by
        simp [encUnary_apply, encBits_apply]
      rw [hlen_in] at h0
      exact le_trans h0 (le_max_left _ _)
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at h1
    exact le_trans h1 (Nat.mul_le_mul_left coL (Nat.pow_le_pow_left (by omega) doL))
  have hlen_obfZ (lam : ℕ) (pkObf : List Bool)
      (h : pkObf ∈ (O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).support) :
      pkObf.length ≤ obfB lam := by
    rw [ClassicalEncObf.obfEval_eq, PMF.mem_support_map_iff] at h
    obtain ⟨⟨y, s1⟩, hrun, hy⟩ := h
    subst hy
    have h1 := hlenO (lam, ⟨m lam, zeroCircuit (m lam) (s lam)⟩) _ (qHandler _)
      (zeroDevice _) s1 y hrun
    have h2 : (Boolean.encCircuit 1 ⟨m lam, zeroCircuit (m lam) (s lam)⟩).length ≤ encInB lam := by
      have h0 := hpbZ lam
      rw [encUnary_apply, List.length_replicate] at h0
      exact le_trans h0 (le_max_right _ _)
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at h1
    exact le_trans h1 (Nat.mul_le_mul_left coL (Nat.pow_le_pow_left (by omega) doL))
  -- Step 4: Message-selector circuit family `Csel lam pk r b`.
  obtain ⟨s', Csel, hs'_pt, hs'_ge, hCsel_sz, hCsel_eval, hCsel_pt⟩ :=
    exists_selectMsgCircuit hevalDet hm_pt hBpref_pt
  have hs'_pb : PolynomiallyBounded s' := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hs'_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  have hs'_pos (lam : ℕ) : 1 ≤ s' lam := by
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
    exact le_trans h1 (hs'_ge lam)
  -- Step 5: Construct single-bit `(gen1, enc1, dec1 : ClassicalQPT)` and upgrade via
  -- `QCCCPKE.ofSingleBit`.
  let gen1 : ClassicalQPT :=
    { width := fun n => O'.obfWidth n (m n) (s n)
      program := fun x => do
        let k ← ProbOracleComp.sample (BitString.sampleList (m x.length))
        let pkObf ← shiftProgram 0 (O'.obfWidth x.length (m x.length) (s x.length))
          (O'.obfProgram (x.length, ⟨k.length, pointCircuit k (s x.length)⟩))
        pure (encPair encBits encBits (encPair encUnary encBits (x.length, pkObf), k))
      polyTime_width :=
        O'.polyTime_obfWidth.comp
          (((ComputableInPolyTime.id' (encIn := encUnary)).prod hm_pt).prod hs_pt)
      oraclePPT := by
        have hlam := ComputableInPolyTime.length_bits
        have h1 : IsOraclePPTOn (Operation := DeviceOp) encBits encBits
            (fun x => ProbOracleComp.sample (BitString.sampleList (m x.length))) :=
          ((hm_pt.comp hlam).sampleList).isOraclePPTOn
        let e1 := encPair encBits encBits
        have hx1 := ComputableInPolyTime.fst encBits encBits
        have hk1 := ComputableInPolyTime.snd encBits encBits
        have hlam1 := hlam.comp hx1
        have hcirc1 := hcircP_pt.comp (hlam1.prod hk1)
        have hw1 := O'.polyTime_obfWidth.comp
          ((hlam1.prod (hm_pt.comp hlam1)).prod (hs_pt.comp hlam1))
        have h2 : IsOraclePPTOn (Operation := DeviceOp) e1 encBits
            (fun p : List Bool × List Bool =>
              shiftProgram 0 (O'.obfWidth p.1.length (m p.1.length) (s p.1.length))
                (O'.obfProgram (p.1.length, ⟨p.2.length, pointCircuit p.2 (s p.1.length)⟩))) :=
          isOraclePPTOn_shiftProgram O'.obfOraclePPT (hlam1.prod hcirc1) (.const 0) hw1
        have hpost : ComputableInPolyTime
            (fun q : (List Bool × List Bool) × List Bool =>
              encPair encBits encBits (encPair encUnary encBits (q.1.1.length, q.2), q.1.2))
            (encPair e1 encBits) encBits := by
          have hp := ComputableInPolyTime.fst e1 encBits
          have hpkObf := ComputableInPolyTime.snd e1 encBits
          have hlam2 := hlam.comp (hx1.comp hp)
          have hk2 := hk1.comp hp
          exact ComputableInPolyTime.encoding_comp
            ((ComputableInPolyTime.encoding_comp (hlam2.prod hpkObf)).prod hk2)
        exact h1.bind_with (h2.bind_with hpost.isOraclePPTOn) }
  have hgen1_eval (lam : ℕ) :
      gen1.eval (encUnary lam) =
        (PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
          (O'.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).map fun pkObf =>
            encPair encBits encBits (encPair encUnary encBits (lam, pkObf), List.ofFn k) := by
    rw [ClassicalQPT.eval_eq]
    have hlen : (encUnary lam).length = lam := by simp [encUnary_apply]
    dsimp only [gen1]
    rw [hlen, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      BitString.eval_sampleList, BitString.uniformList, PMF.map_bind, PMF.bind_map, PMF.bind_map]
    congr 1; funext k
    dsimp only [Function.comp_apply]
    have hbeq : (⟨(List.ofFn k).length, pointCircuit (List.ofFn k) (s lam)⟩ : BoolCircuit) =
        ⟨m lam, pointCircuitBit k (s lam)⟩ := (boolCircuit_pointCircuitBit k (s lam)).symm
    have hsz : (pointCircuitBit k (s lam)).size = s lam := size_pointCircuitBit k (hs_ge lam)
    rw [hbeq, ProbOracleComp.runWith_bind, PMF.map_bind]
    simp only [ProbOracleComp.runWith_pure, pmf_map_pure]
    have hrew : (fun p : List Bool × DeviceState (O'.obfWidth lam (m lam) (s lam)) Unit Unit =>
          PMF.pure (encPair encBits encBits (encPair encUnary encBits (lam, p.1), List.ofFn k))) =
        PMF.pure ∘ (fun pkObf =>
          encPair encBits encBits (encPair encUnary encBits (lam, pkObf), List.ofFn k)) ∘
          Prod.fst := rfl
    rw [hrew, PMF.bind_pure_comp, ← PMF.map_comp,
      runWith_shiftProgram_zeroDevice (off := 0) (by omega), ClassicalEncObf.obfEval_eq]
    have hcongr_w : ∀ {w₁ w₂ : ℕ} (_ : w₁ = w₂) (P : WordOracleComp DeviceOp (List Bool)),
        (ProbOracleComp.runWith (qHandler w₁) P (zeroDevice w₁)).map Prod.fst =
        (ProbOracleComp.runWith (qHandler w₂) P (zeroDevice w₂)).map Prod.fst := by
      rintro _ _ rfl _; rfl
    congr 1; exact hcongr_w (by rw [hsz]) _
  -- Encryption `enc1`: decodes `(lam, pkObf)` from `pk`, samples `r ← {0,1}^{rLen lam}`,
  -- outputs `O'.obf(1^lam, Csel lam pkObf r b)`.
  let decPk : Decoder (encPair encUnary encBits) := Decoder.unary.pair Decoder.bits
  have hwObf'_pt : ComputableInPolyTime (fun lam => O'.obfWidth lam (m lam) (s' lam))
      encUnary encUnary :=
    O'.polyTime_obfWidth.comp
      (((ComputableInPolyTime.id' (encIn := encUnary)).prod hm_pt).prod hs'_pt)
  obtain ⟨cwe, dwe, hpbWe⟩ := exists_poly_bound hwObf'_pt
  let enc1 : ClassicalQPT :=
    { width := fun n => cwe * (n + 1) ^ dwe
      program := fun x =>
        let pk := unframe x
        let b := (dropFrame x).headD false
        let lam := (decPk.decode pk).1
        let pkObf := (decPk.decode pk).2
        do
          let r ← ProbOracleComp.sample (BitString.sampleList (rLen lam))
          shiftProgram 0 (O'.obfWidth lam (m lam) (s' lam))
            (O'.obfProgram (lam, ⟨m lam, Csel lam pkObf r b⟩))
      polyTime_width :=
        (ComputableInPolyTime.const cwe).unary_mul'
          ((ComputableInPolyTime.unary_pow dwe).comp
            ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))
      oraclePPT := by
        have hpk := ComputableInPolyTime.unframe
        have hb := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
          ComputableInPolyTime.dropFrame
        have hdec := decPk.computableInPolyTime.comp hpk
        have hlam := (ComputableInPolyTime.fst encUnary encBits).comp hdec
        have hpkObf := (ComputableInPolyTime.snd encUnary encBits).comp hdec
        have h1 : IsOraclePPTOn (Operation := DeviceOp) encBits encBits
            (fun x =>
              ProbOracleComp.sample (BitString.sampleList (rLen (decPk.decode (unframe x)).1))) :=
          ((hrLen_pt.comp hlam).sampleList).isOraclePPTOn
        let e1 := encPair encBits encBits
        have hx1 := ComputableInPolyTime.fst encBits encBits
        have hr1 := ComputableInPolyTime.snd encBits encBits
        have hlam1 := hlam.comp hx1
        have hpkObf1 := hpkObf.comp hx1
        have hb1 := hb.comp hx1
        have hcirc1 := hCsel_pt.comp ((hlam1.prod (hpkObf1.prod hr1)).prod hb1)
        have h2 : IsOraclePPTOn (Operation := DeviceOp) e1 encBits
            (fun p : List Bool × List Bool =>
              let pk := unframe p.1
              let b := (dropFrame p.1).headD false
              let lam := (decPk.decode pk).1
              let pkObf := (decPk.decode pk).2
              shiftProgram 0 (O'.obfWidth lam (m lam) (s' lam))
                (O'.obfProgram (lam, ⟨m lam, Csel lam pkObf p.2 b⟩))) :=
          isOraclePPTOn_shiftProgram O'.obfOraclePPT (hlam1.prod hcirc1) (.const 0)
            (hwObf'_pt.comp hlam1)
        exact h1.bind_with h2 }
  have henc1_eval (lam : ℕ) (pkObf : List Bool) (b : Bool) :
      enc1.eval (encPair encBits encBits (encPair encUnary encBits (lam, pkObf), [b])) =
        (BitString.uniformList (rLen lam)).bind fun r =>
          O'.obfEval lam ⟨m lam, Csel lam pkObf r b⟩ := by
    rw [ClassicalQPT.eval_eq]
    set x := encPair encBits encBits (encPair encUnary encBits (lam, pkObf), [b])
    have hlam_le : lam ≤ x.length := by
      have h1 : x.length = 2 * (2 * lam + 1 + pkObf.length) + 1 + 1 := by
        simp [x, encUnary_apply, encBits_apply]
      omega
    have hw_le : O'.obfWidth lam (m lam) (s' lam) ≤ cwe * (x.length + 1) ^ dwe := by
      have h1 := hpbWe lam; rw [encUnary_apply, List.length_replicate] at h1
      exact h1.trans (Nat.mul_le_mul_left cwe (Nat.pow_le_pow_left (by omega) dwe))
    have h0w : 0 + O'.obfWidth lam (m lam) (s' lam) ≤ cwe * (x.length + 1) ^ dwe := by
      simpa using hw_le
    dsimp only [enc1]
    rw [unframe_encPair_encBits, dropFrame_encPair_encBits, decPk.decode_enc, List.headD_cons,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      PMF.bind_map, PMF.map_bind]
    congr 1; funext r
    dsimp only [Function.comp_apply]
    rw [runWith_shiftProgram_zeroDevice h0w, ClassicalEncObf.obfEval_eq]
    have hsz : (Csel lam pkObf r b).size = s' lam := hCsel_sz lam pkObf r b
    have hcongr_w : ∀ {w₁ w₂ : ℕ} (_ : w₁ = w₂) (P : WordOracleComp DeviceOp (List Bool)),
        (ProbOracleComp.runWith (qHandler w₁) P (zeroDevice w₁)).map Prod.fst =
        (ProbOracleComp.runWith (qHandler w₂) P (zeroDevice w₂)).map Prod.fst := by
      rintro _ _ rfl _; rfl
    exact hcongr_w (by rw [hsz]) _
  -- Decryption `dec1`: swaps `(sk, ct) ↦ (ct, sk)` and evaluates `O'.eval`.
  let dec1 : ClassicalQPT := O'.eval.bindProb
    (fun raw => pure (encPair encBits encBits (dropFrame raw, unframe raw)))
    ((ComputableInPolyTime.encoding_comp
      (ComputableInPolyTime.dropFrame.prod ComputableInPolyTime.unframe)).isPPTOn)
  have hdec1_evalBit (sk ct : List Bool) :
      dec1.evalBit (encPair encBits encBits (sk, ct)) = O'.evalBit ct sk := by
    rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindProb, dropFrame_encPair_encBits,
      unframe_encPair_encBits, ProbComp.eval_pure, PMF.pure_bind, ← ClassicalQPT.evalBit_eq,
      ← ClassicalEncObf.evalBit_eq]
  -- Step 6: Single-bit correctness (`hcorr`).
  have hcorr : ∀ b : Bool, Negligible fun lam =>
      (((gen1.eval (encUnary lam)).bind fun pksk =>
        (enc1.eval (encPair encBits encBits (unframe pksk, [b]))).bind fun ct =>
          (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
            decide (b' ≠ b)) true).toNNReal := by
    intro b
    -- Worst-case `k1 lam` for fixed-randomness failure on `pointCircuitBit`.
    let failP (lam : ℕ) (k : BitString (m lam)) : ℝ :=
      (((O'.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).bind fun obfC =>
        (BitString.uniformList (rLen lam)).map fun r => (obfC, r)).toOuterMeasure
        { p | ∃ x : BitString (m lam),
          evalDet ((p.1, p.2), List.ofFn x) ≠
            (pointCircuitBit k (s lam)).eval Boolean.interpretation x 0 }).toReal
    have hex_k1 (lam : ℕ) : ∃ k1 : BitString (m lam), ∀ k, failP lam k ≤ failP lam k1 :=
      Finset.exists_max_image Finset.univ (failP lam) Finset.univ_nonempty |>
        fun ⟨k1, _, hk1⟩ => ⟨k1, fun k => hk1 k (Finset.mem_univ k)⟩
    let k1 (lam : ℕ) : BitString (m lam) := (hex_k1 lam).choose
    have hk1_max (lam : ℕ) (k : BitString (m lam)) : failP lam k ≤ failP lam (k1 lam) :=
      (hex_k1 lam).choose_spec k
    have hfailP_negl : Negligible fun lam => Real.toNNReal (failP lam (k1 lam)) := by
      have hsim := hsimul m (fun lam => pointCircuitBit (k1 lam) (s lam)) hm_pb
        (by simpa only [fun lam => size_pointCircuitBit (k1 lam) (hs_ge lam)] using hs_pb)
        rLen (fun lam pkObf hpk x => by
          have hle := hlen_obfP lam (k1 lam) pkObf hpk
          have hlen_pair : (encPair encBits encBits (pkObf, List.ofFn x)).length =
              2 * pkObf.length + 1 + m lam := by simp [encBits_apply]
          rw [hlen_pair]
          exact Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR))
      refine hsim.congr fun lam => ?_
      exact (NNReal.coe_injective (by
        dsimp only [failP]; rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]; rfl)).symm
    -- Worst-case good triple `(k_w lam, pk_w lam, r_w lam)` for `O'.evalBit` on `Csel`.
    let goodTriples (lam : ℕ) : Finset (BitString (m lam) × List Bool × List Bool) :=
      (Finset.univ ×ˢ (finsetBitsLe (obfB lam) ×ˢ finsetBitsEq (rLen lam))).filter fun t =>
        evalDet ((t.2.1, t.2.2), List.ofFn t.1) = true
    let errSel (lam : ℕ) (t : BitString (m lam) × List Bool × List Bool) : ℝ :=
      (((O'.obfEval lam ⟨m lam, Csel lam t.2.1 t.2.2 b⟩).bind fun ct =>
        (O'.evalBit ct (List.ofFn t.1)).map fun b' => decide (b' ≠ b)) true).toReal
    let worstT (lam : ℕ) : BitString (m lam) × List Bool × List Bool :=
      if hne : (goodTriples lam).Nonempty then
        (Finset.exists_max_image (goodTriples lam) (errSel lam) hne).choose
      else (fun _ => false, [], [])
    have hworst_le (lam : ℕ) (t : BitString (m lam) × List Bool × List Bool)
        (ht : t ∈ goodTriples lam) :
        errSel lam t ≤ errSel lam (worstT lam) ∧ worstT lam ∈ goodTriples lam := by
      have hne : (goodTriples lam).Nonempty := ⟨t, ht⟩
      dsimp only [worstT]; rw [dite_eq_left hne]
      have hspec := (Finset.exists_max_image (goodTriples lam) (errSel lam) hne).choose_spec
      exact ⟨hspec.2 t ht, hspec.1⟩
    have herrSel_negl : Negligible fun lam =>
        Real.toNNReal (if (goodTriples lam).Nonempty then errSel lam (worstT lam) else 0) := by
      rw [negligible_iff_coe]
      intro deg
      let pBig : Polynomial ℕ := Polynomial.C 4 * (Polynomial.X + Polynomial.C 1) ^ (deg + 1)
      obtain ⟨N, hN⟩ := single_eval_err_le_of_isCorrect hO'.1 m
        (fun lam => Csel lam (worstT lam).2.1 (worstT lam).2.2 b) hm_pb
        (by simpa only [fun lam => hCsel_sz lam (worstT lam).2.1 (worstT lam).2.2 b] using hs'_pb)
        pBig
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        (Filter.Eventually.of_forall fun _ => by positivity) ?_
      rw [Filter.eventually_atTop]
      refine ⟨max 1 N, fun lam hlam => ?_⟩
      have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
      have hlamN : N ≤ lam := le_trans (le_max_right _ _) hlam
      have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (show 0 < lam by omega)
      dsimp only [Function.comp_apply]
      by_cases hne : (goodTriples lam).Nonempty
      · rw [ite_eq_left hne]
        obtain ⟨_, hmem⟩ := hworst_le lam hne.choose hne.choose_spec
        simp only [goodTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          mem_finsetBitsLe, mem_finsetBitsEq, true_and] at hmem
        have hpref : (encPair encBits encBits ((worstT lam).2.1, (worstT lam).2.2)).length ≤
            Bpref lam := by
          simp only [length_encPair, encBits_apply, Bpref]; omega
        have hev : (Csel lam (worstT lam).2.1 (worstT lam).2.2 b).eval Boolean.interpretation
            (worstT lam).1 0 = b := by
          rw [hCsel_eval lam _ _ b _ hpref, hmem.2, Bool.and_true]
        have hbd := hN lam hlamN (worstT lam).1
        rw [hev] at hbd
        rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
        have hdiv : 2 / (((pBig.eval lam : ℕ) : ℝ) + 1) ≤ 1 / ((lam : ℝ) ^ (deg + 1)) := by
          have hpv : pBig.eval lam = 4 * (lam + 1) ^ (deg + 1) := by
            simp [pBig, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
              Polynomial.eval_X]
          have hpow : (lam : ℝ) ^ (deg + 1) ≤ ((lam + 1 : ℕ) : ℝ) ^ (deg + 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, hpv]
          have hcast : (((4 * (lam + 1) ^ (deg + 1) : ℕ) : ℝ) + 1) =
              4 * ((lam + 1 : ℕ) : ℝ) ^ (deg + 1) + 1 := by push_cast; ring
          rw [hcast]
          nlinarith [pow_nonneg hlam_pos.le (deg + 1)]
        calc (lam : ℝ) ^ deg * errSel lam (worstT lam)
            ≤ (lam : ℝ) ^ deg * (1 / ((lam : ℝ) ^ (deg + 1))) :=
              mul_le_mul_of_nonneg_left (hbd.trans hdiv) (by positivity)
          _ = (lam : ℝ)⁻¹ := by rw [pow_succ]; field_simp
      · rw [ite_eq_right hne, Real.toNNReal_zero, NNReal.coe_zero, mul_zero]; positivity
    -- Combine `failP` and `errSel` by `bind_err_le_bad_add_good`.
    refine negligible_of_le (hfailP_negl.add herrSel_negl) fun lam => ?_
    dsimp only [Pi.add_apply]
    have htoR : ∀ a : ENNReal, (a.toNNReal : ℝ) = a.toReal := fun _ => rfl
    rw [← NNReal.coe_le_coe, NNReal.coe_add, htoR, Real.coe_toNNReal _ ENNReal.toReal_nonneg,
      Real.coe_toNNReal _ (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])]
    have hper_k (k : BitString (m lam)) :
        (((O'.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).bind fun pkObf =>
          (BitString.uniformList (rLen lam)).bind fun r =>
            (O'.obfEval lam ⟨m lam, Csel lam pkObf r b⟩).bind fun ct =>
              (O'.evalBit ct (List.ofFn k)).map fun b' => decide (b' ≠ b)) true).toReal ≤
        failP lam (k1 lam) + (if (goodTriples lam).Nonempty then errSel lam (worstT lam) else 0)
        := by
      let μ := (O'.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).bind fun pkObf =>
        (BitString.uniformList (rLen lam)).map fun r => (pkObf, r)
      let G : Set (List Bool × List Bool) :=
        { pr | pr.1.length ≤ obfB lam ∧ pr.2.length = rLen lam ∧
          evalDet (pr, List.ofFn k) = true }
      have hrew :
          ((O'.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).bind fun pkObf =>
            (BitString.uniformList (rLen lam)).bind fun r =>
              (O'.obfEval lam ⟨m lam, Csel lam pkObf r b⟩).bind fun ct =>
                (O'.evalBit ct (List.ofFn k)).map fun b' => decide (b' ≠ b)) =
          μ.bind fun pr =>
            (O'.obfEval lam ⟨m lam, Csel lam pr.1 pr.2 b⟩).bind fun ct =>
              (O'.evalBit ct (List.ofFn k)).map fun b' => decide (b' ≠ b) := by
        dsimp only [μ]; rw [PMF.bind_bind]
        congr 1; funext pkObf; rw [PMF.bind_map]; rfl
      rw [hrew]
      have hgood_bd : ∀ pr ∈ G,
          (((O'.obfEval lam ⟨m lam, Csel lam pr.1 pr.2 b⟩).bind fun ct =>
            (O'.evalBit ct (List.ofFn k)).map fun b' => decide (b' ≠ b)) true).toReal ≤
          (if (goodTriples lam).Nonempty then errSel lam (worstT lam) else 0) := by
        intro pr hpr
        have hmem : (k, pr.1, pr.2) ∈ goodTriples lam := by
          simp only [goodTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            mem_finsetBitsLe, mem_finsetBitsEq, true_and]
          exact ⟨⟨hpr.1, hpr.2.1⟩, hpr.2.2⟩
        have hne : (goodTriples lam).Nonempty := ⟨(k, pr.1, pr.2), hmem⟩
        rw [ite_eq_left hne]
        exact (hworst_le lam (k, pr.1, pr.2) hmem).1
      have hbad_le : (μ.toOuterMeasure Gᶜ).toReal ≤ failP lam k := by
        let Bad : Set (List Bool × List Bool) :=
          { p | ∃ x : BitString (m lam),
            evalDet ((p.1, p.2), List.ofFn x) ≠
              (pointCircuitBit k (s lam)).eval Boolean.interpretation x 0 }
        have hsub : μ.toOuterMeasure Gᶜ ≤ μ.toOuterMeasure Bad := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
          refine tsum_le_tsum fun pr => ?_
          by_cases hsupp : pr ∈ μ.support
          · dsimp only [μ] at hsupp
            rw [PMF.mem_support_bind_iff] at hsupp
            obtain ⟨pkObf, hpk, hmr⟩ := hsupp
            rw [PMF.mem_support_map_iff] at hmr
            obtain ⟨r, hr, hpr⟩ := hmr
            subst hpr
            have hpk_le := hlen_obfP lam k pkObf hpk
            have hr_len := BitString.length_of_mem_support_uniformList hr
            by_cases hgd : evalDet ((pkObf, r), List.ofFn k) = true
            · have hmemG : (pkObf, r) ∈ G := ⟨hpk_le, hr_len, hgd⟩
              simp [Set.indicator, hmemG]
            · have hmemB : (pkObf, r) ∈ Bad :=
                ⟨k, by rw [eval_pointCircuitBit]; simp [hgd]⟩
              by_cases hG : (pkObf, r) ∈ G <;> simp [Set.indicator, hmemB, hG]
          · have h0 : μ pr = 0 := (PMF.apply_eq_zero_iff μ pr).mpr hsupp
            by_cases h1 : pr ∈ Gᶜ <;> by_cases h2 : pr ∈ Bad <;> simp [Set.indicator, h1, h2, h0]
        exact ENNReal.toReal_mono
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one μ Bad)) hsub
      exact (bind_err_le_bad_add_good μ _ G
        (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hgood_bd).trans
        (add_le_add (hbad_le.trans (hk1_max lam k)) le_rfl)
    -- Average `hper_k` over uniform `k`.
    have hall :
        (((gen1.eval (encUnary lam)).bind fun pksk =>
          (enc1.eval (encPair encBits encBits (unframe pksk, [b]))).bind fun ct =>
            (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
              decide (b' ≠ b)) true) ≤
        ENNReal.ofReal (failP lam (k1 lam) +
          (if (goodTriples lam).Nonempty then errSel lam (worstT lam) else 0)) := by
      rw [hgen1_eval lam, PMF.bind_bind, PMF.bind_apply]
      calc ∑' k, PMF.uniformOfFintype (BitString (m lam)) k * _
          ≤ ∑' k, PMF.uniformOfFintype (BitString (m lam)) k *
              ENNReal.ofReal (failP lam (k1 lam) +
                (if (goodTriples lam).Nonempty then errSel lam (worstT lam) else 0)) := by
            refine tsum_le_tsum fun k => mul_le_mul_of_nonneg_left ?_ zero_le
            rw [PMF.bind_map]
            have hstep :
                ((O'.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).bind fun pkObf =>
                  (enc1.eval (encPair encBits encBits (unframe (encPair encBits encBits
                    (encPair encUnary encBits (lam, pkObf), List.ofFn k)), [b]))).bind fun ct =>
                    (dec1.evalBit (encPair encBits encBits (dropFrame (encPair encBits encBits
                      (encPair encUnary encBits (lam, pkObf), List.ofFn k)), ct))).map fun b' =>
                        decide (b' ≠ b)) =
                ((O'.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).bind fun pkObf =>
                  (BitString.uniformList (rLen lam)).bind fun r =>
                    (O'.obfEval lam ⟨m lam, Csel lam pkObf r b⟩).bind fun ct =>
                      (O'.evalBit ct (List.ofFn k)).map fun b' => decide (b' ≠ b)) := by
              congr 1; funext pkObf
              rw [unframe_encPair_encBits, dropFrame_encPair_encBits, henc1_eval lam pkObf b,
                PMF.bind_bind]
              congr 1; funext r; congr 1; funext ct
              rw [hdec1_evalBit]
            dsimp only [Function.comp_def]
            rw [hstep, ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _)
              (add_nonneg ENNReal.toReal_nonneg (by
                split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]))]
            exact hper_k k
        _ = ENNReal.ofReal _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact ENNReal.toReal_le_of_le_ofReal
      (add_nonneg ENNReal.toReal_nonneg (by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])) hall
  -- Step 7: Single-bit IND-CPA (`hind`) via the 3 hybrids `H_{1,b} ≈ H_{2,b} ≈ H_3`.
  have hind : ∀ D : ClassicalQPT, Negligible fun lam =>
      Real.toNNReal
        |(((gen1.eval (encUnary lam)).bind fun pksk =>
            (enc1.eval (encPair encBits encBits (unframe pksk, [true]))).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (unframe pksk, ct)))) true).toReal -
         (((gen1.eval (encUnary lam)).bind fun pksk =>
            (enc1.eval (encPair encBits encBits (unframe pksk, [false]))).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (unframe pksk, ct)))) true).toReal| := by
    intro D
    -- Hybrid 1 -> Hybrid 2 (for each `b : Bool`): reduction to `thm_main_classical` with `ℓ = 1`.
    have h12 (b : Bool) : Negligible fun lam =>
        Real.toNNReal
          |(((gen1.eval (encUnary lam)).bind fun pksk =>
              (enc1.eval (encPair encBits encBits (unframe pksk, [b]))).bind fun ct =>
                D.evalBit (encPair encUnary (encPair encBits encBits)
                  (lam, (unframe pksk, ct)))) true).toReal -
           (((O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).bind fun pkObf =>
              (enc1.eval (encPair encBits encBits
                (encPair encUnary encBits (lam, pkObf), [b]))).bind fun ct =>
                D.evalBit (encPair encUnary (encPair encBits encBits)
                  (lam, (encPair encUnary encBits (lam, pkObf), ct)))) true).toReal| := by
      let decIn : Decoder (encPair encUnary (encList encBits)) :=
        Decoder.unary.pair (Decoder.list Decoder.bits)
      obtain ⟨ceO, deO, hlenE⟩ := enc1.exists_output_length_bound
      obtain ⟨cwE, dwE, hpbE⟩ := exists_poly_bound enc1.polyTime_width
      obtain ⟨cwD, dwD, hpbD⟩ := exists_poly_bound D.polyTime_width
      let encInLen (L : ℕ) : ℕ := 2 * (3 * L + 1) + 2
      let ctLenB (L : ℕ) : ℕ := ceO * (encInLen L + 1) ^ deO
      let dInLen (L : ℕ) : ℕ := 2 * L + 1 + (2 * (3 * L + 1) + 1 + ctLenB L)
      let W (L : ℕ) : ℕ := max (cwE * (encInLen L + 1) ^ dwE) (cwD * (dInLen L + 1) ^ dwD)
      have hW_pt : ComputableInPolyTime W encUnary encUnary := by
        have hL := ComputableInPolyTime.id' (encIn := encUnary)
        have h3L := ((ComputableInPolyTime.const 3).unary_mul' hL).unary_add' (.const 1)
        have heIn := ((ComputableInPolyTime.const 2).unary_mul' h3L).unary_add' (.const 2)
        have hctB := (ComputableInPolyTime.const ceO).unary_mul'
          ((ComputableInPolyTime.unary_pow deO).comp (heIn.unary_add' (.const 1)))
        have h2L := ((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)
        have hdIn := h2L.unary_add'
          ((((ComputableInPolyTime.const 2).unary_mul' h3L).unary_add' (.const 1)).unary_add' hctB)
        exact ComputableInPolyTime.unary_max.comp
          (((ComputableInPolyTime.const cwE).unary_mul'
              ((ComputableInPolyTime.unary_pow dwE).comp (heIn.unary_add' (.const 1)))).prod
            ((ComputableInPolyTime.const cwD).unary_mul'
              ((ComputableInPolyTime.unary_pow dwD).comp (hdIn.unary_add' (.const 1)))))
      let B1 : ClassicalQPT :=
        { width := W
          program := fun raw =>
            let lam := (decIn.decode raw).1
            let pkObf := ((decIn.decode raw).2).headD []
            let pk := encPair encUnary encBits (lam, pkObf)
            let inpE := encPair encBits encBits (pk, [b])
            do
              let ct ← shiftProgram 0 (enc1.width inpE.length) (enc1.program inpE)
              let _ ← resetRange 0 (W raw.length)
              let inpD := encPair encUnary encBits (lam, encPair encBits encBits (pk, ct))
              shiftProgram 0 (D.width inpD.length) (D.program inpD)
          polyTime_width := hW_pt
          oraclePPT := by
            have hd := decIn.computableInPolyTime
            have hlam := (ComputableInPolyTime.fst encUnary (encList encBits)).comp hd
            have hlist := (ComputableInPolyTime.snd encUnary (encList encBits)).comp hd
            have hpkObf := (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits)
              []).comp hlist
            have hpk := ComputableInPolyTime.encoding_comp (hlam.prod hpkObf)
            have hinpE := ComputableInPolyTime.encoding_comp
              (hpk.prod (ComputableInPolyTime.const (encOut := encBits) [b]))
            have h1 := isOraclePPTOn_shiftProgram enc1.oraclePPT hinpE (.const 0)
              (enc1.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinpE))
            let e1 := encPair encBits encBits
            have hraw1 := ComputableInPolyTime.fst encBits encBits
            have hct1 := ComputableInPolyTime.snd encBits encBits
            have h2 : IsOraclePPTOn (Operation := DeviceOp) e1 encUnit
                (fun p : List Bool × List Bool => resetRange 0 (W p.1.length)) :=
              isOraclePPTOn_resetRange (.const 0)
                (hW_pt.comp (ComputableInPolyTime.length_bits.comp hraw1))
            have hp2 := ComputableInPolyTime.fst e1 encUnit
            have hraw2 := hraw1.comp hp2
            have hct2 := hct1.comp hp2
            have hinpD := ComputableInPolyTime.encoding_comp
              ((hlam.comp hraw2).prod (ComputableInPolyTime.encoding_comp
                ((hpk.comp hraw2).prod hct2)))
            have h3 := isOraclePPTOn_shiftProgram D.oraclePPT hinpD (.const 0)
              (D.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinpD))
            exact h1.bind_with (h2.bind_with h3) }
      have hB1_eval (lam : ℕ) (pkObf : List Bool) :
          B1.evalBit (encPair encUnary (encList encBits) (lam, [pkObf])) =
            (enc1.eval (encPair encBits encBits
              (encPair encUnary encBits (lam, pkObf), [b]))).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (encPair encUnary encBits (lam, pkObf), ct))) := by
        rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_eq]
        set raw := encPair encUnary (encList encBits) (lam, [pkObf])
        set pk := encPair encUnary encBits (lam, pkObf)
        set inpE := encPair encBits encBits (pk, [b])
        have hlen_raw : lam ≤ raw.length ∧ pkObf.length ≤ raw.length := by
          have h1 : raw.length = 2 * lam + 1 + (2 * pkObf.length + 1) := by
            simp [raw, encUnary_apply, encList_cons, encList_nil, length_frame, encBits_apply]
          omega
        have hpk_le : pk.length ≤ 3 * raw.length + 1 := by
          simp only [pk, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
          omega
        have hinpE_le : inpE.length ≤ encInLen raw.length := by
          simp only [inpE, length_encPair, encBits_apply, List.length_singleton, encInLen]; omega
        have hwE : enc1.width inpE.length ≤ W raw.length := by
          have h1 := hpbE inpE.length; rw [encUnary_apply, List.length_replicate] at h1
          exact le_trans (h1.trans (Nat.mul_le_mul_left cwE (Nat.pow_le_pow_left (by omega) dwE)))
            (le_max_left _ _)
        dsimp only [B1]
        rw [decIn.decode_enc, List.headD_cons, ProbOracleComp.runWith_bind, PMF.map_bind,
          PMF.map_bind]
        have hstep_run :
            (ProbOracleComp.runWith (qHandler (W raw.length))
              (shiftProgram 0 (enc1.width inpE.length) (enc1.program inpE))
              (zeroDevice (W raw.length))).bind (fun p =>
                ((ProbOracleComp.runWith (qHandler (W raw.length))
                  (do
                    let _ ← resetRange 0 (W raw.length)
                    let inpD := encPair encUnary encBits (lam, encPair encBits encBits (pk, p.1))
                    shiftProgram 0 (D.width inpD.length) (D.program inpD)) p.2).map Prod.fst).map
                    fun w => w.headD false) =
            ((ProbOracleComp.runWith (qHandler (W raw.length))
              (shiftProgram 0 (enc1.width inpE.length) (enc1.program inpE))
              (zeroDevice (W raw.length))).map Prod.fst).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits) (lam, (pk, ct))) := by
          rw [PMF.bind_map]
          refine pmf_bind_congr_support _ _ _ fun ⟨ct, s1⟩ hmem => ?_
          have hct : ct ∈ (enc1.eval inpE).support := by
            rw [ClassicalQPT.eval_eq,
              ← runWith_shiftProgram_zeroDevice (off := 0) (by simpa using hwE)]
            exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(ct, s1), hmem, rfl⟩
          have hct_le : ct.length ≤ ctLenB raw.length := by
            have h1 := hlenE inpE ct hct
            exact h1.trans (Nat.mul_le_mul_left ceO (Nat.pow_le_pow_left (by omega) deO))
          have hinpD_eq : encPair encUnary encBits (lam, encPair encBits encBits (pk, ct)) =
              encPair encUnary (encPair encBits encBits) (lam, (pk, ct)) := by
            simp [encPair_apply, encBits_apply]
          set inpD := encPair encUnary (encPair encBits encBits) (lam, (pk, ct))
          have hinpD_le : inpD.length ≤ dInLen raw.length := by
            simp only [inpD, length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
              dInLen]; omega
          have hwD : D.width inpD.length ≤ W raw.length := by
            have h1 := hpbD inpD.length; rw [encUnary_apply, List.length_replicate] at h1
            exact le_trans (h1.trans (Nat.mul_le_mul_left cwD (Nat.pow_le_pow_left (by omega) dwD)))
              (le_max_right _ _)
          dsimp only [Function.comp_apply]
          rw [hinpD_eq, ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice,
            PMF.pure_bind, runWith_shiftProgram_zeroDevice (off := 0) (by simpa using hwD),
            ← ClassicalQPT.eval_eq, ← ClassicalQPT.evalBit_eq]
        rw [hstep_run, runWith_shiftProgram_zeroDevice (off := 0) (by simpa using hwE),
          ← ClassicalQPT.eval_eq]
      have hiid1 : ∀ {n : ℕ} (_ : n = 1) (μ : PMF (List Bool)) (f : List (List Bool) → PMF Bool),
          (PMF.iid μ n).bind (fun v => f (List.ofFn v)) = μ.bind fun x => f [x] := by
        rintro _ rfl μ f
        change (PMF.iid μ 1).bind (f ∘ List.ofFn) = _
        rw [← PMF.bind_map, map_ofFn_iid_eq_iidList, iidList_succ, iidList_zero]
        simp only [PMF.bind_bind, pmf_map_pure, PMF.pure_bind]
      refine (hmain (Polynomial.C 1) B1).congr fun lam => ?_
      have h1_eval : ∀ μ : PMF (List Bool),
          ((PMF.iid μ (Polynomial.eval lam (Polynomial.C 1))).bind fun v =>
            B1.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) =
          μ.bind fun x => B1.evalBit (encPair encUnary (encList encBits) (lam, [x])) :=
        fun μ => hiid1 (Polynomial.eval_C (a := 1) (x := lam)) μ
          (fun xs => B1.evalBit (encPair encUnary (encList encBits) (lam, xs)))
      simp_rw [h1_eval, hB1_eval]
      congr 2
      · rw [hgen1_eval lam, PMF.bind_bind]
        congr 4; funext k; rw [PMF.bind_map]
        congr 1; funext pkObf
        dsimp only [Function.comp_apply]
        rw [unframe_encPair_encBits]
    -- Hybrid 2 -> Hybrid 3 (for each `b : Bool`): fixed-randomness correctness + `O'.IsIOSecure`.
    have h23 (b : Bool) : Negligible fun lam =>
        Real.toNNReal
          |(((O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).bind fun pkObf =>
              (enc1.eval (encPair encBits encBits
                (encPair encUnary encBits (lam, pkObf), [b]))).bind fun ct =>
                D.evalBit (encPair encUnary (encPair encBits encBits)
                  (lam, (encPair encUnary encBits (lam, pkObf), ct)))) true).toReal -
           (((O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).bind fun pkObf =>
              (O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s' lam)⟩).bind fun ct =>
                D.evalBit (encPair encUnary (encPair encBits encBits)
                  (lam, (encPair encUnary encBits (lam, pkObf), ct)))) true).toReal| := by
      let goodPR (lam : ℕ) : Finset (List Bool × List Bool) :=
        (finsetBitsLe (obfB lam) ×ˢ finsetBitsEq (rLen lam)).filter fun pr =>
          ∀ k' : BitString (m lam), evalDet (pr, List.ofFn k') = false
      let gapPR (lam : ℕ) (pr : List Bool × List Bool) : ℝ :=
        |(((O'.obfEval lam ⟨m lam, Csel lam pr.1 pr.2 b⟩).bind fun ct =>
            D.evalBit (encPair encUnary (encPair encBits encBits)
              (lam, (encPair encUnary encBits (lam, pr.1), ct)))) true).toReal -
         (((O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s' lam)⟩).bind fun ct =>
            D.evalBit (encPair encUnary (encPair encBits encBits)
              (lam, (encPair encUnary encBits (lam, pr.1), ct)))) true).toReal|
      let worstPR (lam : ℕ) : List Bool × List Bool :=
        if hne : (goodPR lam).Nonempty then
          (Finset.exists_max_image (goodPR lam) (gapPR lam) hne).choose
        else ([], [])
      have hworst_spec (lam : ℕ) (pr : List Bool × List Bool) (hpr : pr ∈ goodPR lam) :
          gapPR lam pr ≤ gapPR lam (worstPR lam) ∧ worstPR lam ∈ goodPR lam := by
        have hne : (goodPR lam).Nonempty := ⟨pr, hpr⟩
        dsimp only [worstPR]; rw [dite_eq_left hne]
        have hs := (Finset.exists_max_image (goodPR lam) (gapPR lam) hne).choose_spec
        exact ⟨hs.2 pr hpr, hs.1⟩
      -- Circuit family `C0 lam`: equals `Csel lam (worstPR lam).1 (worstPR lam).2 b` when `goodPR`
      -- is nonempty, else `zeroCircuit (m lam) (s' lam)`. Always functionally equal to `Z_{m, s'}`!
      let C0 (lam : ℕ) : Circuit Boolean.signature (m lam) 1 :=
        if (goodPR lam).Nonempty then Csel lam (worstPR lam).1 (worstPR lam).2 b
        else zeroCircuit (m lam) (s' lam)
      let C1 (lam : ℕ) : Circuit Boolean.signature (m lam) 1 := zeroCircuit (m lam) (s' lam)
      have hC0_sz (lam : ℕ) : (C0 lam).size = s' lam := by
        dsimp only [C0]; split_ifs
        · exact hCsel_sz lam _ _ b
        · exact size_zeroCircuit (hs'_pos lam)
      have hC1_sz (lam : ℕ) : (C1 lam).size = s' lam := size_zeroCircuit (hs'_pos lam)
      have hC_equiv (lam : ℕ) (k' : BitString (m lam)) :
          (C0 lam).eval Boolean.interpretation k' 0 =
            (C1 lam).eval Boolean.interpretation k' 0 := by
        dsimp only [C0, C1]
        by_cases hne : (goodPR lam).Nonempty
        · rw [ite_eq_left hne, eval_zeroCircuit]
          obtain ⟨_, hmem⟩ := hworst_spec lam hne.choose hne.choose_spec
          simp only [goodPR, Finset.mem_filter, Finset.mem_product, mem_finsetBitsLe,
            mem_finsetBitsEq] at hmem
          have hpref : (encPair encBits encBits ((worstPR lam).1, (worstPR lam).2)).length ≤
              Bpref lam := by
            simp only [length_encPair, encBits_apply, Bpref]; omega
          rw [hCsel_eval lam _ _ b k' hpref, hmem.2 k', Bool.and_false]
        · rw [ite_eq_right hne]
      let zAdv (lam : ℕ) : List Bool := encPair encUnary encBits (lam, (worstPR lam).1)
      have hzAdv_pb : PolynomiallyBounded (fun lam => (zAdv lam).length) := by
        obtain ⟨co, do_, hco⟩ := polynomiallyBounded_iff_le.mp hobfB_pb
        rw [polynomiallyBounded_iff_le]
        refine ⟨co + 3, max do_ 1, fun lam => ?_⟩
        have hlen_pk : (worstPR lam).1.length ≤ obfB lam := by
          by_cases hne : (goodPR lam).Nonempty
          · obtain ⟨_, hmem⟩ := hworst_spec lam hne.choose hne.choose_spec
            simp only [goodPR, Finset.mem_filter, Finset.mem_product, mem_finsetBitsLe] at hmem
            exact hmem.1.1
          · dsimp only [worstPR]; rw [dite_eq_right hne]; simp
        have h1 : (worstPR lam).1.length ≤ co * (lam + 1) ^ max do_ 1 :=
          hlen_pk.trans ((hco lam).trans (Nat.mul_le_mul_left co
            (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
        have h2 : lam ≤ (lam + 1) ^ max do_ 1 :=
          le_trans (by simp : lam ≤ (lam + 1) ^ 1)
            (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
        have h3 : 1 ≤ (lam + 1) ^ max do_ 1 := one_le_pow₀ (by omega)
        have hzlen : (zAdv lam).length = 2 * lam + 1 + (worstPR lam).1.length := by
          simp [zAdv, encUnary_apply, encBits_apply]
        nlinarith
      obtain ⟨Bnu, hBnu⟩ := exists_nonUniformQPT_of_classicalQPT_advice D zAdv hzAdv_pb
      have hio_negl := hO'.2 m C0 C1 hm_pb (by simpa only [hC0_sz] using hs'_pb)
        (fun lam => by rw [hC0_sz, hC1_sz]) hC_equiv Bnu
      have hgap_negl : Negligible fun lam =>
          Real.toNNReal (if (goodPR lam).Nonempty then gapPR lam (worstPR lam) else 0) := by
        refine hio_negl.congr fun lam => ?_
        by_cases hne : (goodPR lam).Nonempty
        · simp only [hne, ↓reduceIte, C0, C1, gapPR]
          simp_rw [hBnu lam]
          rfl
        · simp only [hne, ↓reduceIte, C0, C1, sub_self, abs_zero]
      have hbadZ_negl : Negligible fun lam =>
          (((O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).bind fun obfC =>
            (BitString.uniformList (rLen lam)).map fun r => (obfC, r)).toOuterMeasure
            { p | ∃ x : BitString (m lam),
              evalDet ((p.1, p.2), List.ofFn x) ≠
                (zeroCircuit (m lam) (s lam)).eval Boolean.interpretation x 0 }).toNNReal :=
        hsimul m (fun lam => zeroCircuit (m lam) (s lam)) hm_pb
          (by simpa only [fun lam => size_zeroCircuit (hs_pos lam)] using hs_pb)
          rLen (fun lam pkObf hpk x => by
            have hle := hlen_obfZ lam pkObf hpk
            have hlen_pair : (encPair encBits encBits (pkObf, List.ofFn x)).length =
                2 * pkObf.length + 1 + m lam := by simp [encBits_apply]
            rw [hlen_pair]
            exact Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR))
      refine negligible_of_le (hbadZ_negl.add hgap_negl) fun lam => ?_
      dsimp only [Pi.add_apply]
      have htoR : ∀ a : ENNReal, (a.toNNReal : ℝ) = a.toReal := fun _ => rfl
      rw [← NNReal.coe_le_coe, NNReal.coe_add, htoR,
        Real.coe_toNNReal _ (abs_nonneg _),
        Real.coe_toNNReal _ (by split_ifs <;> [exact abs_nonneg _; exact le_rfl])]
      let μ := (O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).bind fun pkObf =>
        (BitString.uniformList (rLen lam)).map fun r => (pkObf, r)
      let G : Set (List Bool × List Bool) := { pr | pr ∈ goodPR lam }
      have hL_rew :
          ((O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).bind fun pkObf =>
            (enc1.eval (encPair encBits encBits
              (encPair encUnary encBits (lam, pkObf), [b]))).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (encPair encUnary encBits (lam, pkObf), ct)))) =
          μ.bind fun pr =>
            (O'.obfEval lam ⟨m lam, Csel lam pr.1 pr.2 b⟩).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (encPair encUnary encBits (lam, pr.1), ct))) := by
        dsimp only [μ]; rw [PMF.bind_bind]
        congr 1; funext pkObf
        rw [henc1_eval lam pkObf b, PMF.bind_bind, PMF.bind_map]; rfl
      have hR_rew :
          ((O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).bind fun pkObf =>
            (O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s' lam)⟩).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (encPair encUnary encBits (lam, pkObf), ct)))) =
          μ.bind fun pr =>
            (O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s' lam)⟩).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (encPair encUnary encBits (lam, pr.1), ct))) := by
        dsimp only [μ]; rw [PMF.bind_bind]
        congr 1; funext pkObf
        rw [PMF.bind_map]; dsimp only [Function.comp_def]; rw [PMF.bind_const]
      rw [hL_rew, hR_rew]
      have hgood_bd : ∀ pr ∈ G,
          gapPR lam pr ≤ (if (goodPR lam).Nonempty then gapPR lam (worstPR lam) else 0) := by
        intro pr hpr
        have hne : (goodPR lam).Nonempty := ⟨pr, hpr⟩
        rw [ite_eq_left hne]
        exact (hworst_spec lam pr hpr).1
      have hbad_le : (μ.toOuterMeasure Gᶜ).toReal ≤
          (μ.toOuterMeasure { p | ∃ x : BitString (m lam),
            evalDet ((p.1, p.2), List.ofFn x) ≠
              (zeroCircuit (m lam) (s lam)).eval Boolean.interpretation x 0 }).toReal := by
        let Bad : Set (List Bool × List Bool) :=
          { p | ∃ x : BitString (m lam),
            evalDet ((p.1, p.2), List.ofFn x) ≠
              (zeroCircuit (m lam) (s lam)).eval Boolean.interpretation x 0 }
        have hsub : μ.toOuterMeasure Gᶜ ≤ μ.toOuterMeasure Bad := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
          refine tsum_le_tsum fun pr => ?_
          by_cases hsupp : pr ∈ μ.support
          · dsimp only [μ] at hsupp
            rw [PMF.mem_support_bind_iff] at hsupp
            obtain ⟨pkObf, hpk, hmr⟩ := hsupp
            rw [PMF.mem_support_map_iff] at hmr
            obtain ⟨r, hr, hpr⟩ := hmr
            subst hpr
            have hpk_le := hlen_obfZ lam pkObf hpk
            have hr_len := BitString.length_of_mem_support_uniformList hr
            by_cases hall : ∀ k' : BitString (m lam), evalDet ((pkObf, r), List.ofFn k') = false
            · have hmemG : (pkObf, r) ∈ G := by
                simp only [G, Set.mem_ofPred_eq, goodPR, Finset.mem_filter, Finset.mem_product,
                  mem_finsetBitsLe, mem_finsetBitsEq]
                exact ⟨⟨hpk_le, hr_len⟩, hall⟩
              simp [Set.indicator, hmemG]
            · push Not at hall
              obtain ⟨k', hk'⟩ := hall
              have hmemB : (pkObf, r) ∈ Bad :=
                ⟨k', by rw [eval_zeroCircuit]; exact hk'⟩
              by_cases hG : (pkObf, r) ∈ G <;> simp [Set.indicator, hmemB, hG]
          · have h0 : μ pr = 0 := (PMF.apply_eq_zero_iff μ pr).mpr hsupp
            by_cases h1 : pr ∈ Gᶜ <;> by_cases h2 : pr ∈ Bad <;> simp [Set.indicator, h1, h2, h0]
        exact ENNReal.toReal_mono
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one μ Bad)) hsub
      exact (abs_bind_sub_le_bad_add_good μ _ _ G
        (by split_ifs <;> [exact abs_nonneg _; exact le_rfl]) hgood_bd).trans
        (add_le_add hbad_le le_rfl)
    -- Combine `H_{1,true} ≈ H_{2,true} ≈ H_3 ≈ H_{2,false} ≈ H_{1,false}` by triangle inequality.
    refine negligible_of_le (((h12 true).add (h23 true)).add ((h23 false).add (h12 false)))
      fun lam => ?_
    dsimp only [Pi.add_apply]
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, Real.coe_toNNReal _ (abs_nonneg _)]
    set p1t : ℝ := (((gen1.eval (encUnary lam)).bind fun pksk =>
      (enc1.eval (encPair encBits encBits (unframe pksk, [true]))).bind fun ct =>
        D.evalBit (encPair encUnary (encPair encBits encBits)
          (lam, (unframe pksk, ct)))) true).toReal
    set p2t : ℝ := (((O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).bind fun pkObf =>
      (enc1.eval (encPair encBits encBits
        (encPair encUnary encBits (lam, pkObf), [true]))).bind fun ct =>
        D.evalBit (encPair encUnary (encPair encBits encBits)
          (lam, (encPair encUnary encBits (lam, pkObf), ct)))) true).toReal
    set p3 : ℝ := (((O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).bind fun pkObf =>
      (O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s' lam)⟩).bind fun ct =>
        D.evalBit (encPair encUnary (encPair encBits encBits)
          (lam, (encPair encUnary encBits (lam, pkObf), ct)))) true).toReal
    set p2f : ℝ := (((O'.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).bind fun pkObf =>
      (enc1.eval (encPair encBits encBits
        (encPair encUnary encBits (lam, pkObf), [false]))).bind fun ct =>
        D.evalBit (encPair encUnary (encPair encBits encBits)
          (lam, (encPair encUnary encBits (lam, pkObf), ct)))) true).toReal
    set p1f : ℝ := (((gen1.eval (encUnary lam)).bind fun pksk =>
      (enc1.eval (encPair encBits encBits (unframe pksk, [false]))).bind fun ct =>
        D.evalBit (encPair encUnary (encPair encBits encBits)
          (lam, (unframe pksk, ct)))) true).toReal
    linarith [abs_sub_le p1t p2t p1f, abs_sub_le p2t p3 p1f, abs_sub_le p3 p2f p1f,
      abs_sub_comm p3 p2f, abs_sub_comm p2f p1f]
  obtain ⟨S, -, -, -⟩ := QCCCPKE.ofSingleBit gen1 enc1 dec1 hcorr hind
  exact ⟨S⟩

/-- **Corollary `cor:QCC_EVOWPuzz`** (`implication.tex:208-210`): assuming `NP ⊈ i.o.BQP` and the
existence of $(\QQ, \CC, \CC)$-iO for classical circuits, there exist `EVOWPuzz`, `OWPuzz`,
`MixedOWSG`, `QEFIDPair`, and `EFIPair`. -/
theorem cor_QCC_EVOWPuzz {O : ClassicalEncObf .Q .C} (hO : O.IsIO)
    (hNP : ¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) :
    Nonempty EVOWPuzz ∧ Nonempty OWPuzz ∧ Nonempty MixedOWSG ∧
      Nonempty QEFIDPair ∧ Nonempty EFIPair := by
  obtain ⟨S⟩ := thm_QCC_QCCC_PKE hO hNP
  obtain ⟨E⟩ := S.exists_evowPuzz
  obtain ⟨Q⟩ := S.exists_qefidPair
  exact ⟨⟨E⟩, ⟨E.toOWPuzz⟩, S.exists_mixedOWSG, ⟨Q⟩, Q.exists_efiPair⟩

end Papers.arxiv_2506_19542
