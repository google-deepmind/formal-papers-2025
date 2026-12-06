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


public import Papers.arxiv_2506_19542.ObfHybrid
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Single-Point Differing-Inputs Prefix Binary-Search Extractor

This module implements the Boyle–Chung–Pass (`TCC:BoyChuPas14`) bit-by-bit prefix binary-search
extractor (`exists_prefixExtractor_of_feed`) for single-point differing-inputs obfuscation.

## Main definitions

* `mkHybridBoolCircuit`: total polynomial-time wrapper constructing `hybridCircuit B₀ B₁ top t`.

## Main results

* `toNatBE_lt_midBits_iff`: big-endian prefix comparison characterization for binary-search
  midpoints.
* `computableInPolyTime_mkHybridBoolCircuit`: polynomial-time computability of hybrid circuits.
* `exists_prefixExtractor_of_feed`: mode-agnostic QPT extractor recovering the unique differing
  input with probability `≥ 1/2`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Quantum Cslib.Probability Cslib.Crypto
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Prefix Midpoint Ordering and Total Hybrid Circuit Wrapper -/

/-- `toNatBE` of `[]` is `0`. -/
private theorem toNatBE_nil : toNatBE [] = 0 := by
  have h := toNatBE_lt []
  simp only [List.length_nil, pow_zero] at h
  omega

/-- `toNatBE` of an all-`false` list is `0`. -/
theorem toNatBE_replicate_false (k : ℕ) :
    toNatBE (List.replicate k false) = 0 := by
  induction k with
  | zero => exact toNatBE_nil
  | succ k ih =>
    rw [List.replicate_succ', toNatBE_append_singleton, ih]
    rfl

/-- `toNatBE` of a concatenation `a ++ b`. -/
private theorem toNatBE_append (a b : List Bool) :
    toNatBE (a ++ b) = 2 ^ b.length * toNatBE a + toNatBE b := by
  induction b using List.reverseRecOn with
  | nil => simp [toNatBE_nil]
  | append_singleton bs c ih =>
    rw [← List.append_assoc, toNatBE_append_singleton, ih, toNatBE_append_singleton,
      List.length_append, List.length_singleton, pow_succ']
    ring

/-- Big-endian prefix comparison: `l < l.take i ++ [true, false, ..., false]` iff `l[i] = false`. -/
theorem toNatBE_lt_midBits_iff (l : List Bool) {i : ℕ} (hi : i < l.length) :
    toNatBE l < toNatBE (l.take i ++ true :: List.replicate (l.length - 1 - i) false) ↔
      l[i] = false := by
  have hsplit : l = l.take i ++ ([l[i]] ++ l.drop (i + 1)) := by
    have h1 := (List.take_append_drop i l).symm
    have h2 : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    exact h1
  have hdrop_len : (l.drop (i + 1)).length = l.length - 1 - i := by
    rw [List.length_drop]; omega
  have hlt_drop : toNatBE (l.drop (i + 1)) < 2 ^ (l.length - 1 - i) := by
    simpa [hdrop_len] using toNatBE_lt (l.drop (i + 1))
  have hlhs : toNatBE l =
      2 ^ (l.length - 1 - i + 1) * toNatBE (l.take i) +
        2 ^ (l.length - 1 - i) * l[i].toNat + toNatBE (l.drop (i + 1)) := by
    conv_lhs => rw [hsplit]
    rw [toNatBE_append, toNatBE_append]
    have hsing : toNatBE [l[i]] = l[i].toNat := by
      have := toNatBE_append_singleton [] l[i]
      simpa [toNatBE_nil] using this
    rw [hsing, List.length_append, List.length_singleton, hdrop_len, Nat.add_comm 1]
    ring
  have hrhs :
      toNatBE (l.take i ++ true :: List.replicate (l.length - 1 - i) false) =
        2 ^ (l.length - 1 - i + 1) * toNatBE (l.take i) + 2 ^ (l.length - 1 - i) := by
    have hcons : true :: List.replicate (l.length - 1 - i) false =
        [true] ++ List.replicate (l.length - 1 - i) false := rfl
    rw [hcons, toNatBE_append, toNatBE_append, toNatBE_replicate_false]
    have hsing : toNatBE [true] = 1 := by
      have := toNatBE_append_singleton [] true
      simpa [toNatBE_nil] using this
    rw [hsing, List.length_append, List.length_singleton, List.length_replicate, Nat.add_comm 1]
    ring
  rw [hlhs, hrhs]
  cases h : l[i] with
  | false =>
    simp only [Bool.toNat_false, mul_zero, add_zero, iff_true]
    omega
  | true =>
    simp only [Bool.toNat_true, mul_one, Bool.true_eq_false, iff_false]
    omega

/-- Total hybrid circuit constructor on `BoolCircuit`s: uses `hybridCircuit` when arities match,
and pads `B₀` otherwise. -/
def mkHybridBoolCircuit (B₀ B₁ : BoolCircuit) (top : Bool) (t : List Bool) : BoolCircuit :=
  if h : B₀.1 = B₁.1 then
    ⟨B₀.1, hybridCircuit B₀.2 (h ▸ B₁.2) top t⟩
  else
    ⟨B₀.1, padCircuit B₀.2 (B₀.2.size + B₁.2.size + 4 * B₀.1 + 8)⟩

/-- `mkHybridBoolCircuit` on matching-arity circuits equals `⟨n, hybridCircuit B₀ B₁ top t⟩`. -/
theorem mkHybridBoolCircuit_eq {n : ℕ} (B₀ B₁ : Circuit Boolean.signature n 1) (top : Bool)
    (t : List Bool) :
    mkHybridBoolCircuit ⟨n, B₀⟩ ⟨n, B₁⟩ top t = ⟨n, hybridCircuit B₀ B₁ top t⟩ := by
  dsimp only [mkHybridBoolCircuit]
  exact dite_eq_left rfl

/-- Exact size of `mkHybridBoolCircuit` on matching-arity circuits. -/
theorem size_mkHybridBoolCircuit {n : ℕ} (B₀ B₁ : Circuit Boolean.signature n 1)
    (top : Bool) (t : List Bool) :
    (mkHybridBoolCircuit ⟨n, B₀⟩ ⟨n, B₁⟩ top t).2.size = B₀.size + B₁.size + 4 * n + 8 := by
  dsimp only [mkHybridBoolCircuit]
  rw [dite_eq_left rfl]
  exact size_hybridCircuit B₀ B₁ top t

/-- Input length of `mkHybridBoolCircuit` is always `B₀.1`. -/
theorem fst_mkHybridBoolCircuit (B₀ B₁ : BoolCircuit) (top : Bool) (t : List Bool) :
    (mkHybridBoolCircuit B₀ B₁ top t).1 = B₀.1 := by
  dsimp only [mkHybridBoolCircuit]
  split_ifs <;> rfl

/-- Transport circuit evaluation across an equality of `BoolCircuit` sigma values. -/
private theorem eval_boolCircuit_eq {n : ℕ} {C₁ C₂ : BoolCircuit} (h : C₁ = C₂) (hn : C₁.1 = n)
    (x : BitString n) :
    C₁.2.eval Boolean.interpretation (x ∘ Fin.cast hn) 0 =
      C₂.2.eval Boolean.interpretation (x ∘ Fin.cast (h ▸ hn)) 0 := by
  subst h; rfl

/-- Evaluation of `mkHybridBoolCircuit` on matching-arity circuits when `t.length = n`. -/
theorem eval_mkHybridBoolCircuit {n : ℕ} (B₀ B₁ : Circuit Boolean.signature n 1)
    (top : Bool) {t : List Bool} (ht : t.length = n) (x : BitString n) :
    (mkHybridBoolCircuit ⟨n, B₀⟩ ⟨n, B₁⟩ top t).2.eval Boolean.interpretation
      (x ∘ Fin.cast (fst_mkHybridBoolCircuit ⟨n, B₀⟩ ⟨n, B₁⟩ top t)) 0 =
      if top || decide (toNatBE (List.ofFn x) < toNatBE t) then
        B₀.eval Boolean.interpretation x 0
      else
        B₁.eval Boolean.interpretation x 0 := by
  have heq : mkHybridBoolCircuit ⟨n, B₀⟩ ⟨n, B₁⟩ top t = ⟨n, hybridCircuit B₀ B₁ top t⟩ := by
    dsimp only [mkHybridBoolCircuit]
    rw [dite_eq_left rfl]
  rw [eval_boolCircuit_eq heq (fst_mkHybridBoolCircuit ⟨n, B₀⟩ ⟨n, B₁⟩ top t) x]
  exact eval_hybridCircuit B₀ B₁ top ht x

/-- `mkHybridBoolCircuit` is classical polynomial-time computable. -/
theorem computableInPolyTime_mkHybridBoolCircuit :
    ComputableInPolyTime
      (fun p : BoolCircuit × (BoolCircuit × (Bool × List Bool)) =>
        mkHybridBoolCircuit p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (Boolean.encCircuit 1)
        (encPair (Boolean.encCircuit 1) (encPair encBool encBits)))
      (Boolean.encCircuit 1) := by
  let E := encPair (Boolean.encCircuit 1)
    (encPair (Boolean.encCircuit 1) (encPair encBool encBits))
  have hB₀ := ComputableInPolyTime.fst (Boolean.encCircuit 1)
    (encPair (Boolean.encCircuit 1) (encPair encBool encBits))
  have hr1 := ComputableInPolyTime.snd (Boolean.encCircuit 1)
    (encPair (Boolean.encCircuit 1) (encPair encBool encBits))
  have hB₁ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) (encPair encBool encBits)).comp hr1
  have hr2 := (ComputableInPolyTime.snd (Boolean.encCircuit 1) (encPair encBool encBits)).comp hr1
  have htop := (ComputableInPolyTime.fst encBool encBits).comp hr2
  have ht := (ComputableInPolyTime.snd encBool encBits).comp hr2
  have hn₀ := computableInPolyTime_circuit_inLen.comp hB₀
  have hn₁ := computableInPolyTime_circuit_inLen.comp hB₁
  have hs₀ := computableInPolyTime_circuit_size.comp hB₀
  have hs₁ := computableInPolyTime_circuit_size.comp hB₁
  have hcode (f : BoolCircuit × (BoolCircuit × (Bool × List Bool)) → BoolCircuit)
      (hf : ComputableInPolyTime f E (Boolean.encCircuit 1)) :
      ComputableInPolyTime (fun p => (f p).2.code) E Boolean.encCode :=
    (ComputableInPolyTime.snd encUnary Boolean.encCode).comp
      (ComputableInPolyTime.of_enc_eq hf (fun p => (Boolean.encCircuit_apply (f p)).symm))
  have hc₀ := hcode _ hB₀
  have hc₁ := hcode _ hB₁
  have hhybCode := computableInPolyTime_hybridCode hn₀ hc₀ hc₁ htop ht
  have hsz : ComputableInPolyTime
      (fun p : BoolCircuit × (BoolCircuit × (Bool × List Bool)) =>
        p.1.2.size + p.2.1.2.size + 4 * p.1.1 + 8) E encUnary :=
    ((hs₀.unary_add' hs₁).unary_add'
      ((ComputableInPolyTime.const 4).unary_mul' hn₀)).unary_add' (.const 8)
  have hpad : ComputableInPolyTime
      (fun p : BoolCircuit × (BoolCircuit × (Bool × List Bool)) =>
        (⟨p.1.1, padCircuit p.1.2 (p.1.2.size + p.2.1.2.size + 4 * p.1.1 + 8)⟩ : BoolCircuit))
      E (Boolean.encCircuit 1) :=
    computableInPolyTime_padCircuit hB₀ hsz
  have hpadEnc := ComputableInPolyTime.encoding_comp hpad
  have hhybEnc := ComputableInPolyTime.encoding_comp (hn₀.prod hhybCode)
  have henc := ComputableInPolyTime.ite' (hn₀.beq hn₁) hhybEnc hpadEnc
  refine ComputableInPolyTime.of_enc_eq henc fun p => ?_
  dsimp only [mkHybridBoolCircuit, Function.comp_apply, encBits, Function.Embedding.coe_refl, id_eq]
  by_cases h : p.1.1 = p.2.1.1
  · have hbeq : (p.1.1 == p.2.1.1) = true := beq_iff_eq.mpr h
    rw [ite_eq_left hbeq, dite_eq_left h, Boolean.encCircuit_apply]
    congr 1; apply Prod.ext
    · rfl
    · rcases p with ⟨⟨n₀, c₀⟩, ⟨⟨n₁, c₁⟩, top, t⟩⟩
      dsimp only at h ⊢
      subst h
      exact code_hybridCircuit c₀ c₁ top t
  · have hbeq : ¬ ((p.1.1 == p.2.1.1) = true) := by simp [h]
    rw [ite_eq_right hbeq, dite_eq_right h]

/-! ### Repeated Sampling Counter and Prefix Binary-Search Extractor -/

/-- Run `F` independently `N` times on classical input `inp` (with full resets on an `M`-qubit
device) and count how many runs output first bit `true`. -/
private def sampleCount (F : ClassicalQPT) (M : ℕ) (inp : List Bool) (N : ℕ) :
    WordOracleComp DeviceOp ℕ :=
  OracleComp.iterate N
    (fun c =>
      shiftProgram 0 (F.width inp.length) (F.program inp) >>= fun y =>
        (fun _ => c + (y.headD false).toNat) <$> resetRange 0 M)
    0

/-- `sampleCount` is strict oracle PPT in `(M, inp, N)`. -/
private theorem isOraclePPTOn_sampleCount (F : ClassicalQPT) {α : Type} {enc : α ↪ List Bool}
    {M N : α → ℕ} {inp : α → List Bool}
    (hM : ComputableInPolyTime M enc encUnary)
    (hinp : ComputableInPolyTime inp enc encBits)
    (hN : ComputableInPolyTime N enc encUnary) :
    IsOraclePPTOn (Operation := DeviceOp) enc encUnary
      (fun a => sampleCount F (M a) (inp a) (N a)) := by
  have ha := ComputableInPolyTime.fst enc encUnary
  have hc := ComputableInPolyTime.snd enc encUnary
  have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair enc encUnary) encUnary
      (fun p : α × ℕ =>
        shiftProgram 0 (F.width (inp p.1).length) (F.program (inp p.1)) >>= fun y =>
          (fun _ => p.2 + (y.headD false).toNat) <$> resetRange 0 (M p.1)) := by
    have h1 := isOraclePPTOn_shiftProgram F.oraclePPT (hinp.comp ha) (.const 0)
      (F.polyTime_width.comp (ComputableInPolyTime.length_bits.comp (hinp.comp ha)))
    have h2 := isOraclePPTOn_resetRange (.const 0)
      ((hM.comp ha).comp (ComputableInPolyTime.fst (encPair enc encUnary) encBits))
    have hadd : ComputableInPolyTime
        (fun r : ((α × ℕ) × List Bool) × Unit => r.1.1.2 + (r.1.2.headD false).toNat)
        (encPair (encPair (encPair enc encUnary) encBits) encUnit) encUnary := by
      have hr := ComputableInPolyTime.fst (encPair (encPair enc encUnary) encBits) encUnit
      have hc' := hc.comp ((ComputableInPolyTime.fst (encPair enc encUnary) encBits).comp hr)
      have hy := (ComputableInPolyTime.snd (encPair enc encUnary) encBits).comp hr
      have hbit : ComputableInPolyTime (fun w : List Bool => (w.headD false).toNat)
          encBits encUnary :=
        poly_congr
          (ComputableInPolyTime.ite'
            (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.id' (encIn := encBits))
              (.const 0) false)
            (.const 1) (.const 0))
          (fun w => by cases w with | nil => rfl | cons b bs => cases b <;> rfl)
      exact hc'.unary_add' (hbit.comp hy)
    exact h1.bind_with (h2.map_with hadd)
  exact IsOraclePPTOn.iterateWith_of_bounded_growth
    (Operation := DeviceOp) (input := enc) (stateEncoding := encUnary)
    (count := N) (initial := fun _ => 0)
    (step := fun a c =>
      shiftProgram 0 (F.width (inp a).length) (F.program (inp a)) >>= fun y =>
        (fun _ => c + (y.headD false).toNat) <$> resetRange 0 (M a))
    hN (.const 0) hstep (growth := fun _ => 1) (PolyBounded.const 1)
    (fun a c next hnext => by
      obtain ⟨y, -, h1⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h1
      simp only [encUnary_apply, List.length_replicate]
      cases y.headD false <;> simp)

/-- Exact `PMF.iid` count distribution of `sampleCount`. -/
private theorem runWith_sampleCount (F : ClassicalQPT) {M : ℕ} (inp : List Bool)
    (hwM : F.width inp.length ≤ M) (N : ℕ) :
    ProbOracleComp.runWith (qHandler M) (sampleCount F M inp N) (zeroDevice M) =
      (PMF.iid (F.evalBit inp) N).map
        (fun v => ((Finset.univ.filter fun i : Fin N => v i = true).card, zeroDevice M)) := by
  induction N with
  | zero =>
    simp only [sampleCount, OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
    have hpi0 : PMF.iid (F.evalBit inp) 0 = PMF.pure Fin.elim0 := by
      ext v
      have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hv; simp [PMF.iid, PMF.pure_apply]
    rw [hpi0, pmf_map_pure]; simp
  | succ N ih =>
    rw [sampleCount, OracleComp.iterate_succ, ProbOracleComp.runWith_bind]
    change (ProbOracleComp.runWith (qHandler M) (sampleCount F M inp N) (zeroDevice M)).bind _ = _
    rw [ih, PMF.bind_map]
    have hstep (c : ℕ) :
        ProbOracleComp.runWith (qHandler M)
          (shiftProgram 0 (F.width inp.length) (F.program inp) >>= fun y =>
            (fun _ => c + (y.headD false).toNat) <$> resetRange 0 M) (zeroDevice M) =
        (F.evalBit inp).map (fun b => (c + b.toNat, zeroDevice M)) := by
      rw [ProbOracleComp.runWith_bind]
      have hreset (r : List Bool × DeviceState M Unit Unit) :
          ProbOracleComp.runWith (qHandler M)
            ((fun _ => c + (r.1.headD false).toNat) <$> resetRange 0 M) r.2 =
          PMF.pure (c + (r.1.headD false).toNat, zeroDevice M) := by
        rw [ProbOracleComp.runWith_map, runWith_resetRange_eq_zeroDevice, pmf_map_pure]; rfl
      simp_rw [hreset]
      rw [ClassicalQPT.evalBit_eq, ← runWith_shiftProgram_zero_classical F inp hwM, PMF.map_comp,
        PMF.map_comp]
      exact PMF.bind_pure_comp _ _
    simp only [Function.comp_def]
    simp_rw [hstep]
    have hiid : PMF.iid (F.evalBit inp) (N + 1) =
        (PMF.iid (F.evalBit inp) N).bind
          (fun v => (F.evalBit inp).map (fun b => Fin.snoc (α := fun _ => Bool) v b)) := by
      rw [← PMF.piFin_const, ← PMF.piFin_const]
      exact pmf_pi_succ (fun _ : Fin (N + 1) => F.evalBit inp)
    rw [hiid, PMF.map_bind]
    congr 1; funext v
    rw [PMF.map_comp]
    congr 1; funext b
    dsimp only [Function.comp_apply]
    congr 1
    have hcard : (Finset.univ.filter fun i : Fin (N + 1) =>
        Fin.snoc (α := fun _ => Bool) v b i = true).card =
        (Finset.univ.filter fun i : Fin N => v i = true).card + b.toNat := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_last, Finset.card_filter]
      simp_rw [Fin.snoc_castSucc]
      cases b <;> simp
    exact hcard.symm

/-- Elementary exponential decay inequality: `2 * exp (-(n + 4)) ≤ 1 / (2 * (n + 2))`. -/
private theorem two_mul_exp_neg_le (n : ℕ) :
    2 * Real.exp (-((n + 4 : ℕ) : ℝ)) ≤ 1 / (2 * ((n : ℝ) + 2)) := by
  have hpos_den : (0 : ℝ) < 2 * ((n : ℝ) + 2) := by positivity
  rw [Real.exp_neg, le_div_iff₀ hpos_den]
  have hexp_pos : (0 : ℝ) < Real.exp ((n + 4 : ℕ) : ℝ) := Real.exp_pos _
  have h4 : (4 : ℝ) * ((n : ℝ) + 2) ≤ Real.exp ((n + 4 : ℕ) : ℝ) := by
    have hadd : Real.exp ((n + 4 : ℕ) : ℝ) = Real.exp (n : ℝ) * Real.exp 4 := by
      rw [← Real.exp_add]; push_cast; rfl
    have hn : (n : ℝ) + 1 ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he4 : (16 : ℝ) ≤ Real.exp 4 := by
      have h1 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he2 4
    rw [hadd]
    nlinarith
  have hmul : 2 * (Real.exp ((n + 4 : ℕ) : ℝ))⁻¹ * (2 * ((n : ℝ) + 2)) =
      (4 * ((n : ℝ) + 2)) / Real.exp ((n + 4 : ℕ) : ℝ) := by ring
  rw [hmul, div_le_one hexp_pos]
  exact h4

/-- Helper input tuple encoding for the prefix binary-search extractor. -/
private abbrev ExtractorInput : Type :=
  ℕ × (BoolCircuit × (BoolCircuit × List Bool))

/-- Framed bit-string encoding of `ExtractorInput`. -/
private def encExtractorInput : ExtractorInput ↪ List Bool :=
  encPair encUnary (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))

/-- Helper constructing the encoded single-copy feeder query `(lam, (H_{top, t}, cls))`. -/
private def mkFeederInp (lam : ℕ) (B₀ B₁ : BoolCircuit) (cls : List Bool) (top : Bool)
    (t : List Bool) : List Bool :=
  encPair encUnary (encPair (Boolean.encCircuit 1) encBits)
    (lam, (mkHybridBoolCircuit B₀ B₁ top t, cls))

/-- Single prefix-extension step inside the binary-search extractor loop. -/
private def extLoopStep (F : ClassicalQPT) (M N : ℕ) (x : ExtractorInput) (c0 c1 : ℕ)
    (pref : List Bool) : WordOracleComp DeviceOp (List Bool) :=
  let mid := pref ++ true :: List.replicate (x.2.1.1 - 1 - pref.length) false
  (fun cm => pref ++ [decide (c0 + c1 ≤ 2 * cm)]) <$>
    sampleCount F M (mkFeederInp x.1 x.2.1 x.2.2.1 x.2.2.2 false mid) N

/-- `k`-step prefix-extraction loop for fixed `(c0, c1)`. -/
private def extLoop (F : ClassicalQPT) (M N : ℕ) (x : ExtractorInput) (c0 c1 k : ℕ) :
    WordOracleComp DeviceOp (List Bool) :=
  OracleComp.iterate k (extLoopStep F M N x c0 c1) []

/-- Each `extLoopStep` appends at most 1 bit to the encoded prefix. -/
private theorem extLoopStep_length_le (F : ClassicalQPT) (M N : ℕ) (x : ExtractorInput)
    (c0 c1 : ℕ) (pref next : List Bool)
    (hnext : next ∈ OracleComp.supportWith (fun _ => Set.univ)
      (extLoopStep F M N x c0 c1 pref)) :
    (encBits next).length ≤ (encBits pref).length + 1 := by
  unfold extLoopStep at hnext
  obtain ⟨cm, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
  simp [encBits]

/-- Single-element lower bound for `ENNReal` `tsum`. -/
private theorem pmf_le_tsum_apply {α : Type*} (f : α → ENNReal) (a : α) :
    f a ≤ ∑' x, f x :=
  Summable.le_tsum CompleteLattice.summable a (fun _ _ => bot_le)

/-- Marginalization lower bound `μ (a, b) ≤ (μ.map Prod.fst) a`. -/
private theorem pmf_apply_le_map_fst {α β : Type*} (μ : PMF (α × β)) (a : α) (b : β) :
    μ (a, b) ≤ (μ.map Prod.fst) a := by
  classical
  rw [PMF.map_apply]
  have h := pmf_le_tsum_apply (fun r : α × β => if a = r.1 then μ r else 0) (a, b)
  simpa using h

/-- Oracle-PPT proof for the prefix binary-search extractor program, parameterized by abstract
polynomial-time width and sample-count functions `W` and `trials`. -/
private theorem isOraclePPTOn_extProg (F : ClassicalQPT) (W : ℕ → ℕ) (trials : ℕ → ℕ → ℕ)
    (hW : ComputableInPolyTime W encUnary encUnary)
    (htrials : ComputableInPolyTime (fun p : ℕ × ℕ => trials p.1 p.2)
      (encPair encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := DeviceOp) encExtractorInput encBits
      (fun x : ExtractorInput =>
        let lam := x.1
        let B₀ := x.2.1
        let B₁ := x.2.2.1
        let cls := x.2.2.2
        let n := B₀.1
        let M := W (encExtractorInput x).length
        let N := trials lam n
        do
          let c0 ← sampleCount F M (mkFeederInp lam B₀ B₁ cls true (List.replicate n false)) N
          let c1 ← sampleCount F M (mkFeederInp lam B₀ B₁ cls false (List.replicate n false)) N
          extLoop F M N x c0 c1 n) := by
  let E := encExtractorInput
  have hlam := ComputableInPolyTime.fst encUnary
    (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
  have hr1 := ComputableInPolyTime.snd encUnary
    (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
  have hB₀ := (ComputableInPolyTime.fst (Boolean.encCircuit 1)
    (encPair (Boolean.encCircuit 1) encBits)).comp hr1
  have hr2 := (ComputableInPolyTime.snd (Boolean.encCircuit 1)
    (encPair (Boolean.encCircuit 1) encBits)).comp hr1
  have hB₁ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) encBits).comp hr2
  have hcls := (ComputableInPolyTime.snd (Boolean.encCircuit 1) encBits).comp hr2
  have hn := computableInPolyTime_circuit_inLen.comp hB₀
  have hL : ComputableInPolyTime (fun x : ExtractorInput => (E x).length) E encUnary :=
    ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := E)))
  have hM := hW.comp hL
  have hN : ComputableInPolyTime (fun x : ExtractorInput => trials x.1 x.2.1.1) E encUnary :=
    htrials.comp (hlam.prod hn)
  have hrepFalse {γ : Type} {encγ : γ ↪ List Bool} {k : γ → ℕ}
      (hk : ComputableInPolyTime k encγ encUnary) :
      ComputableInPolyTime (fun a => List.replicate (k a) false) encγ encBits :=
    (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.replicate hk (.const false))
  have hmkInp {γ : Type} {encγ : γ ↪ List Bool}
      {f : γ → ExtractorInput} {top : γ → Bool} {t : γ → List Bool}
      (hf : ComputableInPolyTime f encγ E)
      (htop : ComputableInPolyTime top encγ encBool)
      (ht : ComputableInPolyTime t encγ encBits) :
      ComputableInPolyTime
        (fun a => mkFeederInp (f a).1 (f a).2.1 (f a).2.2.1 (f a).2.2.2 (top a) (t a))
        encγ encBits := by
    have hhyb := computableInPolyTime_mkHybridBoolCircuit.comp
      ((hB₀.comp hf).prod ((hB₁.comp hf).prod (htop.prod ht)))
    exact ComputableInPolyTime.encoding_comp
      ((hlam.comp hf).prod (ComputableInPolyTime.encoding_comp (hhyb.prod (hcls.comp hf))))
  have h0 := isOraclePPTOn_sampleCount F hM
    (hmkInp (ComputableInPolyTime.id' (encIn := E)) (.const true) (hrepFalse hn)) hN
  have hx1 := ComputableInPolyTime.fst E encUnary
  have h1 := isOraclePPTOn_sampleCount F (hM.comp hx1)
    (hmkInp hx1 (.const false) (hrepFalse (hn.comp hx1))) (hN.comp hx1)
  have hstep_iter : IsOraclePPTOn (Operation := DeviceOp)
      (encPair (encPair (encPair E encUnary) encUnary) encBits) encBits
      (fun q : ((ExtractorInput × ℕ) × ℕ) × List Bool =>
        extLoopStep F (W (E q.1.1.1).length) (trials q.1.1.1.1 q.1.1.1.2.1.1)
          q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    let ESt := encPair (encPair (encPair E encUnary) encUnary) encBits
    have hq1 := ComputableInPolyTime.fst (encPair (encPair E encUnary) encUnary) encBits
    have hpref := ComputableInPolyTime.snd (encPair (encPair E encUnary) encUnary) encBits
    have hq11 := (ComputableInPolyTime.fst (encPair E encUnary) encUnary).comp hq1
    have hx := (ComputableInPolyTime.fst E encUnary).comp hq11
    have hc0 := (ComputableInPolyTime.snd E encUnary).comp hq11
    have hc1 := (ComputableInPolyTime.snd (encPair E encUnary) encUnary).comp hq1
    have hrem := ((hn.comp hx).unary_sub' (.const 1)).unary_sub'
      (ComputableInPolyTime.length_bits.comp hpref)
    have htail := ComputableInPolyTime.bitsAppend (.const [true]) (hrepFalse hrem)
    have hmid := ComputableInPolyTime.bitsAppend hpref htail
    have hsc := isOraclePPTOn_sampleCount F (hM.comp hx) (hmkInp hx (.const false) hmid)
      (hN.comp hx)
    have hpost : ComputableInPolyTime
        (fun r : (((ExtractorInput × ℕ) × ℕ) × List Bool) × ℕ =>
          r.1.2 ++ [decide (r.1.1.1.2 + r.1.1.2 ≤ 2 * r.2)])
        (encPair ESt encUnary) encBits := by
      have hr1 := ComputableInPolyTime.fst ESt encUnary
      have hcm := ComputableInPolyTime.snd ESt encUnary
      have hdec : ComputableInPolyTime
          (fun r : (((ExtractorInput × ℕ) × ℕ) × List Bool) × ℕ =>
            decide (r.1.1.1.2 + r.1.1.2 ≤ 2 * r.2))
          (encPair ESt encUnary) encBool :=
        ((hc0.comp hr1).unary_add' (hc1.comp hr1)).unary_le'
          ((ComputableInPolyTime.const 2).unary_mul' hcm)
      have hbit : ComputableInPolyTime
          (fun r : (((ExtractorInput × ℕ) × ℕ) × List Bool) × ℕ =>
            [decide (r.1.1.1.2 + r.1.1.2 ≤ 2 * r.2)])
          (encPair ESt encUnary) encBits :=
        (bits_encList_polyTime encBool).2.comp
          ((ComputableInPolyTime.cons encBool).comp (hdec.prod (.const [])))
      exact ComputableInPolyTime.bitsAppend (hpref.comp hr1) hbit
    exact hsc.map_with hpost
  have hloop : IsOraclePPTOn (Operation := DeviceOp)
      (encPair (encPair E encUnary) encUnary) encBits
      (fun s : (ExtractorInput × ℕ) × ℕ =>
        extLoop F (W (E s.1.1).length) (trials s.1.1.1 s.1.1.2.1.1)
          s.1.1 s.1.2 s.2 s.1.1.2.1.1) := by
    have hsx := (ComputableInPolyTime.fst E encUnary).comp
      (ComputableInPolyTime.fst (encPair E encUnary) encUnary)
    exact IsOraclePPTOn.iterateWith_of_bounded_growth
      (Operation := DeviceOp) (input := encPair (encPair E encUnary) encUnary)
      (stateEncoding := encBits) (count := fun s => s.1.1.2.1.1) (initial := fun _ => [])
      (step := fun s pref =>
        extLoopStep F (W (E s.1.1).length) (trials s.1.1.1 s.1.1.2.1.1)
          s.1.1 s.1.2 s.2 pref)
      (hn.comp hsx) (.const []) hstep_iter (growth := fun _ => 1) (PolyBounded.const 1)
      (fun s pref next hnext =>
        extLoopStep_length_le F (W (E s.1.1).length) (trials s.1.1.1 s.1.1.2.1.1)
          s.1.1 s.1.2 s.2 pref next hnext)
  exact h0.bind_with (h1.bind_with hloop)

/-- Implementation lemma: builds the prefix binary-search `ClassicalQPT` extractor together with
its device width function and exact `runWith` characterization. -/
private theorem exists_prefixExtractor_impl (F : ClassicalQPT) (p : Polynomial ℕ) :
    ∃ (W : ℕ → ℕ) (Ext : ClassicalQPT),
      (∀ (lam n : ℕ) (B₀ B₁ : Circuit Boolean.signature n 1) (cls : List Bool)
          (top : Bool) (t : List Bool), t.length = n →
        F.width (mkFeederInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls top t).length ≤
          W (encExtractorInput (lam, (⟨n, B₀⟩, (⟨n, B₁⟩, cls)))).length) ∧
      (∀ (x : ExtractorInput),
        let lam := x.1
        let B₀ := x.2.1
        let B₁ := x.2.2.1
        let cls := x.2.2.2
        let n := B₀.1
        let M := W (encExtractorInput x).length
        let N := 1024 * (p.eval lam + 1) ^ 2 * (n + 4)
        Ext.eval (encExtractorInput x) =
          (ProbOracleComp.runWith (qHandler M)
            (do
              let c0 ← sampleCount F M (mkFeederInp lam B₀ B₁ cls true (List.replicate n false)) N
              let c1 ← sampleCount F M (mkFeederInp lam B₀ B₁ cls false (List.replicate n false)) N
              extLoop F M N x c0 c1 n)
            (zeroDevice M)).map Prod.fst) := by
  let E := encExtractorInput
  have hhybLen : ∃ cH dH : ℕ, ∀ (B₀ B₁ : BoolCircuit) (top : Bool) (t : List Bool),
      (Boolean.encCircuit 1 (mkHybridBoolCircuit B₀ B₁ top t)).length ≤
        cH * ((encPair (Boolean.encCircuit 1)
          (encPair (Boolean.encCircuit 1) (encPair encBool encBits))
          (B₀, (B₁, (top, t)))).length + 1) ^ dH := by
    have hcomp := ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.encoding_comp computableInPolyTime_mkHybridBoolCircuit)
    obtain ⟨cH, dH, hH⟩ := exists_poly_bound hcomp
    exact ⟨cH, dH, fun B₀ B₁ top t => hH (B₀, (B₁, (top, t)))⟩
  obtain ⟨cH, dH, hHlen⟩ := hhybLen
  obtain ⟨cF, dF, hpbF⟩ := exists_poly_bound F.polyTime_width
  let hLenB (L : ℕ) : ℕ := cH * (2 * L + 1 + (2 * L + 1 + (3 + L)) + 1) ^ dH
  let W (L : ℕ) : ℕ := cF * (2 * L + 1 + (2 * hLenB L + 1 + L) + 1) ^ dF
  have hW : ComputableInPolyTime W encUnary encUnary := by
    have hL := ComputableInPolyTime.id' (encIn := encUnary)
    have hh : ComputableInPolyTime hLenB encUnary encUnary :=
      (ComputableInPolyTime.const cH).unary_mul'
        ((ComputableInPolyTime.unary_pow dH).comp
          (((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
            ((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
              ((ComputableInPolyTime.const 3).unary_add' hL))).unary_add' (.const 1)))
    exact (ComputableInPolyTime.const cF).unary_mul'
      ((ComputableInPolyTime.unary_pow dF).comp
        (((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
          ((((ComputableInPolyTime.const 2).unary_mul' hh).unary_add' (.const 1)).unary_add'
            hL)).unary_add' (.const 1)))
  let trials (lam n : ℕ) : ℕ := 1024 * (p.eval lam + 1) ^ 2 * (n + 4)
  have htrials : ComputableInPolyTime (fun q : ℕ × ℕ => trials q.1 q.2)
      (encPair encUnary encUnary) encUnary := by
    have h1 := ComputableInPolyTime.fst encUnary encUnary
    have h2 := ComputableInPolyTime.snd encUnary encUnary
    have hp1 := ((computableInPolyTime_poly_eval p).comp h1).unary_add' (.const 1)
    exact ((ComputableInPolyTime.const 1024).unary_mul'
      ((ComputableInPolyTime.unary_pow 2).comp hp1)).unary_mul' (h2.unary_add' (.const 4))
  have hprog := isOraclePPTOn_extProg F W trials hW htrials
  obtain ⟨Ext, hExt⟩ := exists_classicalQPT_ofOraclePPTOn W hW _ hprog
  refine ⟨W, Ext, ?_, hExt⟩
  intro lam n B₀ B₁ cls top t ht
  set x : ExtractorInput := (lam, (⟨n, B₀⟩, (⟨n, B₁⟩, cls)))
  set L := (E x).length
  have hlamL : lam ≤ L := by
    simp only [L, E, encExtractorInput, x, length_encPair, encUnary_apply,
      List.length_replicate]; omega
  have hB0L : (Boolean.encCircuit 1 ⟨n, B₀⟩).length ≤ L := by
    simp only [L, E, encExtractorInput, x, length_encPair, encUnary_apply,
      List.length_replicate]; omega
  have hB1L : (Boolean.encCircuit 1 ⟨n, B₁⟩).length ≤ L := by
    simp only [L, E, encExtractorInput, x, length_encPair, encUnary_apply,
      List.length_replicate]; omega
  have hclsL : cls.length ≤ L := by
    simp only [L, E, encExtractorInput, x, length_encPair, encUnary_apply, encBits,
      Function.Embedding.coe_refl, id_eq, List.length_replicate]; omega
  have hnL : n ≤ L := le_trans (inLen_le_length_encCircuit ⟨n, B₀⟩) hB0L
  have htop_len : (encBool top).length = 1 := by cases top <;> rfl
  have harg : (encPair (Boolean.encCircuit 1)
      (encPair (Boolean.encCircuit 1) (encPair encBool encBits))
      (⟨n, B₀⟩, (⟨n, B₁⟩, (top, t)))).length ≤
      2 * L + 1 + (2 * L + 1 + (3 + L)) := by
    simp only [length_encPair, encBits, Function.Embedding.coe_refl, id_eq, htop_len, ht]; omega
  have hH : (Boolean.encCircuit 1 (mkHybridBoolCircuit ⟨n, B₀⟩ ⟨n, B₁⟩ top t)).length ≤
      hLenB L := by
    have hb : (encPair (Boolean.encCircuit 1)
        (encPair (Boolean.encCircuit 1) (encPair encBool encBits))
        (⟨n, B₀⟩, (⟨n, B₁⟩, (top, t)))).length + 1 ≤
        2 * L + 1 + (2 * L + 1 + (3 + L)) + 1 := by omega
    exact le_trans (hHlen ⟨n, B₀⟩ ⟨n, B₁⟩ top t)
      (Nat.mul_le_mul_left cH (Nat.pow_le_pow_left hb dH))
  have hinp : (mkFeederInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls top t).length ≤
      2 * L + 1 + (2 * hLenB L + 1 + L) := by
    simp only [mkFeederInp, length_encPair, encUnary_apply, List.length_replicate, encBits,
      Function.Embedding.coe_refl, id_eq]; omega
  have h1 := hpbF (mkFeederInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls top t).length
  simp only [encUnary_apply, List.length_replicate] at h1
  have hb2 : (mkFeederInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls top t).length + 1 ≤
      2 * L + 1 + (2 * hLenB L + 1 + L) + 1 := by omega
  exact le_trans h1 (Nat.mul_le_mul_left cF (Nat.pow_le_pow_left hb2 dF))

/-- Mode-agnostic QPT prefix binary-search extractor (`TCC:BoyChuPas14`): given any single-copy
`ClassicalQPT` feeder `F` and inverse-polynomial gap `p`, constructs a uniform `ClassicalQPT`
extractor `Ext` that recovers `x*` with probability `≥ 1/2` whenever the hybrid endpoints are
separated by `≥ 1 / (p(λ) + 1)` and each true-prefix midpoint stays within `1 / (16 (p(λ) + 1))`
of its matching endpoint. -/
theorem exists_prefixExtractor_of_feed (F : ClassicalQPT) (p : Polynomial ℕ) :
    ∃ Ext : ClassicalQPT,
      ∀ (lam n : ℕ) (B₀ B₁ : Circuit Boolean.signature n 1) (cls : List Bool)
        (xStar : BitString n),
        let q0 := F.acceptProb (encPair encUnary (encPair (Boolean.encCircuit 1) encBits)
          (lam, (mkHybridBoolCircuit ⟨n, B₀⟩ ⟨n, B₁⟩ true (List.replicate n false), cls)))
        let q1 := F.acceptProb (encPair encUnary (encPair (Boolean.encCircuit 1) encBits)
          (lam, (mkHybridBoolCircuit ⟨n, B₀⟩ ⟨n, B₁⟩ false (List.replicate n false), cls)))
        1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤ q1 - q0 →
        (∀ i : Fin n,
          let mid := (List.ofFn xStar).take i.val ++ true :: List.replicate (n - 1 - i.val) false
          let qm := F.acceptProb (encPair encUnary (encPair (Boolean.encCircuit 1) encBits)
            (lam, (mkHybridBoolCircuit ⟨n, B₀⟩ ⟨n, B₁⟩ false mid, cls)))
          |qm - if xStar i then q1 else q0| ≤ 1 / (16 * (((p.eval lam : ℕ) : ℝ) + 1))) →
        (1 / 2 : ℝ) ≤
          (Ext.eval (encPair encUnary
            (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
            (lam, (⟨n, B₀⟩, (⟨n, B₁⟩, cls)))) (List.ofFn xStar)).toReal := by
  obtain ⟨W, Ext, hW_le, hExt⟩ := exists_prefixExtractor_impl F p
  refine ⟨Ext, fun lam n B₀ B₁ cls xStar hgap hmid => ?_⟩
  let mkInp := mkFeederInp
  let q0 := F.acceptProb (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls true (List.replicate n false))
  let q1 := F.acceptProb (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls false (List.replicate n false))
  let x : ExtractorInput := (lam, (⟨n, B₀⟩, (⟨n, B₁⟩, cls)))
  change (1 / 2 : ℝ) ≤ (Ext.eval (encExtractorInput x) (List.ofFn xStar)).toReal
  rw [hExt x]
  dsimp only [x]
  generalize hN_eq : 1024 * (p.eval lam + 1) ^ 2 * (n + 4) = N
  let M := W (encExtractorInput (lam, (⟨n, B₀⟩, (⟨n, B₁⟩, cls)))).length
  let δ : ℝ := 1 / (16 * (((p.eval lam : ℕ) : ℝ) + 1))
  let ε : ℝ := 2 * Real.exp (-((n + 4 : ℕ) : ℝ))
  have hwF_le (top : Bool) (t : List Bool) (ht : t.length = n) :
      F.width (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls top t).length ≤ M :=
    hW_le lam n B₀ B₁ cls top t ht
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have hp1 : (1 : ℝ) ≤ ((p.eval lam : ℕ) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (p.eval lam)]
    dsimp only [δ]; rw [div_le_one (by positivity)]; linarith
  have hNδ : (N : ℝ) * δ ^ 2 / 4 = ((n + 4 : ℕ) : ℝ) := by
    have hp1 : (((p.eval lam : ℕ) : ℝ) + 1) ≠ 0 := ne_of_gt (by positivity)
    rw [← hN_eq]
    dsimp only [δ]
    push_cast
    field_simp [hp1]
    ring
  have htail_good (top : Bool) (t : List Bool) :
      1 - ε ≤ ((PMF.iid (F.evalBit (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls top t)) N).toOuterMeasure
        { v | |((Finset.univ.filter fun i : Fin N => v i = true).card : ℝ) -
            (N : ℝ) * F.acceptProb (mkInp lam ⟨n, B₀⟩ ⟨n,
              B₁⟩ cls top t)| < (N : ℝ) * δ }).toReal := by
    let μ := PMF.iid (F.evalBit (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls top t)) N
    let q := F.acceptProb (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls top t)
    let Good := { v : Fin N → Bool |
      |((Finset.univ.filter fun i : Fin N => v i = true).card : ℝ) - (N : ℝ) * q| < (N : ℝ) * δ }
    let Bad := { v : Fin N → Bool |
      (N : ℝ) * δ ≤ |((Finset.univ.filter fun i : Fin N => v i = true).card : ℝ) - (N : ℝ) * q| }
    have hbad : (μ.toOuterMeasure Bad).toReal ≤ ε := by
      have hb := bernoulli_iid_two_sided_tail (F.evalBit (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls top t))
        N hδ0 hδ1
      rw [hNδ] at hb
      dsimp only [μ, Bad, q, ε]
      rw [ClassicalQPT.acceptProb_eq]
      exact hb
    have hcomp : Good = Badᶜ := by
      ext v
      simp only [Good, Bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have hsum : μ.toOuterMeasure Good + μ.toOuterMeasure Bad = 1 := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
        ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
      have hpt : ∀ v, Set.indicator Good μ v + Set.indicator Bad μ v = μ v := by
        intro v
        rw [hcomp]
        by_cases hv : v ∈ Bad
        · simp [hv]
        · simp [hv]
      simp_rw [hpt, PMF.tsum_coe]
    have htop (S : Set (Fin N → Bool)) : μ.toOuterMeasure S ≠ ⊤ := by
      have h1 : μ.toOuterMeasure S ≤ 1 := by
        calc μ.toOuterMeasure S ≤ μ.toOuterMeasure Set.univ :=
          μ.toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
      exact ne_of_lt (lt_of_le_of_lt h1 ENNReal.one_lt_top)
    have hreal : (μ.toOuterMeasure Good).toReal + (μ.toOuterMeasure Bad).toReal = 1 := by
      have := congrArg ENNReal.toReal hsum
      rwa [ENNReal.toReal_add (htop Good) (htop Bad), ENNReal.toReal_one] at this
    linarith
  have hε_nonneg : 0 ≤ ε := by positivity
  have hε_le : ε ≤ 1 / (2 * ((n : ℝ) + 2)) := two_mul_exp_neg_le n
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    rw [← hN_eq]; positivity
  -- Helper: given good `(c0, c1)`, the `k`-step prefix loop produces `(List.ofFn xStar).take k`
  -- with probability at least `1 - k * ε`.
  have hloop_good (c0 c1 : ℕ)
      (hc0 : |(c0 : ℝ) - (N : ℝ) * q0| < (N : ℝ) * δ)
      (hc1 : |(c1 : ℝ) - (N : ℝ) * q1| < (N : ℝ) * δ) :
      ∀ k ≤ n,
        1 - (k : ℝ) * ε ≤
          ((ProbOracleComp.runWith (qHandler M) (extLoop F M N x c0 c1 k) (zeroDevice M))
            ((List.ofFn xStar).take k, zeroDevice M)).toReal := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [extLoop, OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
    | succ k ih =>
      intro hk
      have hk_lt : k < n := by omega
      let step := extLoopStep F M N x c0 c1
      let pref_k := (List.ofFn xStar).take k
      let pref_k1 := (List.ofFn xStar).take (k + 1)
      have hlen_pk : pref_k.length = k := by simp [pref_k, Nat.min_eq_left (by omega : k ≤ n)]
      have hpk1 : pref_k1 = pref_k ++ [xStar ⟨k, hk_lt⟩] := by
        simp [pref_k1, pref_k, List.take_add_one, hk_lt]
      let mid_k := pref_k ++ true :: List.replicate (n - 1 - k) false
      have hlen_mid : mid_k.length = n := by
        simp only [mid_k, List.length_append, hlen_pk, List.length_cons, List.length_replicate]
        omega
      rw [extLoop, OracleComp.iterate_succ, ProbOracleComp.runWith_bind, PMF.bind_apply]
      let μk := ProbOracleComp.runWith (qHandler M) (extLoop F M N x c0 c1 k) (zeroDevice M)
      have hsingle :
          μk (pref_k, zeroDevice M) *
            ProbOracleComp.runWith (qHandler M) (step pref_k) (zeroDevice M)
              (pref_k1, zeroDevice M) ≤
          ∑' r, μk r * ProbOracleComp.runWith (qHandler M) (step r.1) r.2
            (pref_k1, zeroDevice M) :=
        pmf_le_tsum_apply
          (fun r => μk r * ProbOracleComp.runWith (qHandler M) (step r.1) r.2
            (pref_k1, zeroDevice M))
          (pref_k, zeroDevice M)
      have hstep_prob :
          1 - ε ≤ (ProbOracleComp.runWith (qHandler M) (step pref_k) (zeroDevice M)
            (pref_k1, zeroDevice M)).toReal := by
        dsimp only [step, extLoopStep, x]
        rw [hlen_pk, ProbOracleComp.runWith_map,
          runWith_sampleCount F (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls false mid_k)
            (hwF_le false mid_k hlen_mid) N, PMF.map_comp]
        let ν := PMF.iid (F.evalBit (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls false mid_k)) N
        let qm := F.acceptProb (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls false mid_k)
        let GoodM := { v : Fin N → Bool |
          |((Finset.univ.filter fun i : Fin N => v i =
            true).card : ℝ) - (N : ℝ) * qm| < (N : ℝ) * δ }
        have hqm_close : |qm - if xStar ⟨k, hk_lt⟩ then q1 else q0| ≤ δ := hmid ⟨k, hk_lt⟩
        have hgap_q : 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤ q1 - q0 := hgap
        have hgood_eq : ∀ v ∈ GoodM,
            decide (c0 + c1 ≤ 2 * (Finset.univ.filter fun i : Fin N => v i = true).card) =
              xStar ⟨k, hk_lt⟩ := by
          intro v hv
          let cm := (Finset.univ.filter fun i : Fin N => v i = true).card
          have hcm : |(cm : ℝ) - (N : ℝ) * qm| < (N : ℝ) * δ := hv
          have hc0' := abs_lt.mp hc0
          have hc1' := abs_lt.mp hc1
          have hcm' := abs_lt.mp hcm
          have hqm' := abs_le.mp hqm_close
          have hgap' : 16 * δ ≤ q1 - q0 := by
            have hp1 : (((p.eval lam : ℕ) : ℝ) + 1) ≠ 0 := ne_of_gt (by positivity)
            have : 16 * δ = 1 / (((p.eval lam : ℕ) : ℝ) + 1) := by dsimp only [δ]; field_simp [hp1]
            linarith
          cases hxk : xStar ⟨k, hk_lt⟩
          · simp only [hxk, Bool.false_eq_true, ↓reduceIte] at hqm'
            have hstrict : 2 * (cm : ℝ) < (c0 : ℝ) + (c1 : ℝ) := by
              have h1 : (N : ℝ) * (16 * δ) ≤ (N : ℝ) * (q1 - q0) :=
                mul_le_mul_of_nonneg_left hgap' (le_of_lt hNpos)
              have h2 : (N : ℝ) * qm ≤ (N : ℝ) * (q0 + δ) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hNpos)
              linarith
            have hnat : ¬ (c0 + c1 ≤ 2 * cm) := by
              intro hle
              have : (c0 : ℝ) + (c1 : ℝ) ≤ 2 * (cm : ℝ) := by exact_mod_cast hle
              linarith
            exact decide_eq_false hnat
          · simp only [hxk, ↓reduceIte] at hqm'
            have hstrict : (c0 : ℝ) + (c1 : ℝ) ≤ 2 * (cm : ℝ) := by
              have h1 : (N : ℝ) * (16 * δ) ≤ (N : ℝ) * (q1 - q0) :=
                mul_le_mul_of_nonneg_left hgap' (le_of_lt hNpos)
              have h2 : (N : ℝ) * (q1 - δ) ≤ (N : ℝ) * qm :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hNpos)
              linarith
            have hnat : c0 + c1 ≤ 2 * cm := by exact_mod_cast hstrict
            exact decide_eq_true hnat
        have hle_m : ν.toOuterMeasure GoodM ≤
            (ν.map ((Prod.map (fun cm => pref_k ++ [decide (c0 + c1 ≤ 2 * cm)]) id) ∘
              fun v => ((Finset.univ.filter fun i : Fin N => v i = true).card, zeroDevice M)))
              (pref_k1, zeroDevice M) := by
          rw [PMF.toOuterMeasure_apply, PMF.map_apply]
          refine tsum_le_tsum (Pi.le_def.mpr fun v => ?_)
          by_cases hv : v ∈ GoodM
          · rw [Set.indicator_of_mem hv]
            have heq : (pref_k1, zeroDevice M) =
                (pref_k ++ [decide (c0 + c1 ≤ 2 *
                  (Finset.univ.filter fun i : Fin N => v i = true).card)], zeroDevice M) := by
              rw [hgood_eq v hv, hpk1]
            simp only [Function.comp_apply, Prod.map_apply, id_eq, heq, ↓reduceIte, le_rfl]
          · rw [Set.indicator_of_notMem hv]; exact bot_le
        have hle_real := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_m
        exact le_trans (htail_good false mid_k) hle_real
      have hprev := ih (by omega)
      have hprod_le :
          (μk (pref_k, zeroDevice M)).toReal *
            (ProbOracleComp.runWith (qHandler M) (step pref_k) (zeroDevice M)
              (pref_k1, zeroDevice M)).toReal ≤
          (∑' r, μk r * ProbOracleComp.runWith (qHandler M) (step r.1) r.2
            (pref_k1, zeroDevice M)).toReal := by
        rw [← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (by
          rw [← PMF.bind_apply]; exact PMF.apply_ne_top _ _) hsingle
      have ha0 : 0 ≤ 1 - (k : ℝ) * ε := by
        have hkn : (k : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (show k ≤ n + 2 by omega)
        have h1 : (k : ℝ) * ε ≤ ((n : ℝ) + 2) * (1 / (2 * ((n : ℝ) + 2))) :=
          mul_le_mul hkn hε_le hε_nonneg (by positivity)
        have h2 : ((n : ℝ) + 2) * (1 / (2 * ((n : ℝ) + 2))) = 1 / 2 := by
          field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity]
        linarith
      have hb0 : 0 ≤ 1 - ε := by
        have : ε ≤ 1 / 4 := le_trans hε_le (by
          have : (4 : ℝ) ≤ 2 * ((n : ℝ) + 2) := by linarith
          exact one_div_le_one_div_of_le (by positivity) this)
        linarith
      have hmul_lb : (1 - (k : ℝ) * ε) * (1 - ε) ≤
          (μk (pref_k, zeroDevice M)).toReal *
            (ProbOracleComp.runWith (qHandler M) (step pref_k) (zeroDevice M)
              (pref_k1, zeroDevice M)).toReal :=
        mul_le_mul hprev hstep_prob hb0 ENNReal.toReal_nonneg
      have halg : 1 - ((k + 1 : ℕ) : ℝ) * ε ≤ (1 - (k : ℝ) * ε) * (1 - ε) := by
        push_cast
        have : 0 ≤ (k : ℝ) * ε * ε := by positivity
        nlinarith
      exact le_trans (le_trans halg hmul_lb) hprod_le
  -- Now lower-bound the outer two `sampleCount` steps and combine with `hloop_good`.
  rw [ProbOracleComp.runWith_bind,
    runWith_sampleCount F (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls true (List.replicate n false))
      (hwF_le true _ (List.length_replicate)) N, PMF.map_bind, PMF.bind_map]
  simp only [Function.comp_def]
  let ν0 := PMF.iid (F.evalBit (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls true (List.replicate n false))) N
  let ν1 := PMF.iid (F.evalBit (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls false (List.replicate n false))) N
  let G0 := { v : Fin N → Bool |
    |((Finset.univ.filter fun i : Fin N => v i = true).card : ℝ) - (N : ℝ) * q0| < (N : ℝ) * δ }
  let G1 := { v : Fin N → Bool |
    |((Finset.univ.filter fun i : Fin N => v i = true).card : ℝ) - (N : ℝ) * q1| < (N : ℝ) * δ }
  have h1n_nonneg : 0 ≤ 1 - (n : ℝ) * ε := by
    have h1 : (n : ℝ) * ε ≤ ((n : ℝ) + 2) * (1 / (2 * ((n : ℝ) + 2))) :=
      mul_le_mul (by linarith) hε_le hε_nonneg (by positivity)
    have h2 : ((n : ℝ) + 2) * (1 / (2 * ((n : ℝ) + 2))) = 1 / 2 := by
      field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity]
    linarith
  have hinner (v0 : Fin N → Bool) (hv0 : v0 ∈ G0) :
      ENNReal.ofReal ((1 - ε) * (1 - (n : ℝ) * ε)) ≤
        ((ProbOracleComp.runWith (qHandler M)
          (sampleCount F M (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls false (List.replicate n false)) N >>=
            fun c1 => extLoop F M N x
              (Finset.univ.filter fun i : Fin N => v0 i = true).card c1 n)
          (zeroDevice M)).map Prod.fst) (List.ofFn xStar) := by
    rw [ProbOracleComp.runWith_bind,
      runWith_sampleCount F (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls false (List.replicate n false))
        (hwF_le false _ (List.length_replicate)) N, PMF.map_bind, PMF.bind_map, PMF.bind_apply]
    simp only [Function.comp_apply]
    have hpt (v1 : Fin N → Bool) :
        Set.indicator G1 ν1 v1 * ENNReal.ofReal (1 - (n : ℝ) * ε) ≤
        ν1 v1 * ((ProbOracleComp.runWith (qHandler M)
          (extLoop F M N x
            (Finset.univ.filter fun i : Fin N => v0 i = true).card
            (Finset.univ.filter fun i : Fin N => v1 i = true).card n)
          (zeroDevice M)).map Prod.fst) (List.ofFn xStar) := by
      by_cases hv1 : v1 ∈ G1
      · rw [Set.indicator_of_mem hv1]
        gcongr
        have hlg := hloop_good
          (Finset.univ.filter fun i : Fin N => v0 i = true).card
          (Finset.univ.filter fun i : Fin N => v1 i = true).card hv0 hv1 n le_rfl
        have htake : (List.ofFn xStar).take n = List.ofFn xStar := by
          rw [List.take_of_length_le (by simp)]
        rw [htake] at hlg
        let μLoop := ProbOracleComp.runWith (qHandler M)
          (extLoop F M N x
            (Finset.univ.filter fun i : Fin N => v0 i = true).card
            (Finset.univ.filter fun i : Fin N => v1 i = true).card n)
          (zeroDevice M)
        have hmap_ge : μLoop (List.ofFn xStar, zeroDevice M) ≤
            (μLoop.map Prod.fst) (List.ofFn xStar) :=
          pmf_apply_le_map_fst μLoop (List.ofFn xStar) (zeroDevice M)
        have h1 : ENNReal.ofReal (1 - (n : ℝ) * ε) ≤ μLoop (List.ofFn xStar, zeroDevice M) :=
          (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).mpr hlg
        exact le_trans h1 hmap_ge
      · rw [Set.indicator_of_notMem hv1, zero_mul]; exact bot_le
    calc ENNReal.ofReal ((1 - ε) * (1 - (n : ℝ) * ε))
        = ENNReal.ofReal (1 - ε) * ENNReal.ofReal (1 - (n : ℝ) * ε) := by
          rw [ENNReal.ofReal_mul (by
            have : ε ≤ 1 / 4 := le_trans hε_le (by
              have : (4 : ℝ) ≤ 2 * ((n : ℝ) + 2) := by linarith
              exact one_div_le_one_div_of_le (by positivity) this)
            linarith)]
      _ ≤ ν1.toOuterMeasure G1 * ENNReal.ofReal (1 - (n : ℝ) * ε) := by
          gcongr
          have htop1 : ν1.toOuterMeasure G1 ≠ ⊤ := by
            have h1 : ν1.toOuterMeasure G1 ≤ 1 := by
              calc ν1.toOuterMeasure G1 ≤ ν1.toOuterMeasure Set.univ :=
                  ν1.toOuterMeasure.mono (Set.subset_univ _)
                _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
            exact ne_of_lt (lt_of_le_of_lt h1 ENNReal.one_lt_top)
          exact (ENNReal.ofReal_le_iff_le_toReal htop1).mpr
            (htail_good false (List.replicate n false))
      _ = ∑' v1, Set.indicator G1 ν1 v1 * ENNReal.ofReal (1 - (n : ℝ) * ε) := by
          rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
      _ ≤ _ := tsum_le_tsum (Pi.le_def.mpr hpt)
  let targetPMF : PMF (List Bool) :=
    ν0.bind fun v0 =>
      (ProbOracleComp.runWith (qHandler M)
        (sampleCount F M (mkInp lam ⟨n, B₀⟩ ⟨n, B₁⟩ cls false (List.replicate n false)) N >>=
          fun c1 => extLoop F M N x
            (Finset.univ.filter fun i : Fin N => v0 i = true).card c1 n)
        (zeroDevice M)).map Prod.fst
  change (1 / 2 : ℝ) ≤ (targetPMF (List.ofFn xStar)).toReal
  have houter :
      ENNReal.ofReal ((1 - ε) * ((1 - ε) * (1 - (n : ℝ) * ε))) ≤ targetPMF (List.ofFn xStar) := by
    dsimp only [targetPMF]
    rw [PMF.bind_apply]
    have hε14 : ε ≤ 1 / 4 := le_trans hε_le (by
      have : (4 : ℝ) ≤ 2 * ((n : ℝ) + 2) := by linarith
      exact one_div_le_one_div_of_le (by positivity) this)
    calc ENNReal.ofReal ((1 - ε) * ((1 - ε) * (1 - (n : ℝ) * ε)))
        = ENNReal.ofReal (1 - ε) * ENNReal.ofReal ((1 - ε) * (1 - (n : ℝ) * ε)) :=
          ENNReal.ofReal_mul (by linarith)
      _ ≤ ν0.toOuterMeasure G0 * ENNReal.ofReal ((1 - ε) * (1 - (n : ℝ) * ε)) := by
          gcongr
          have htop0 : ν0.toOuterMeasure G0 ≠ ⊤ := by
            have h1 : ν0.toOuterMeasure G0 ≤ 1 := by
              calc ν0.toOuterMeasure G0 ≤ ν0.toOuterMeasure Set.univ :=
                  ν0.toOuterMeasure.mono (Set.subset_univ _)
                _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
            exact ne_of_lt (lt_of_le_of_lt h1 ENNReal.one_lt_top)
          exact (ENNReal.ofReal_le_iff_le_toReal htop0).mpr
            (htail_good true (List.replicate n false))
      _ = ∑' v0, Set.indicator G0 ν0 v0 * ENNReal.ofReal ((1 - ε) * (1 - (n : ℝ) * ε)) := by
          rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
      _ ≤ _ := tsum_le_tsum (Pi.le_def.mpr fun v0 => by
          by_cases hv0 : v0 ∈ G0
          · rw [Set.indicator_of_mem hv0]
            gcongr
            exact hinner v0 hv0
          · rw [Set.indicator_of_notMem hv0, zero_mul]; exact bot_le)
  have hreal_final : (1 - ε) * ((1 - ε) * (1 - (n : ℝ) * ε)) ≤
    (targetPMF (List.ofFn xStar)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top targetPMF (List.ofFn xStar))).mp houter
  have hhalf : (1 / 2 : ℝ) ≤ (1 - ε) * ((1 - ε) * (1 - (n : ℝ) * ε)) := by
    have hε14 : ε ≤ 1 / 4 := le_trans hε_le (by
      have : (4 : ℝ) ≤ 2 * ((n : ℝ) + 2) := by linarith
      exact one_div_le_one_div_of_le (by positivity) this)
    have h1 : 1 - ((n : ℝ) + 1) * ε ≤ (1 - ε) * (1 - (n : ℝ) * ε) := by
      have : 0 ≤ (n : ℝ) * ε * ε := by positivity
      nlinarith
    have h2 : 1 - ((n : ℝ) + 2) * ε ≤ (1 - ε) * (1 - ((n : ℝ) + 1) * ε) := by
      have : 0 ≤ ((n : ℝ) + 1) * ε * ε := by positivity
      nlinarith
    have h3 : (1 - ε) * (1 - ((n : ℝ) + 1) * ε) ≤ (1 - ε) * ((1 - ε) * (1 - (n : ℝ) * ε)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : ((n : ℝ) + 2) * ε ≤ 1 / 2 := by
      calc ((n : ℝ) + 2) * ε ≤ ((n : ℝ) + 2) * (1 / (2 * ((n : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hε_le (by positivity)
        _ = 1 / 2 := by field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity]
    linarith
  exact le_trans hhalf hreal_final


end Papers.arxiv_2506_19542
