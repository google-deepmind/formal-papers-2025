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

public import Papers.arxiv_2506_19542.Complexity
public import Papers.arxiv_2506_19542.CircuitGadgets
public import Papers.arxiv_2506_19542.DiOMultiCopy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind

/-!
# Shared Probabilistic and Extractor Reduction Helpers for Theorem `thm:main`

This module collects the shared ingredients used in both the classical-encoding and
quantum-encoding cases of Theorem `thm:main` (`main_theorem.tex:23-37`): fixed-width point
circuits `pointCircuitBit`, non-negligibility to infinitely-often inverse-polynomial advantage,
Markov averaging on good masks, XOR shift invariance, and the `i.o.BQP` witness verifier built
from a multi-copy single-point diO extractor.

## Main definitions

* `pointCircuitBit`: canonical `m`-input point circuit of size `s` for `k : BitString m`.

## Main results

* `not_negligible_exists_io_inv_poly`, `markov_good_density`, `sum_xor_shift`,
  `uniformBitString_bind_toReal`: probabilistic and averaging utilities.
* `exists_witnessVerifier_of_extractor`, `mem_ioBQP_of_good_extractor`: turns an extractor
  succeeding on a non-negligible fraction of masks into an `ioBQP` decider for a `PromiseUP`
  problem.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Quantum
open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ### Fixed-Width Point Circuits -/

private def castCircuit {a b m : ℕ} (h : a = b) (c : Circuit Boolean.signature a m) :
    Circuit Boolean.signature b m := h ▸ c

private theorem size_castCircuit {a b m : ℕ} (h : a = b) (c : Circuit Boolean.signature a m) :
    (castCircuit h c).size = c.size := by
  subst h; rfl

private theorem eval_castCircuit {a b m : ℕ} (h : a = b) (c : Circuit Boolean.signature a m)
    (x : BitString b) :
    (castCircuit h c).eval Boolean.interpretation x =
      c.eval Boolean.interpretation (x ∘ Fin.cast h) := by
  subst h; rfl

/-- Canonical point circuit for `k : BitString m` with exact input width `m` and target size `s`. -/
noncomputable def pointCircuitBit {m : ℕ} (k : BitString m) (s : ℕ) :
    Circuit Boolean.signature m 1 :=
  castCircuit List.length_ofFn (pointCircuit (List.ofFn k) s)

/-- `pointCircuitBit k s` has exact size `s` whenever `sMin m ≤ s`. -/
theorem size_pointCircuitBit {m : ℕ} (k : BitString m) {s : ℕ} (hs : sMin m ≤ s) :
    (pointCircuitBit k s).size = s := by
  rw [pointCircuitBit, size_castCircuit, size_pointCircuit (by simpa [List.length_ofFn] using hs)]

/-- `pointCircuitBit k s` evaluates to `true` on `z` iff `z = k`. -/
theorem eval_pointCircuitBit {m : ℕ} (k : BitString m) (s : ℕ) (z : BitString m) :
    (pointCircuitBit k s).eval Boolean.interpretation z 0 = decide (z = k) := by
  rw [pointCircuitBit, eval_castCircuit, eval_pointCircuit, Bool.eq_iff_iff, decide_eq_true_eq,
    decide_eq_true_eq]
  constructor
  · intro h
    funext i
    have hget := congrArg (fun l => l[i.val]?) h
    simp only [List.getElem?_ofFn, List.length_ofFn, i.isLt, ↓reduceDIte, Function.comp_apply,
      Fin.cast_mk, Option.some.injEq] at hget
    exact hget
  · intro h
    subst h
    refine List.ext_getElem (by simp) fun j hj1 hj2 => by simp

/-- As a `BoolCircuit`, `⟨m, pointCircuitBit k s⟩` equals
`⟨(List.ofFn k).length, pointCircuit (List.ofFn k) s⟩`. -/
theorem boolCircuit_pointCircuitBit {m : ℕ} (k : BitString m) (s : ℕ) :
    (⟨m, pointCircuitBit k s⟩ : BoolCircuit) =
      ⟨(List.ofFn k).length, pointCircuit (List.ofFn k) s⟩ := by
  have h : ∀ {a b : ℕ} (hab : b = a) (c : Circuit Boolean.signature b 1),
      (⟨a, castCircuit hab c⟩ : BoolCircuit) = ⟨b, c⟩ := by
    intro a b hab c; subst hab; rfl
  exact h List.length_ofFn _

/-! ### Elementary Probability, XOR Bijection, and Non-Negligibility Helpers -/

/-- If `fun lam => Real.toNNReal |a lam - b lam|` is not negligible, then there is a polynomial `p`
such that either `a lam - b lam ≥ 1 / (p(lam) + 1)` infinitely often or `b lam - a lam ≥ 1 /
(p(lam) + 1)` infinitely often. -/
theorem not_negligible_exists_io_inv_poly {a b : ℕ → ℝ}
    (h : ¬ Negligible fun lam => Real.toNNReal |a lam - b lam|) :
    ∃ p : Polynomial ℕ,
      (∀ N : ℕ, ∃ lam ≥ N, 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤ a lam - b lam) ∨
      (∀ N : ℕ, ∃ lam ≥ N, 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤ b lam - a lam) := by
  classical
  rw [negligible_iff] at h
  push Not at h
  obtain ⟨k, δ, hδ_pos, hio⟩ := h
  obtain ⟨c, hc⟩ := exists_nat_gt (1 / (δ : ℝ))
  let p : Polynomial ℕ := Polynomial.C (c + 1) * Polynomial.X ^ k
  have hio_abs : ∀ N : ℕ, ∃ lam ≥ N, 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤ |a lam - b lam| := by
    intro N
    obtain ⟨lam, hlam, hge⟩ := hio (max N 1)
    refine ⟨lam, le_trans (le_max_left N 1) hlam, ?_⟩
    have hlam1 : 1 ≤ lam := le_trans (le_max_right N 1) hlam
    have hgeR : (δ : ℝ) ≤ (lam : ℝ) ^ k * |a lam - b lam| := by
      have h1 : (δ : ℝ) ≤ ((lam : ℝ≥0) ^ k * Real.toNNReal |a lam - b lam| : ℝ≥0) := by
        exact_mod_cast hge
      rwa [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
        Real.coe_toNNReal _ (abs_nonneg _)] at h1
    have hpos_lk : (0 : ℝ) < (lam : ℝ) ^ k := by positivity
    have hδ_posR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ_pos
    have hinv : 1 / ((c + 1 : ℝ) * (lam : ℝ) ^ k + 1) ≤ (δ : ℝ) / (lam : ℝ) ^ k := by
      rw [div_le_div_iff₀ (by positivity) hpos_lk]
      have h1 : 1 ≤ (c : ℝ) * (δ : ℝ) := by
        have := (div_lt_iff₀ hδ_posR).mp hc
        linarith
      have hlk1 : (1 : ℝ) ≤ (lam : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hlam1)
      nlinarith
    have hdiv : (δ : ℝ) / (lam : ℝ) ^ k ≤ |a lam - b lam| :=
      (div_le_iff₀ hpos_lk).mpr (by linarith)
    have hp_val : ((p.eval lam : ℕ) : ℝ) + 1 = (c + 1 : ℝ) * (lam : ℝ) ^ k + 1 := by
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      push_cast; ring
    rw [hp_val]
    exact le_trans hinv hdiv
  refine ⟨p, ?_⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨N1, hN1⟩, ⟨N2, hN2⟩⟩
  obtain ⟨lam, hlam, habs⟩ := hio_abs (max N1 N2)
  have h1 := hN1 lam (le_trans (le_max_left N1 N2) hlam)
  have h2 := hN2 lam (le_trans (le_max_right N1 N2) hlam)
  rcases le_abs.mp habs with hpos | hneg
  · linarith
  · linarith

/-- Markov averaging bound (`main_theorem.tex:137-144`): if `f : BitString m → ℝ` is bounded above
by `1` and has uniform expectation `≥ 2 * τ`, then at least a `τ` fraction of strings satisfy
`f v ≥ τ`. -/
theorem markov_good_density {m : ℕ} {f : BitString m → ℝ} {τ : ℝ}
    (hf1 : ∀ v, f v ≤ 1) (hτ0 : 0 ≤ τ)
    (havg : 2 * τ ≤ (1 / (2 ^ m : ℝ)) * ∑ v : BitString m, f v) :
    τ ≤ ((Finset.univ.filter fun v : BitString m => τ ≤ f v).card : ℝ) / (2 ^ m : ℝ) := by
  set G := Finset.univ.filter fun v : BitString m => τ ≤ f v
  set B := Finset.univ.filter fun v : BitString m => ¬ (τ ≤ f v)
  have hpart : ∑ v : BitString m, f v = (∑ v ∈ G, f v) + ∑ v ∈ B, f v :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : BitString m => τ ≤ f v) f).symm
  have hG : ∑ v ∈ G, f v ≤ (G.card : ℝ) := by
    calc ∑ v ∈ G, f v ≤ ∑ _v ∈ G, (1 : ℝ) := Finset.sum_le_sum fun v _ => hf1 v
      _ = (G.card : ℝ) := by simp
  have hB : ∑ v ∈ B, f v ≤ (B.card : ℝ) * τ := by
    calc ∑ v ∈ B, f v ≤ ∑ _v ∈ B, τ := Finset.sum_le_sum fun v hv =>
          le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hv).2)
      _ = (B.card : ℝ) * τ := by simp
  have hcard : (G.card : ℝ) + (B.card : ℝ) = (2 ^ m : ℝ) := by
    have h1 : G.card + B.card = Fintype.card (BitString m) :=
      Finset.card_filter_add_card_filter_not _
    have h2 : Fintype.card (BitString m) = 2 ^ m := by
      simp [BitString]
    exact_mod_cast h1.trans h2
  have hB_le : (B.card : ℝ) ≤ (2 ^ m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) G.card]
  have hpow_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsum_le : ∑ v : BitString m, f v ≤ (G.card : ℝ) + (2 ^ m : ℝ) * τ := by
    nlinarith [hpart, hG, hB, hB_le, hτ0]
  have hmul : 2 * τ * (2 ^ m : ℝ) ≤ ∑ v : BitString m, f v := by
    have := mul_le_mul_of_nonneg_left havg (le_of_lt hpow_pos)
    have hcancel : (2 ^ m : ℝ) * (1 / (2 ^ m : ℝ) * ∑ v : BitString m, f v) =
        ∑ v : BitString m, f v := by field_simp [hpow_pos.ne']
    linarith
  rw [le_div_iff₀ hpow_pos]
  linarith

/-- Bitwise XOR shift `v ↦ (fun i => xor (w i) (v i))` is an involution on `BitString m`, so
uniform expectations over `BitString m` are shift-invariant. -/
theorem sum_xor_shift {m : ℕ} (w : BitString m) (f : BitString m → ℝ) :
    (∑ v : BitString m, f (fun i => xor (w i) (v i))) = ∑ k : BitString m, f k := by
  let e : BitString m ≃ BitString m :=
    { toFun := fun v i => xor (w i) (v i)
      invFun := fun v i => xor (w i) (v i)
      left_inv := fun v => funext fun i => by cases hw : w i <;> cases hv : v i <;> simp [hw, hv]
      right_inv := fun v => funext fun i => by cases hw : w i <;> cases hv : v i <;> simp [hw, hv] }
  exact Equiv.sum_comp e f

/-- Uniform expectation of a Boolean kernel on `BitString m` expressed as a finite average. -/
theorem uniformBitString_bind_toReal {m : ℕ} (k : BitString m → PMF Bool) :
    (((PMF.uniformOfFintype (BitString m)).bind k) true).toReal =
      (1 / (2 ^ m : ℝ)) * ∑ v : BitString m, (k v true).toReal := by
  rw [PMF.bind_apply, tsum_fintype]
  have hne : ∀ v ∈ (Finset.univ : Finset (BitString m)),
      PMF.uniformOfFintype (BitString m) v * k v true ≠ ⊤ := fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [ENNReal.toReal_sum hne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  push_cast
  rfl

/-- Bitwise XOR of two bit lists of equal length is classical polynomial-time computable. -/
theorem computableInPolyTime_zipWith_xor :
    ComputableInPolyTime (fun p : List Bool × List Bool => List.zipWith xor p.1 p.2)
      (encPair encBits encBits) encBits := by
  have hp1 := (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.fst encBits encBits)
  have hp2 := (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.snd encBits encBits)
  have hzip := (ComputableInPolyTime.zip encBool encBool).comp (hp1.prod hp2)
  have hxor : ComputableInPolyTime (fun q : Bool × Bool => xor q.1 q.2)
      (encPair encBool encBool) encBool := by
    have ha := ComputableInPolyTime.fst encBool encBool
    have hb := ComputableInPolyTime.snd encBool encBool
    exact poly_congr (ha.ite' (ComputableInPolyTime.bool_not.comp hb) hb)
      (fun q => by cases q.1 <;> cases h2 : q.2 <;> simp [h2])
  have hmap := (ComputableInPolyTime.map hxor).comp hzip
  have hbits := (bits_encList_polyTime encBool).2.comp hmap
  refine poly_congr hbits fun p => ?_
  dsimp only [Function.comp_apply]
  rcases p with ⟨a, b⟩
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys => simp [ih ys]

/-- Construct the one-sided QPT witness-verifying algorithm `C_alg` from a multi-copy extractor
`Ext` taking `(lam, (Zbase, (Vbase(lam, x, v), [])))`, verifier `M`, witness length `m`, and
`Vbase` circuit builder (`main_theorem.tex:154-166`). -/
theorem exists_witnessVerifier_of_extractor
    {m : ℕ → ℕ} (hm_pt : ComputableInPolyTime m encUnary encUnary)
    {M : List Bool × List Bool → Bool}
    (hM_pt : ComputableInPolyTime M (encPair encBits encBits) encBool)
    {Vbase : (lam : ℕ) → List Bool → List Bool → Circuit Boolean.signature (m lam) 1}
    (hVbase_pt : ComputableInPolyTime
      (fun p : List Bool × List Bool => (⟨m p.1.length, Vbase p.1.length p.1 p.2⟩ : BoolCircuit))
      (encPair encBits encBits) (Boolean.encCircuit 1))
    (Ext : ClassicalQPT) :
    ∃ Q : ClassicalQPT,
      ∀ (x : List Bool),
        let lam := x.length
        Q.acceptProb x =
          (1 / (2 ^ m lam : ℝ)) * ∑ v : BitString (m lam),
            ((Ext.eval (encPair encUnary
              (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
              (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
                (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).map
              (fun z => decide (z.length = m lam) &&
                M (x, List.zipWith xor (List.ofFn v) z)) true).toReal := by
  let EDiO := encPair encUnary
    (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
  have hprep : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        EDiO (p.1.length, (⟨m p.1.length, zeroCircuit (m p.1.length) (sMin (m p.1.length))⟩,
          (⟨m p.1.length, Vbase p.1.length p.1 p.2⟩, []))))
      (encPair encBits encBits) encBits := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hlam := ComputableInPolyTime.length_bits.comp hx
    have hm_x := hm_pt.comp hlam
    have hZbase := computableInPolyTime_zeroCircuit.comp
      (hm_x.prod (computableInPolyTime_sMin.comp hm_x))
    exact ComputableInPolyTime.encoding_comp
      (hlam.prod (ComputableInPolyTime.encoding_comp
        (hZbase.prod (ComputableInPolyTime.encoding_comp (hVbase_pt.prod (.const []))))))
  obtain ⟨cP, dP, hpbP⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp hprep)
  obtain ⟨cE, dE, hpbE⟩ := exists_poly_bound Ext.polyTime_width
  obtain ⟨cm, dm, hpbm⟩ := exists_poly_bound hm_pt
  let W (L : ℕ) : ℕ :=
    cE * (cP * (2 * L + 1 + cm * (L + 1) ^ dm + 1) ^ dP + 1) ^ dE
  have hW : ComputableInPolyTime W encUnary encUnary := by
    have hL := ComputableInPolyTime.id' (encIn := encUnary)
    have hmB := (ComputableInPolyTime.const cm).unary_mul'
      ((ComputableInPolyTime.unary_pow dm).comp (hL.unary_add' (.const 1)))
    have harg := (((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
      (hmB.unary_add' (.const 1))
    exact (ComputableInPolyTime.const cE).unary_mul'
      ((ComputableInPolyTime.unary_pow dE).comp
        (((ComputableInPolyTime.const cP).unary_mul'
          ((ComputableInPolyTime.unary_pow dP).comp harg)).unary_add' (.const 1)))
  let prog (x : List Bool) : WordOracleComp DeviceOp (List Bool) := do
    let v ← ProbOracleComp.sample (BitString.sampleList (m x.length))
    let inp := EDiO (x.length, (⟨m x.length, zeroCircuit (m x.length) (sMin (m x.length))⟩,
      (⟨m x.length, Vbase x.length x v⟩, [])))
    let z ← shiftProgram 0 (Ext.width inp.length) (Ext.program inp)
    pure [decide (z.length = m x.length) && M (x, List.zipWith xor v z)]
  have hprog : IsOraclePPTOn (Operation := DeviceOp) encBits encBits prog := by
    have hlam := ComputableInPolyTime.length_bits
    have hsamp : IsOraclePPTOn (Operation := DeviceOp) encBits encBits
        (fun x : List Bool => ProbOracleComp.sample (BitString.sampleList (m x.length))) :=
      (hm_pt.comp hlam).sampleList.isOraclePPTOn
    have hrun : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encBits) encBits
        (fun p : List Bool × List Bool =>
          let inp := EDiO (p.1.length,
            (⟨m p.1.length, zeroCircuit (m p.1.length) (sMin (m p.1.length))⟩,
            (⟨m p.1.length, Vbase p.1.length p.1 p.2⟩, [])))
          shiftProgram 0 (Ext.width inp.length) (Ext.program inp)) :=
      isOraclePPTOn_shiftProgram Ext.oraclePPT hprep (.const 0)
        (Ext.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hprep))
    have hpost : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × List Bool =>
          [decide (r.2.length = m r.1.1.length) && M (r.1.1, List.zipWith xor r.1.2 r.2)])
        (encPair (encPair encBits encBits) encBits) encBits := by
      have hr1 := ComputableInPolyTime.fst (encPair encBits encBits) encBits
      have hz := ComputableInPolyTime.snd (encPair encBits encBits) encBits
      have hx := (ComputableInPolyTime.fst encBits encBits).comp hr1
      have hv := (ComputableInPolyTime.snd encBits encBits).comp hr1
      have hlenEq : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × List Bool => decide (r.2.length = m r.1.1.length))
          (encPair (encPair encBits encBits) encBits) encBool :=
        ComputableInPolyTime.beq (ComputableInPolyTime.length_bits.comp hz)
          (hm_pt.comp (ComputableInPolyTime.length_bits.comp hx))
      have hxor := computableInPolyTime_zipWith_xor.comp (hv.prod hz)
      have hM' := hM_pt.comp (hx.prod hxor)
      have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
      exact hsing.comp (hlenEq.bool_and' hM')
    exact hsamp.bind_with
      ((hrun.map_with (f := fun p z =>
        [decide (z.length = m p.1.length) && M (p.1, List.zipWith xor p.2 z)]) hpost).congr
        fun _ _ _ _ => by simp only [map_eq_bind_pure_comp, Function.comp_def])
  obtain ⟨Q, hQ⟩ := exists_classicalQPT_ofOraclePPTOn W hW prog hprog
  refine ⟨Q, fun x => ?_⟩
  set lam := x.length
  have hQx : Q.eval x =
      (ProbOracleComp.runWith (qHandler (W x.length)) (prog x)
        (zeroDevice (W x.length))).map Prod.fst := by
    simpa only [encBits, Function.Embedding.coe_refl, id_eq] using hQ x
  rw [ClassicalQPT.acceptProb_eq, ClassicalQPT.evalBit_eq, hQx]
  dsimp only [prog]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, PMF.map_bind,
    PMF.bind_map, BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
  have hstep (v : BitString (m lam)) :
      ((ProbOracleComp.runWith (qHandler (W lam))
        (shiftProgram 0 (Ext.width (EDiO (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
            (⟨m lam, Vbase lam x (List.ofFn v)⟩, [])))).length)
          (Ext.program (EDiO (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
            (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))) >>= fun z =>
          pure [decide (z.length = m lam) && M (x, List.zipWith xor (List.ofFn v) z)])
        (zeroDevice (W lam))).map Prod.fst).map (fun w => w.headD false) =
      (Ext.eval (EDiO (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
        (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).map
        (fun z => decide (z.length = m lam) && M (x, List.zipWith xor (List.ofFn v) z)) := by
    have hm_le : m lam ≤ cm * (lam + 1) ^ dm := by
      have := hpbm lam; simpa [encUnary_apply] using this
    have hlen_xv : (encPair encBits encBits (x, List.ofFn v)).length ≤
        2 * lam + 1 + cm * (lam + 1) ^ dm := by
      simp only [length_encPair, encBits, Function.Embedding.coe_refl, id_eq, List.length_ofFn]
      omega
    have hlen_inp : (EDiO (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
        (⟨m lam, Vbase lam x (List.ofFn v)⟩, [])))).length ≤
        cP * (2 * lam + 1 + cm * (lam + 1) ^ dm + 1) ^ dP := by
      have h1 := hpbP (x, List.ofFn v)
      simp only [Function.comp_apply] at h1
      exact le_trans h1 (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (by omega) dP))
    have hwE_le : Ext.width (EDiO (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
        (⟨m lam, Vbase lam x (List.ofFn v)⟩, [])))).length ≤ W lam := by
      have h1 := hpbE (EDiO (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
        (⟨m lam, Vbase lam x (List.ofFn v)⟩, [])))).length
      simp only [encUnary_apply, List.length_replicate] at h1
      exact le_trans h1 (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by omega) dE))
    rw [ProbOracleComp.runWith_bind]
    simp_rw [ProbOracleComp.runWith_pure]
    rw [PMF.map_bind, PMF.map_bind]
    simp_rw [pmf_map_pure]
    dsimp only [Function.comp_apply, List.headD_cons]
    change (ProbOracleComp.runWith (qHandler (W lam)) _ (zeroDevice (W lam))).bind
        (PMF.pure ∘ fun r : List Bool × DeviceState (W lam) Unit Unit =>
          decide (r.1.length = m lam) && M (x, List.zipWith xor (List.ofFn v) r.1)) = _
    rw [PMF.bind_pure_comp,
      show (fun r : List Bool × DeviceState (W lam) Unit Unit =>
        decide (r.1.length = m lam) && M (x, List.zipWith xor (List.ofFn v) r.1)) =
        (fun z => decide (z.length = m lam) && M (x, List.zipWith xor (List.ofFn v) z)) ∘ Prod.fst
        from rfl,
      ← PMF.map_comp, runWith_shiftProgram_zero_classical Ext _ hwE_le]
  have hcongr :
      ((PMF.uniformOfFintype (BitString (m lam))).bind fun v =>
        ((ProbOracleComp.runWith (qHandler (W lam))
          (shiftProgram 0 (Ext.width (EDiO (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
              (⟨m lam, Vbase lam x (List.ofFn v)⟩, [])))).length)
            (Ext.program (EDiO (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
              (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))) >>= fun z =>
            pure [decide (z.length = m lam) && M (x, List.zipWith xor (List.ofFn v) z)])
          (zeroDevice (W lam))).map Prod.fst).map (fun w => w.headD false)) =
      ((PMF.uniformOfFintype (BitString (m lam))).bind fun v =>
        (Ext.eval (EDiO (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
          (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).map
          (fun z => decide (z.length = m lam) && M (x, List.zipWith xor (List.ofFn v) z))) := by
    congr 1; funext v; exact hstep v
  exact (congrArg (fun μ => (μ true).toReal) hcongr).trans (uniformBitString_bind_toReal _)

/-- Soundness and completeness bridge: if for infinitely many `lam`, every `x ∈ P.yes ∩ {0,1}^lam`
has at least a `1 / (4 * (p(lam) + 1))` fraction of `v : BitString (m lam)` on which `Ext` finds
the unique differing point `w* ⊕ v` with probability `≥ 1 / 2`, then `P ∈ ioBQP`. -/
theorem mem_ioBQP_of_good_extractor
    {P : PromiseProblem (List Bool)} {m_poly : Polynomial ℕ}
    {M : List Bool × List Bool → Bool}
    (hM_pt : ComputableInPolyTime M (encPair encBits encBits) encBool)
    (hP_no : ∀ x ∈ P.no, ∀ w : BitString (m_poly.eval x.length), M (x, List.ofFn w) = false)
    {Vbase : (lam : ℕ) → List Bool → List Bool → Circuit Boolean.signature (m_poly.eval lam) 1}
    (hVbase_ev : ∀ lam (x v : List Bool) (z : BitString (m_poly.eval lam)),
      x.length = lam → v.length = m_poly.eval lam →
      (Vbase lam x v).eval Boolean.interpretation z 0 =
        M (x, List.ofFn fun i : Fin (m_poly.eval lam) => xor (v.getD i.val false) (z i)))
    (hVbase_pt : ComputableInPolyTime
      (fun p : List Bool × List Bool => (⟨m_poly.eval p.1.length, Vbase p.1.length p.1 p.2⟩ :
        BoolCircuit)) (encPair encBits encBits) (Boolean.encCircuit 1))
    (Ext : ClassicalQPT) (p : Polynomial ℕ)
    (hgood : ∀ N : ℕ, ∃ lam ≥ N, ∀ x ∈ P.yes, x.length = lam →
      1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) ≤
        ((Finset.univ.filter fun v : BitString (m_poly.eval lam) =>
          (1 / 2 : ℝ) ≤
            ((Ext.eval (encPair encUnary
              (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
              (lam, (⟨m_poly.eval lam, zeroCircuit (m_poly.eval lam) (sMin (m_poly.eval lam))⟩,
                (⟨m_poly.eval lam, Vbase lam x (List.ofFn v)⟩, []))))).toOuterMeasure
              { z | ∃ u : BitString (m_poly.eval lam), z = List.ofFn u ∧
                (zeroCircuit (m_poly.eval lam) (sMin (m_poly.eval lam))).eval
                  Boolean.interpretation u 0 ≠
                (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u 0 }).toReal).card : ℝ) /
        (2 ^ m_poly.eval lam : ℝ)) :
    P ∈ ioBQP := by
  let m (lam : ℕ) : ℕ := m_poly.eval lam
  have hm_pt : ComputableInPolyTime m encUnary encUnary := computableInPolyTime_poly_eval m_poly
  obtain ⟨Q, hQ⟩ := exists_witnessVerifier_of_extractor hm_pt hM_pt hVbase_pt Ext
  let r : Polynomial ℕ := Polynomial.C 8 * (p + 1)
  refine ioBQP_of_one_sided_inv_poly Q r fun N => ?_
  obtain ⟨lam, hlam, hgood_lam⟩ := hgood N
  refine ⟨lam, hlam, ?_, ?_⟩
  · intro x hx hxlen
    rw [hQ x, hxlen]
    set G := Finset.univ.filter fun v : BitString (m lam) =>
      (1 / 2 : ℝ) ≤
        ((Ext.eval (encPair encUnary
          (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
          (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
            (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).toOuterMeasure
          { z | ∃ u : BitString (m lam), z = List.ofFn u ∧
            (zeroCircuit (m lam) (sMin (m lam))).eval Boolean.interpretation u 0 ≠
            (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u 0 }).toReal
    have hterm_ge (v : BitString (m lam)) (hv : v ∈ G) :
        (1 / 2 : ℝ) ≤
          ((Ext.eval (encPair encUnary
            (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
            (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
              (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).map
            (fun z => decide (z.length = m lam) && M (x, List.zipWith xor (List.ofFn v) z))
            true).toReal := by
      have hv_ge : (1 / 2 : ℝ) ≤ _ := (Finset.mem_filter.mp hv).2
      set μ := Ext.eval (encPair encUnary
        (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
        (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
          (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))
      have hle_m : μ.toOuterMeasure
          { z | ∃ u : BitString (m lam), z = List.ofFn u ∧
            (zeroCircuit (m lam) (sMin (m lam))).eval Boolean.interpretation u 0 ≠
            (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u 0 } ≤
          (μ.map (fun z => decide (z.length = m lam) && M (x, List.zipWith xor (List.ofFn v) z)))
            true := by
        rw [PMF.toOuterMeasure_apply, PMF.map_apply]
        refine tsum_le_tsum (Pi.le_def.mpr fun z => ?_)
        by_cases hz : z ∈ { z | ∃ u : BitString (m lam), z = List.ofFn u ∧
            (zeroCircuit (m lam) (sMin (m lam))).eval Boolean.interpretation u 0 ≠
            (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u 0 }
        · rw [Set.indicator_of_mem hz]
          rcases hz with ⟨u, rfl, hne⟩
          have hz0 : (zeroCircuit (m lam) (sMin (m lam))).eval Boolean.interpretation u 0 = false :=
            eval_zeroCircuit (m lam) (sMin (m lam)) u
          have hv1 : (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u 0 = true := by
            rw [hz0] at hne; exact Bool.eq_true_of_not_eq_false (Ne.symm hne)
          rw [hVbase_ev lam x (List.ofFn v) u hxlen (List.length_ofFn)] at hv1
          have hzip_eq : List.zipWith xor (List.ofFn v) (List.ofFn u) =
              List.ofFn (fun i : Fin (m lam) => xor ((List.ofFn v).getD i.val false) (u i)) := by
            refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
            simp only [List.getElem_zipWith, List.getElem_ofFn, List.getD_eq_getElem?_getD,
              List.getElem?_ofFn, show j < m lam by simpa using hj1, ↓reduceDIte, Option.getD_some]
          rw [hzip_eq, hv1]
          simp
        · rw [Set.indicator_of_notMem hz]; exact zero_le
      exact le_trans hv_ge (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_m)
    have hsum_ge : (G.card : ℝ) * (1 / 2) ≤
        ∑ v : BitString (m lam),
          ((Ext.eval (encPair encUnary
            (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
            (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
              (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).map
            (fun z => decide (z.length = m lam) && M (x, List.zipWith xor (List.ofFn v) z))
            true).toReal := by
      calc (G.card : ℝ) * (1 / 2)
          = ∑ _v ∈ G, (1 / 2 : ℝ) := by simp
        _ ≤ ∑ v ∈ G, _ := Finset.sum_le_sum fun v hv => hterm_ge v hv
        _ ≤ ∑ v : BitString (m lam), _ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    have havg_ge : ((G.card : ℝ) / (2 ^ m lam : ℝ)) * (1 / 2) ≤
        (1 / (2 ^ m lam : ℝ)) * ∑ v : BitString (m lam),
          ((Ext.eval (encPair encUnary
            (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
            (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
              (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).map
            (fun z => decide (z.length = m lam) && M (x, List.zipWith xor (List.ofFn v) z))
            true).toReal := by
      have h1 := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (2 ^ m lam : ℝ))
      have heq : ((G.card : ℝ) / (2 ^ m lam : ℝ)) * (1 / 2) =
          (1 / (2 ^ m lam : ℝ)) * ((G.card : ℝ) * (1 / 2)) := by ring
      linarith
    have hG_ge := hgood_lam x hx hxlen
    have hr_val : 1 / (((r.eval lam : ℕ) : ℝ) + 1) ≤
        (1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1))) * (1 / 2) := by
      have hr_eq : ((r.eval lam : ℕ) : ℝ) + 1 = 8 * (((p.eval lam : ℕ) : ℝ) + 1) + 1 := by
        simp only [r, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
          Polynomial.eval_one]
        push_cast; ring
      rw [hr_eq]
      have : (1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1))) * (1 / 2) =
          1 / (8 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
        rw [one_div_mul_one_div]; congr 1; ring
      rw [this]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  · intro x hx hxlen
    rw [hQ x, hxlen]
    have hzero_term (v : BitString (m lam)) :
        ((Ext.eval (encPair encUnary
          (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
          (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
            (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).map
          (fun z => decide (z.length = m lam) && M (x, List.zipWith xor (List.ofFn v) z))
          true).toReal = 0 := by
      have hpmf0 : ((Ext.eval (encPair encUnary
            (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
            (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
              (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).map
          (fun z => decide (z.length = m lam) && M (x, List.zipWith xor (List.ofFn v) z)))
          true = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro z
        rw [ite_eq_right]
        intro ht
        have hfalse :
            (decide (z.length = m lam) && M (x, List.zipWith xor (List.ofFn v) z)) = false := by
          by_cases hzl : z.length = m lam
          · let w : BitString (m_poly.eval x.length) := fun i =>
              xor (v (Fin.cast (by rw [hxlen]) i))
                (z[i.val]'(by rw [hzl]; change i.val < m_poly.eval lam; rw [← hxlen]; exact i.isLt))
            have hzip : List.zipWith xor (List.ofFn v) z = List.ofFn w := by
              refine List.ext_getElem (by simp [hzl, hxlen, m]) fun j hj1 hj2 => ?_
              simp [w]
            rw [hzip, hP_no x hx w, Bool.and_false]
          · simp [hzl]
        exact Bool.noConfusion (ht.trans hfalse)
      rw [hpmf0, ENNReal.toReal_zero]
    rw [Finset.sum_eq_zero (fun v _ => hzero_term v), mul_zero]

end Papers.arxiv_2506_19542
