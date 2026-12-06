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

public import Papers.arxiv_2506_19542.WeakOWFToOWF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Computational.OneWay.Weak
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# EFID Parallel Amplification and Post-Quantum Distributional One-Way Functions

This module proves the first half of the Goldreich (1990) / Impagliazzo–Luby (1989) reduction from
an `EFIDPair` to a `QuantumOWF`:
1. Parallel repetition (`K(λ) = 8 * (p(λ) + 1)^2`) amplifies statistical distance to `≥ 3 / 4`
   while preserving indistinguishability against all uniform `ClassicalQPT` adversaries.
2. Combining the deterministic coin-tape evaluators of the amplified pair yields a post-quantum
   distributional one-way function family (`DistQuantumOWF`) with statistical inversion error
   `≥ 1 / 4`.
3. Schedule reindexing (`reindex_weakQuantumOWF`) lifts any parameter-indexed post-quantum weak
   one-way family to a `WeakQuantumOWF` on all input lengths.

## Main definitions

* `Papers.arxiv_2506_19542.DistQuantumOWF`: a post-quantum distributional one-way function family
  with constant statistical inversion gap `1 / 4`.

## Main results

* `Papers.arxiv_2506_19542.reindex_weakQuantumOWF`: schedule reindexing for post-quantum weak
  one-way families.
* `Papers.arxiv_2506_19542.EFIDPair.exists_distQuantumOWF`: every `EFIDPair` yields a
  `DistQuantumOWF`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-! ### Schedule Reindexing for Post-Quantum Weak One-Way Families -/

/-- If a parameter-indexed polynomial-time family `core` on input lengths `m(n) ≥ n + 1` satisfies
the post-quantum weak one-way bound `≤ 1 - 1 / q(n)` in the truncated family inversion game, then
`OneWayReindex.reindex m core` is a `WeakQuantumOWF` on all input lengths. -/
theorem reindex_weakQuantumOWF {m : ℕ → ℕ} {core : ℕ → List Bool → List Bool}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hge : ∀ n, n + 1 ≤ m n)
    (hcore : ComputableInPolyTime (fun p : ℕ × List Bool => core p.1 p.2)
      (encPair encUnary encBits) encBits)
    (q : Polynomial ℕ) (hq : ∀ n, 0 < q.eval n)
    (hweak : ∀ A : ClassicalQPT,
      ∀ᶠ n in atTop,
        (((BitString.uniformList (m n)).bind fun x =>
          (A.eval (encPair encUnary encBits (n, core n x))).map fun x' =>
            decide (core n (x'.take (m n)) = core n x)) true).toReal ≤
          1 - 1 / ((q.eval n : ℕ) : ℝ)) :
    Nonempty WeakQuantumOWF := by
  let F := OneWayReindex.reindex m core
  have hF_pt : ComputableInPolyTime F encBits encBits :=
    OneWayReindex.computableInPolyTime_reindex hm hcore
  let dec := Decoder.unary.pair Decoder.bits
  have hdec1 : ComputableInPolyTime (fun z => (dec.decode z).1) encBits encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp dec.computableInPolyTime
  have hdec2 : ComputableInPolyTime (fun z => (dec.decode z).2) encBits encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp dec.computableInPolyTime
  refine ⟨WeakQuantumOWF.of_le F hF_pt q hq fun A => ?_⟩
  let stEnc := encPair encUnary encBits
  let count (z : List Bool) : ℕ := m ((dec.decode z).1 + 1) + 1
  have hcount : ComputableInPolyTime count encBits encUnary :=
    (hm.comp (hdec1.unary_add' (.const 1))).unary_add' (.const 1)
  let init (_ : List Bool) : ℕ × List Bool := (0, [])
  have hinit : ComputableInPolyTime init encBits stEnc :=
    (ComputableInPolyTime.const 0).prod (.const [])
  let prepQuery (p : List Bool × (ℕ × List Bool)) : ProbComp (List Bool × (ℕ × List Bool)) :=
    let n := (dec.decode p.1).1
    let y := (dec.decode p.1).2
    pure (encPair encUnary encBits (p.2.1, OneWayReindex.wrappedImage n y), p.2)
  have hprep : IsPPTOn (encPair encBits stEnc) (encPair encBits stEnc) prepQuery := by
    have hz := ComputableInPolyTime.fst encBits stEnc
    have hst := ComputableInPolyTime.snd encBits stEnc
    have hn := hdec1.comp hz
    have hy := hdec2.comp hz
    have hM := (ComputableInPolyTime.fst encUnary encBits).comp hst
    have hwrap : ComputableInPolyTime
        (fun p : List Bool × (ℕ × List Bool) =>
          OneWayReindex.wrappedImage (dec.decode p.1).1 (dec.decode p.1).2)
        (encPair encBits stEnc) encBits :=
      ComputableInPolyTime.encoding_comp (hn.prod hy)
    have hq0 : ComputableInPolyTime
        (fun p : List Bool × (ℕ × List Bool) =>
          encPair encUnary encBits (p.2.1,
            OneWayReindex.wrappedImage (dec.decode p.1).1 (dec.decode p.1).2))
        (encPair encBits stEnc) encBits :=
      ComputableInPolyTime.encoding_comp (hM.prod hwrap)
    exact (hq0.prod hst).isPPTOn
  let update (p : (List Bool × (ℕ × List Bool)) × List Bool) : ProbComp (ℕ × List Bool) :=
    let n := (dec.decode p.1.1).1
    let y := (dec.decode p.1.1).2
    let st := p.1.2
    let cand := p.2.take (m n)
    pure (st.1 + 1, if core n cand == y then cand else st.2)
  have hupd : IsPPTOn (encPair (encPair encBits stEnc) encBits) stEnc update := by
    let E1 := encPair encBits stEnc
    have h1 := ComputableInPolyTime.fst E1 encBits
    have hz := (ComputableInPolyTime.fst encBits stEnc).comp h1
    have hst := (ComputableInPolyTime.snd encBits stEnc).comp h1
    have hans := ComputableInPolyTime.snd E1 encBits
    have hn := hdec1.comp hz
    have hy := hdec2.comp hz
    have hM := (ComputableInPolyTime.fst encUnary encBits).comp hst
    have hbest := (ComputableInPolyTime.snd encUnary encBits).comp hst
    have hcand : ComputableInPolyTime
        (fun p : (List Bool × (ℕ × List Bool)) × List Bool =>
          p.2.take (m (dec.decode p.1.1).1))
        (encPair E1 encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hans (hm.comp hn)
    have hcore' : ComputableInPolyTime
        (fun p : (List Bool × (ℕ × List Bool)) × List Bool =>
          core (dec.decode p.1.1).1 (p.2.take (m (dec.decode p.1.1).1)))
        (encPair E1 encBits) encBits := hcore.comp (hn.prod hcand)
    have hnext := (ComputableInPolyTime.beq hcore' hy).ite hcand hbest
    exact ((hM.unary_add' (.const 1)).prod hnext).isPPTOn
  let finish (p : List Bool × (ℕ × List Bool)) : List Bool := p.2.2
  have hfin : ComputableInPolyTime finish (encPair encBits stEnc) encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.snd encBits stEnc)
  let inv (z : List Bool) (i : ℕ) (st : ℕ × List Bool) : Prop :=
    st.1 = i ∧ st.2.length ≤ m (dec.decode z).1
  have hinv_init (z : List Bool) : inv z 0 (init z) := ⟨rfl, Nat.zero_le _⟩
  have hinv_step (z : List Bool) (i : ℕ) (st : ℕ × List Bool) (_hi : i < count z)
      (hst : inv z i st) (q0 : List Bool) (aux : ℕ × List Bool)
      (hqa : (q0, aux) ∈ (ProbComp.eval (prepQuery (z, st))).support)
      (ans : List Bool) (st' : ℕ × List Bool)
      (hnext : st' ∈ (ProbComp.eval (update ((z, aux), ans))).support) :
      inv z (i + 1) st' := by
    dsimp only [prepQuery] at hqa
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hqa
    obtain ⟨-, rfl⟩ := hqa
    dsimp only [update] at hnext
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
    subst hnext
    refine ⟨by simp [hst.1], ?_⟩
    split_ifs
    · exact List.length_take_le _ _
    · exact hst.2
  have hbound_st : ComputableInPolyTime
      (fun z : List Bool => 2 * count z + 1 + m (dec.decode z).1) encBits encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul' hcount).unary_add' (.const 1)).unary_add'
      (hm.comp hdec1)
  obtain ⟨cS, dS, hpbS⟩ := exists_poly_bound hbound_st
  have hinv_bound (z : List Bool) (i : ℕ) (st : ℕ × List Bool) (hi : i ≤ count z)
      (hst : inv z i st) : (stEnc st).length ≤ cS * (z.length + 1) ^ dS := by
    have h1 := hpbS z
    rw [encBits_apply] at h1
    rw [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have h2 : 2 * st.1 + 1 + st.2.length ≤ 2 * count z + 1 + m (dec.decode z).1 := by
      have := hst.1; have := hst.2; omega
    exact h2.trans h1
  let B : ClassicalQPT :=
    A.evalLoop count hcount init hinit prepQuery hprep update hupd finish hfin
      inv hinv_init hinv_step cS dS hinv_bound
  have hred (M : ℕ) (hM0 : m 0 ≤ M) :
      (((BitString.uniformList M).bind fun x =>
        (A.eval (encPair encUnary encBits (M, F x))).map fun x' =>
          decide (F x' = F x)) true).toReal ≤
      (((BitString.uniformList (m (GeneratorReindex.parameter m M))).bind fun x₀ =>
        (B.eval (encPair encUnary encBits (GeneratorReindex.parameter m M,
          core (GeneratorReindex.parameter m M) x₀))).map fun cand =>
          decide (core (GeneratorReindex.parameter m M)
            (cand.take (m (GeneratorReindex.parameter m M))) =
              core (GeneratorReindex.parameter m M) x₀)) true).toReal := by
    let n := GeneratorReindex.parameter m M
    have hfits : m n ≤ M := GeneratorReindex.parameter_fits hM0
    have hlt : M < m (n + 1) := GeneratorReindex.lt_length_succ_parameter hge M
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    have hlhs :
        (BitString.uniformList M).bind (fun x =>
          (A.eval (encPair encUnary encBits (M, F x))).map fun x' => decide (F x' = F x)) =
        (BitString.uniformList (m n)).bind fun x₀ =>
          (A.eval (encPair encUnary encBits (M, OneWayReindex.wrappedImage n (core n x₀)))).map
            fun x' => decide (F x' = OneWayReindex.wrappedImage n (core n x₀)) := by
      rw [← BitString.uniformList_take hfits, PMF.bind_map]
      refine pmf_bind_congr_support _ _ _ fun x hx => ?_
      have hxlen : x.length = M := BitString.length_of_mem_support_uniformList hx
      simp only [Function.comp_apply, F, OneWayReindex.reindex, hxlen, n]
    rw [hlhs]
    refine PMF.bind_apply_mono_on_support _ true fun x₀ _ => ?_
    set y := core n x₀
    let z := encPair encUnary encBits (n, y)
    have hBz := ClassicalQPT.eval_evalLoop A count hcount init hinit prepQuery hprep update hupd
      finish hfin inv hinv_init hinv_step cS dS hinv_bound z
    rw [hBz, PMF.map_comp]
    let μ (M' : ℕ) : PMF (List Bool) :=
      (A.eval (encPair encUnary encBits (M', OneWayReindex.wrappedImage n y))).map
        fun cand => cand.take (m n)
    let P (w : List Bool) : Bool := decide (core n (w.take (m n)) = y)
    have hdec_z : dec.decode z = (n, y) := dec.decode_enc (n, y)
    have hstep_eq :
        (fun st : ℕ × List Bool =>
          (ProbComp.eval (prepQuery (z, st))).bind fun qa =>
            (A.eval qa.1).bind fun ans => ProbComp.eval (update ((z, qa.2), ans))) =
        (fun st : ℕ × List Bool =>
          (μ st.1).map fun cand => (st.1 + 1, if P cand then cand else st.2)) := by
      funext st
      dsimp only [prepQuery, update, μ, P]
      rw [PMF.map_comp]
      simp only [hdec_z, ProbComp.eval_pure, PMF.pure_bind, PMF.map]
      congr 1; funext ans
      dsimp only [Function.comp_apply]
      have htk : (ans.take (m n)).take (m n) = ans.take (m n) := by
        rw [List.take_take, min_self]
      simp only [htk, beq_iff_eq, decide_eq_true_eq]
    have hcnt : count z = m (n + 1) + 1 := by dsimp only [count]; rw [hdec_z]
    rw [hstep_eq, hcnt]
    have hA_le :
        ((A.eval (encPair encUnary encBits (M, OneWayReindex.wrappedImage n y))).map
          fun x' => decide (F x' = OneWayReindex.wrappedImage n y)) true ≤
        ((μ M).map P) true := by
      dsimp only [μ, P]
      rw [PMF.map_comp]
      refine PMF.map_true_mono _ fun x' _ hx' => ?_
      dsimp only [Function.comp_apply]
      rw [decide_eq_true_eq] at hx' ⊢
      obtain ⟨hn_eq, hcore_eq⟩ := OneWayReindex.wrappedImage_inj.mp hx'
      rw [List.take_take, min_self]
      exact hn_eq ▸ hcore_eq
    -- Reuse the sticky-success bound: at step `M < m (n + 1) + 1`, `B` succeeds whenever `A` does.
    let step (st : ℕ × List Bool) : PMF (ℕ × List Bool) :=
      (μ st.1).map fun cand => (st.1 + 1, if P cand then cand else st.2)
    have hfail_mul (k : ℕ) :
        ((bindIterate (k + 1) step (0, [])).map fun st => !P st.2) true =
          ((bindIterate k step (0, [])).map fun st => !P st.2) true *
            ((μ k).map fun cand => !P cand) true := by
      have hfst : ∀ j (st : ℕ × List Bool),
          st ∈ (bindIterate j step (0, [])).support → st.1 = j := by
        intro j; induction j with
        | zero => intro st hst; rw [bindIterate_zero, PMF.mem_support_pure_iff] at hst; rw [hst]
        | succ j ih =>
          intro st hst; rw [bindIterate_succ, PMF.mem_support_bind_iff] at hst
          obtain ⟨st0, hst0, h1⟩ := hst; dsimp only [step] at h1
          rw [PMF.mem_support_map_iff] at h1; obtain ⟨_, -, rfl⟩ := h1; simp [ih st0 hst0]
      rw [bindIterate_succ, PMF.map_bind]
      have hcongr :
          (bindIterate k step (0, [])).bind (fun st => (step st).map fun st' => !P st'.2) =
          (bindIterate k step (0, [])).bind fun st =>
            (μ k).map fun cand => !P st.2 && !P cand := by
        refine pmf_bind_congr_support _ _ _ fun st hst => ?_
        have h1 := hfst k st hst
        dsimp only [step]; rw [h1, PMF.map_comp]
        congr 1; funext cand; dsimp only [Function.comp_apply]
        by_cases hc : P cand = true <;> simp [hc]
      rw [hcongr, PMF.bind_apply, PMF.map_apply]
      have hinner (st : ℕ × List Bool) :
          ((μ k).map fun cand => !P st.2 && !P cand) true =
            (if true = !P st.2 then (1 : ENNReal) else 0) * ((μ k).map fun cand => !P cand) true :=
        by cases P st.2 <;> simp
      simp_rw [hinner, ← mul_assoc, ENNReal.tsum_mul_right]
      congr 1; refine tsum_congr fun st => by cases P st.2 <;> simp
    have hfail_anti {a b : ℕ} (hab : a ≤ b) :
        ((bindIterate b step (0, [])).map fun st => !P st.2) true ≤
          ((bindIterate a step (0, [])).map fun st => !P st.2) true := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        rw [← Nat.add_assoc, hfail_mul (a + d)]
        exact (mul_le_of_le_one_right' (PMF.coe_le_one _ _)).trans ih
    have hfail_le :
        ((bindIterate (m (n + 1) + 1) step (0, [])).map fun st => !P st.2) true ≤
          ((μ M).map fun cand => !P cand) true := by
      calc ((bindIterate (m (n + 1) + 1) step (0, [])).map fun st => !P st.2) true
          ≤ ((bindIterate (M + 1) step (0, [])).map fun st => !P st.2) true := hfail_anti (by omega)
        _ = ((bindIterate M step (0, [])).map fun st => !P st.2) true *
              ((μ M).map fun cand => !P cand) true := hfail_mul M
        _ ≤ 1 * ((μ M).map fun cand => !P cand) true :=
            mul_le_mul_of_nonneg_right (PMF.coe_le_one _ _) zero_le
        _ = ((μ M).map fun cand => !P cand) true := one_mul _
    rw [PMF.map_not_true, PMF.map_not_true] at hfail_le
    have hge_M : ((μ M).map P) true ≤
        ((bindIterate (m (n + 1) + 1) step (0, [])).map fun st => P st.2) true := by
      have h1 : ((μ M).map P) true ≤ 1 := PMF.coe_le_one _ _
      have h2 : ((bindIterate (m (n + 1) + 1) step (0, [])).map fun st => P st.2) true ≤ 1 :=
        PMF.coe_le_one _ _
      rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      have hleR := ENNReal.toReal_mono (tsub_le_self.trans_lt ENNReal.one_lt_top).ne hfail_le
      rw [ENNReal.toReal_sub_of_le h2 ENNReal.one_ne_top,
        ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top, ENNReal.toReal_one] at hleR
      linarith
    exact hA_le.trans hge_M
  have hev := (GeneratorReindex.parameter_tendsto m).eventually (hweak B)
  filter_upwards [hev, eventually_ge_atTop (m 0)] with M hM hM0
  have hdiv : 1 / ((q.eval M : ℕ) : ℝ) ≤
      1 / ((q.eval (GeneratorReindex.parameter m M) : ℕ) : ℝ) := by
    have hq_mono : q.eval (GeneratorReindex.parameter m M) ≤ q.eval M := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      exact Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (GeneratorReindex.parameter_le m M) i)
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hq _)) (Nat.cast_le.mpr hq_mono)
  linarith [hred M hM0]

/-! ### Elementary Chebyshev Bound for Parallel Repetition of Bernoulli Trials -/

private theorem pmf_map_bool_toReal {α : Type*} (p : PMF α) (D : α → Bool) :
    ((p.map D) true).toReal = ∑' a : α, if D a then (p a).toReal else 0 := by
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun a => by
    split_ifs <;> [exact p.apply_ne_top a; exact ENNReal.zero_ne_top])]
  exact tsum_congr fun a => by cases D a <;> simp

private theorem iid_bool_mean_var (μ : PMF Bool) (K : ℕ) :
    let p := (μ true).toReal
    let cnt (v : Fin K → Bool) : ℝ := ∑ i : Fin K, if v i then 1 else 0
    (∑ v : Fin K → Bool, (PMF.iid μ K v).toReal * cnt v = (K : ℝ) * p) ∧
    (∑ v : Fin K → Bool, (PMF.iid μ K v).toReal * (cnt v - (K : ℝ) * p) ^ 2 =
      (K : ℝ) * p * (1 - p)) := by
  intro p
  have hp_f : (μ false).toReal = 1 - p := by
    have h1 : (μ true).toReal + (μ false).toReal = 1 := by
      have h := μ.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at h
      rw [← ENNReal.toReal_add (μ.apply_ne_top true) (μ.apply_ne_top false), h, ENNReal.toReal_one]
    linarith
  induction K with
  | zero => simp [PMF.iid_apply]
  | succ K ih =>
    obtain ⟨hmean, hvar⟩ := ih
    let e : (Fin (K + 1) → Bool) ≃ Bool × (Fin K → Bool) := Fin.consEquiv (fun _ => Bool) |>.symm
    have hsum_eq (F : (Fin (K + 1) → Bool) → ℝ) :
        ∑ v : Fin (K + 1) → Bool, (PMF.iid μ (K + 1) v).toReal * F v =
        p * (∑ w : Fin K → Bool, (PMF.iid μ K w).toReal * F (Fin.cons (α :=
          fun _ => Bool) true w)) +
        (1 - p) * (∑ w : Fin K → Bool, (PMF.iid μ K w).toReal *
          F (Fin.cons (α := fun _ => Bool) false w)) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      have hcons (b : Bool) (w : Fin K → Bool) :
          (PMF.iid μ (K + 1) (Fin.cons (α := fun _ => Bool) b w)).toReal =
            (μ b).toReal * (PMF.iid μ K w).toReal := by
        rw [PMF.iid_apply, PMF.iid_apply, Fin.prod_univ_succ, ENNReal.toReal_mul]
        simp
      simp only [e, Equiv.symm_symm, Fin.consEquiv_apply, hcons, hp_f, mul_assoc, ← Finset.mul_sum]
      rfl
    have hcnt_cons (b : Bool) (w : Fin K → Bool) :
        (∑ i : Fin (K + 1), if Fin.cons (α := fun _ => Bool) b w i then (1 : ℝ) else 0) =
          (if b then 1 else 0) + ∑ i : Fin K, if w i then 1 else 0 := by
      rw [Fin.sum_univ_succ]; simp
    have hsum1 : ∑ w : Fin K → Bool, (PMF.iid μ K w).toReal = 1 := by
      have h := (PMF.iid μ K).tsum_coe
      rw [tsum_fintype] at h
      rw [← ENNReal.toReal_sum (fun w _ => PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
    constructor
    · rw [hsum_eq]
      simp only [hcnt_cons, ↓reduceIte, Bool.false_eq_true, mul_add, Finset.sum_add_distrib,
        mul_one, zero_add, hsum1, hmean]
      push_cast; ring
    · rw [hsum_eq]
      simp only [hcnt_cons, ↓reduceIte, Bool.false_eq_true, zero_add]
      have hsq1 (w : Fin K → Bool) :
          (1 + (∑ i : Fin K, if w i then (1 : ℝ) else 0) - ((K + 1 : ℕ) : ℝ) * p) ^ 2 =
          ((∑ i : Fin K, if w i then (1 : ℝ) else 0) - (K : ℝ) * p) ^ 2 +
            2 * (1 - p) * ((∑ i : Fin K, if w i then (1 : ℝ) else 0) - (K : ℝ) * p) +
            (1 - p) ^ 2 := by push_cast; ring
      have hsq0 (w : Fin K → Bool) :
          ((∑ i : Fin K, if w i then (1 : ℝ) else 0) - ((K + 1 : ℕ) : ℝ) * p) ^ 2 =
          ((∑ i : Fin K, if w i then (1 : ℝ) else 0) - (K : ℝ) * p) ^ 2 -
            2 * p * ((∑ i : Fin K, if w i then (1 : ℝ) else 0) - (K : ℝ) * p) + p ^ 2 := by
        push_cast; ring
      have hzero :
          ∑ w : Fin K → Bool, (PMF.iid μ K w).toReal *
            ((∑ i : Fin K, if w i then (1 : ℝ) else 0) - (K : ℝ) * p) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, hsum1]; ring
      have htot1 :
          ∑ w : Fin K → Bool, (PMF.iid μ K w).toReal *
            (1 + (∑ i : Fin K, if w i then (1 : ℝ) else 0) - ((K + 1 : ℕ) : ℝ) * p) ^ 2 =
          (K : ℝ) * p * (1 - p) + (1 - p) ^ 2 := by
        have hstep : ∀ w : Fin K → Bool,
            (PMF.iid μ K w).toReal *
              (1 + (∑ i : Fin K, if w i then (1 : ℝ) else 0) - ((K + 1 : ℕ) : ℝ) * p) ^ 2 =
            (PMF.iid μ K w).toReal *
              ((∑ i : Fin K, if w i then (1 : ℝ) else 0) - (K : ℝ) * p) ^ 2 +
            (2 * (1 - p)) * ((PMF.iid μ K w).toReal *
              ((∑ i : Fin K, if w i then (1 : ℝ) else 0) - (K : ℝ) * p)) +
            (PMF.iid μ K w).toReal * (1 - p) ^ 2 := fun w => by rw [hsq1 w]; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hvar, hzero,
          hsum1]
        ring
      have htot0 :
          ∑ w : Fin K → Bool, (PMF.iid μ K w).toReal *
            ((∑ i : Fin K, if w i then (1 : ℝ) else 0) - ((K + 1 : ℕ) : ℝ) * p) ^ 2 =
          (K : ℝ) * p * (1 - p) + p ^ 2 := by
        have hstep : ∀ w : Fin K → Bool,
            (PMF.iid μ K w).toReal *
              ((∑ i : Fin K, if w i then (1 : ℝ) else 0) - ((K + 1 : ℕ) : ℝ) * p) ^ 2 =
            (PMF.iid μ K w).toReal *
              ((∑ i : Fin K, if w i then (1 : ℝ) else 0) - (K : ℝ) * p) ^ 2 -
            (2 * p) * ((PMF.iid μ K w).toReal *
              ((∑ i : Fin K, if w i then (1 : ℝ) else 0) - (K : ℝ) * p)) +
            (PMF.iid μ K w).toReal * p ^ 2 := fun w => by rw [hsq0 w]; ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hvar, hzero, hsum1]
        ring
      rw [htot1, htot0]
      push_cast; ring

/-! ### Parallel Repetition of `EFIDPair` -/

private theorem statDist_iid_ge_three_fourths {α : Type*} (p₀ p₁ : PMF α) {δ : ℝ}
    (hδ_pos : 0 < δ) (hfar : δ ≤ statDist p₀ p₁) {K : ℕ} (hK : 8 ≤ (K : ℝ) * δ ^ 2) :
    (3 / 4 : ℝ) ≤ statDist (PMF.iid p₀ K) (PMF.iid p₁ K) := by
  classical
  obtain ⟨D, hD⟩ := exists_bool_distinguisher_eq_statDist p₀ p₁
  let μ₀ := p₀.map D
  let μ₁ := p₁.map D
  set q₀ := (μ₀ true).toReal
  set q₁ := (μ₁ true).toReal
  have hq_gap : δ ≤ q₀ - q₁ := by rw [hD]; exact hfar
  have hq0_le : q₀ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal (a :=
      μ₀ true) zero_le_one (by simpa using PMF.coe_le_one μ₀ true)
  have hq1_le : q₁ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal (a :=
      μ₁ true) zero_le_one (by simpa using PMF.coe_le_one μ₁ true)
  have hq0_nn : 0 ≤ q₀ := ENNReal.toReal_nonneg
  have hq1_nn : 0 ≤ q₁ := ENNReal.toReal_nonneg
  let cnt (v : Fin K → Bool) : ℝ := ∑ i : Fin K, if v i then 1 else 0
  let thresh : ℝ := (K : ℝ) * ((q₀ + q₁) / 2)
  let T (xs : Fin K → α) : Bool := decide (thresh ≤ cnt (fun i => D (xs i)))
  have hmap_iid (m : ℕ) (p : PMF α) :
      (PMF.iid p m).map (fun xs i => D (xs i)) = PMF.iid (p.map D) m := by
    induction m with
    | zero =>
      ext w
      have hw : w = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hw
      rw [PMF.map_apply, PMF.iid_apply, Finset.univ_eq_empty, Finset.prod_empty]
      rw [tsum_eq_single Fin.elim0]
      · simp only [PMF.iid_apply, Finset.univ_eq_empty, Finset.prod_empty,
          show (Fin.elim0 : Fin 0 → Bool) = fun i => D (Fin.elim0 i) from
            funext fun i => Fin.elim0 i, ↓reduceIte]
      · intro b hb; exact False.elim (hb (funext fun i => Fin.elim0 i))
    | succ m ih =>
      ext w
      rw [PMF.map_apply, PMF.iid_apply]
      have hprod :
          (∑' xs : Fin (m + 1) → α,
            if w = fun i => D (xs i) then ∏ i : Fin (m + 1), p (xs i) else 0) =
          ∏ i : Fin (m + 1), (p.map D) (w i) := by
        let e : (Fin (m + 1) → α) ≃ α × (Fin m → α) := (Fin.consEquiv (fun _ => α)).symm
        rw [← Equiv.tsum_eq e.symm]
        have hstep (a : α) (xs' : Fin m → α) :
            (if w = fun i => D (Fin.cons (α := fun _ => α) a xs' i) then
              ∏ i : Fin (m + 1), p (Fin.cons (α := fun _ => α) a xs' i) else 0) =
            (if w 0 = D a then p a else 0) *
              (if Fin.tail w = fun i => D (xs' i) then ∏ i : Fin m, p (xs' i) else 0) := by
          rw [Fin.prod_univ_succ]
          have hiff : (w = fun i => D (Fin.cons (α := fun _ => α) a xs' i)) ↔
              (w 0 = D a ∧ Fin.tail w = fun i => D (xs' i)) := by
            constructor
            · intro h; refine ⟨by simpa using congrFun h 0, funext fun i => ?_⟩
              simpa [Fin.tail] using congrFun h i.succ
            · rintro ⟨h0, ht⟩; funext i; refine Fin.cases ?_ ?_ i
              · simpa using h0
              · intro j; simpa [Fin.tail] using congrFun ht j
          by_cases h1 : w 0 = D a <;> by_cases h2 : Fin.tail w = fun i => D (xs' i) <;>
            simp [hiff, h1, h2]
        rw [tsum_prod' (f := fun p0 : α × (Fin m → α) =>
          if w = fun i => D (e.symm p0 i) then ∏ i : Fin (m + 1), p (e.symm p0 i) else 0),
          Fin.prod_univ_succ]
        have hstep' (a : α) :
            (∑' xs' : Fin m → α,
              if w = fun i => D (e.symm (a, xs') i) then
                ∏ i : Fin (m + 1), p (e.symm (a, xs') i)
              else 0) =
            (if w 0 = D a then p a else 0) *
              (∑' xs' : Fin m → α,
                if Fin.tail w = fun i => D (xs' i) then ∏ i : Fin m, p (xs' i) else 0) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun xs' => hstep a xs'
        simp_rw [hstep', ENNReal.tsum_mul_right]
        congr 1
        · convert (PMF.map_apply D p (w 0)).symm
        · have hih := congrFun (congrArg DFunLike.coe ih) (Fin.tail w)
          rw [PMF.map_apply] at hih
          simp_rw [PMF.iid_apply] at hih
          exact hih
      simpa only [PMF.iid_apply] using hprod
  have hT_eq (p : PMF α) :
      ((PMF.iid p K).map T) true =
        ((PMF.iid (p.map D) K).map fun v => decide (thresh ≤ cnt v)) true := by
    have hcomp : T = (fun v => decide (thresh ≤ cnt v)) ∘ (fun xs i => D (xs i)) := rfl
    rw [hcomp, ← PMF.map_comp, hmap_iid K p]
  have htail (μ : PMF Bool) (hdiff : 0 < (K : ℝ) * (δ / 2)) :
      ∑ v : Fin K → Bool,
        (if (K : ℝ) * (δ / 2) ≤ |cnt v - (K : ℝ) * (μ true).toReal| then
          (PMF.iid μ K v).toReal else 0) ≤ 1 / 8 := by
    have hvar := (iid_bool_mean_var μ K).2
    have hq_nn : 0 ≤ (μ true).toReal := ENNReal.toReal_nonneg
    have hq_le : (μ true).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal (a := μ true) zero_le_one
      (by simpa using PMF.coe_le_one μ true)
    have hp1p : (μ true).toReal * (1 - (μ true).toReal) ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((μ true).toReal - 1 / 2)]
    have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hmarkov :
        ((K : ℝ) * (δ / 2)) ^ 2 *
          (∑ v : Fin K → Bool,
            if (K : ℝ) * (δ / 2) ≤ |cnt v - (K : ℝ) * (μ true).toReal| then
              (PMF.iid μ K v).toReal else 0) ≤
        ∑ v : Fin K → Bool, (PMF.iid μ K v).toReal * (cnt v - (K : ℝ) * (μ true).toReal) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs with hv
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have := pow_le_pow_left₀ hdiff.le hv 2
        rwa [sq_abs] at this
      · rw [mul_zero]; positivity
    have hbd : ((K : ℝ) * (δ / 2)) ^ 2 *
          (∑ v : Fin K → Bool,
            if (K : ℝ) * (δ / 2) ≤ |cnt v - (K : ℝ) * (μ true).toReal| then
              (PMF.iid μ K v).toReal else 0) ≤ (K : ℝ) / 4 := by
      calc _ ≤ (K : ℝ) * (μ true).toReal * (1 - (μ true).toReal) := hmarkov.trans_eq hvar
        _ = (K : ℝ) * ((μ true).toReal * (1 - (μ true).toReal)) := by ring
        _ ≤ (K : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hp1p hK_nn
        _ = (K : ℝ) / 4 := by ring
    have hpos2 : 0 < ((K : ℝ) * (δ / 2)) ^ 2 := sq_pos_of_pos hdiff
    have hKpos : (0 : ℝ) < K := by
      by_contra h0; push Not at h0
      have : (K : ℝ) = 0 := le_antisymm h0 hK_nn
      rw [this, zero_mul] at hK; linarith
    have h8 : (K : ℝ) / 4 ≤ ((K : ℝ) * (δ / 2)) ^ 2 * (1 / 8) := by
      have : ((K : ℝ) * (δ / 2)) ^ 2 * (1 / 8) = ((K : ℝ) / 32) * ((K : ℝ) * δ ^ 2) := by ring
      rw [this]
      nlinarith
    nlinarith
  have hKpos : (0 : ℝ) < K := by
    by_contra h0; push Not at h0
    have : (K : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg K)
    rw [this, zero_mul] at hK; linarith
  have hdiff_pos : 0 < (K : ℝ) * (δ / 2) := by positivity
  have hp0_ge : (7 / 8 : ℝ) ≤ (((PMF.iid p₀ K).map T) true).toReal := by
    rw [hT_eq p₀, pmf_map_bool_toReal, tsum_fintype]
    have hsum1 : ∑ v : Fin K → Bool, (PMF.iid μ₀ K v).toReal = 1 := by
      have h := (PMF.iid μ₀ K).tsum_coe
      rw [tsum_fintype] at h
      rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
    have hcomp :
        (∑ v : Fin K → Bool, if decide (thresh ≤ cnt v) then (PMF.iid μ₀ K v).toReal else 0) +
        (∑ v : Fin K → Bool, if ¬(thresh ≤ cnt v) then (PMF.iid μ₀ K v).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hsum1]
      refine Finset.sum_congr rfl fun v _ => by by_cases h : thresh ≤ cnt v <;> simp [h]
    have hbad :
        (∑ v : Fin K → Bool, if ¬(thresh ≤ cnt v) then (PMF.iid μ₀ K v).toReal else 0) ≤ 1 / 8 := by
      refine (Finset.sum_le_sum fun v _ => ?_).trans (htail μ₀ hdiff_pos)
      by_cases h1 : thresh ≤ cnt v
      · simp only [h1, not_true_eq_false, ↓reduceIte]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      · have h2 : (K : ℝ) * (δ / 2) ≤ |cnt v - (K : ℝ) * (μ₀ true).toReal| := by
          have hq0_eq : (μ₀ true).toReal = q₀ := rfl
          rw [hq0_eq, abs_of_nonpos (by dsimp [thresh] at h1; nlinarith)]
          dsimp [thresh] at h1; nlinarith
        simp only [h1, not_false_eq_true, ↓reduceIte, h2, le_rfl]
    linarith
  have hp1_le : (((PMF.iid p₁ K).map T) true).toReal ≤ 1 / 8 := by
    rw [hT_eq p₁, pmf_map_bool_toReal, tsum_fintype]
    refine (Finset.sum_le_sum fun v _ => ?_).trans (htail μ₁ hdiff_pos)
    by_cases h1 : thresh ≤ cnt v
    · have h2 : (K : ℝ) * (δ / 2) ≤ |cnt v - (K : ℝ) * (μ₁ true).toReal| := by
        have hq1_eq : (μ₁ true).toReal = q₁ := rfl
        rw [hq1_eq, abs_of_nonneg (by dsimp [thresh] at h1; nlinarith)]
        dsimp [thresh] at h1; nlinarith
      simp only [h1, decide_true, ↓reduceIte, h2]
      exact le_rfl
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have habs := abs_sub_map_bool_le_statDist (PMF.iid p₀ K) (PMF.iid p₁ K) T
  have h1 : (3 / 4 : ℝ) ≤
      |(((PMF.iid p₀ K).map T) true).toReal - (((PMF.iid p₁ K).map T) true).toReal| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  exact h1.trans habs

/-! ### Post-Quantum Distributional One-Way Function Family -/

/-- A post-quantum distributional one-way function family (`ImpLub89`): a deterministic
polynomial-time family `f lam` on `n(lam)`-bit inputs (`n(lam) ≥ lam + 1`) such that no uniform QPT
adversary `A` can sample an almost-uniform preimage of `f lam x` within statistical distance
`1 / 4`. -/
structure DistQuantumOWF where
  /-- Input bit-length schedule `n(λ)`. -/
  inLen : ℕ → ℕ
  /-- `inLen` is computable in polynomial time. -/
  polyTime_inLen : ComputableInPolyTime inLen encUnary encUnary
  /-- Input length grows at least linearly (`λ + 1 ≤ inLen λ`). -/
  inLen_ge : ∀ lam, lam + 1 ≤ inLen lam
  /-- The deterministic function family `f(λ, x)`. -/
  f : ℕ → List Bool → List Bool
  /-- `f` is jointly computable in polynomial time. -/
  polyTime_f : ComputableInPolyTime (fun p : ℕ × List Bool => f p.1 p.2)
    (encPair encUnary encBits) encBits
  /-- Every uniform QPT adversary incurs statistical distance `≥ 1 / 4` eventually. -/
  distOneWay : ∀ A : ClassicalQPT,
    ∀ᶠ lam in atTop,
      (1 / 4 : ℝ) ≤
        statDist
          ((BitString.uniformList (inLen lam)).map fun x => (x, f lam x))
          ((BitString.uniformList (inLen lam)).bind fun x =>
            (A.eval (encPair encUnary encBits (lam, f lam x))).map fun x' => (x', f lam x))

/-! ### Elementary AM-GM Lower Bound for Distributional Inversion -/

private theorem dist_inversion_lower_bound (d₀ d₁ : PMF (List Bool))
    (q : List Bool → ℝ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1) :
    (statDist d₀ d₁) ^ 2 ≤
      |∑' y, ((d₁ y).toReal - (d₀ y).toReal) * q y| +
      ∑' y, |(d₁ y).toReal * (1 - q y) - (d₀ y).toReal * q y| := by
  let a (y : List Bool) : ℝ := (d₁ y).toReal
  let b (y : List Bool) : ℝ := (d₀ y).toReal
  let s : ℝ := statDist d₀ d₁
  let qStar (y : List Bool) : ℝ := if a y + b y = 0 then 0 else a y / (a y + b y)
  have ha_nn (y : List Bool) : 0 ≤ a y := ENNReal.toReal_nonneg
  have hb_nn (y : List Bool) : 0 ≤ b y := ENNReal.toReal_nonneg
  have hsum_a : Summable a := summable_pmf_toReal d₁
  have hsum_b : Summable b := summable_pmf_toReal d₀
  have hsum_ab : Summable (fun y => a y + b y) := hsum_a.add hsum_b
  have hsum_abs : Summable (fun y => |a y - b y|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) hsum_ab
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (ha_nn y), abs_of_nonneg (hb_nn y)])
  have htsum_abs : ∑' y, |a y - b y| = 2 * s := by
    have hs : s = (1 / 2 : ℝ) * ∑' y, |b y - a y| := rfl
    have hsym : (∑' y, |a y - b y|) = ∑' y, |b y - a y| := tsum_congr fun y => abs_sub_comm _ _
    linarith
  have htsum_ab : ∑' y, (a y + b y) = 2 := by
    rw [Summable.tsum_add hsum_a hsum_b, tsum_pmf_toReal, tsum_pmf_toReal]; norm_num
  have hqS_nn (y : List Bool) : 0 ≤ qStar y := by
    dsimp only [qStar]; split_ifs
    · exact le_rfl
    · exact div_nonneg (ha_nn y) (add_nonneg (ha_nn y) (hb_nn y))
  have hqS_le (y : List Bool) : qStar y ≤ 1 := by
    dsimp only [qStar]; split_ifs with h0
    · norm_num
    · have hpos : 0 < a y + b y := lt_of_le_of_ne (add_nonneg (ha_nn y) (hb_nn y)) (Ne.symm h0)
      exact (div_le_one hpos).mpr (le_add_of_nonneg_right (hb_nn y))
  -- Pointwise AM-GM: `2 * (a - b) * (qStar - 1/2) ≥ 2 * s * |a - b| - s^2 * (a + b)`.
  have hpt_amgm (y : List Bool) :
      2 * s * |a y - b y| - s ^ 2 * (a y + b y) ≤ 2 * ((a y - b y) * (qStar y - 1 / 2)) := by
    dsimp only [qStar]
    by_cases h0 : a y + b y = 0
    · have ha0 : a y = 0 := by linarith [ha_nn y, hb_nn y]
      have hb0 : b y = 0 := by linarith [ha_nn y, hb_nn y]
      simp [ha0, hb0]
    · have hpos : 0 < a y + b y := lt_of_le_of_ne (add_nonneg (ha_nn y) (hb_nn y)) (Ne.symm h0)
      simp only [h0, ↓reduceIte]
      have heq : 2 * ((a y - b y) * (a y / (a y + b y) - 1 / 2)) = (a y - b y) ^ 2 / (a y + b y) :=
        by field_simp; ring
      rw [heq, le_div_iff₀ hpos]
      have hsq : 0 ≤ (|a y - b y| - s * (a y + b y)) ^ 2 := sq_nonneg _
      have habs2 : |a y - b y| ^ 2 = (a y - b y) ^ 2 := sq_abs _
      nlinarith
  have hsum_qS : Summable (fun y => (a y - b y) * qStar y) := by
    refine Summable.of_norm_bounded (g := fun y => a y + b y) hsum_ab fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqS_nn y)]
    calc |a y - b y| * qStar y ≤ |a y - b y| * 1 :=
          mul_le_mul_of_nonneg_left (hqS_le y) (abs_nonneg _)
      _ = |a y - b y| := mul_one _
      _ ≤ a y + b y := (abs_sub _ _).trans
          (by rw [abs_of_nonneg (ha_nn y), abs_of_nonneg (hb_nn y)])
  have hsum_q : Summable (fun y => (a y - b y) * q y) := by
    refine Summable.of_norm_bounded (g := fun y => a y + b y) hsum_ab fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq0 y)]
    calc |a y - b y| * q y ≤ |a y - b y| * 1 :=
          mul_le_mul_of_nonneg_left (hq1 y) (abs_nonneg _)
      _ = |a y - b y| := mul_one _
      _ ≤ a y + b y := (abs_sub _ _).trans
          (by rw [abs_of_nonneg (ha_nn y), abs_of_nonneg (hb_nn y)])
  have hsum_err : Summable (fun y => |a y * (1 - q y) - b y * q y|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) hsum_ab
    have h1 : |a y * (1 - q y) - b y * q y| ≤ |a y * (1 - q y)| + |b y * q y| := abs_sub _ _
    have h2 : |a y * (1 - q y)| ≤ a y := by
      rw [abs_mul, abs_of_nonneg (ha_nn y), abs_of_nonneg (by linarith [hq1 y])]
      exact mul_le_of_le_one_right (ha_nn y) (by linarith [hq0 y])
    have h3 : |b y * q y| ≤ b y := by
      rw [abs_mul, abs_of_nonneg (hb_nn y), abs_of_nonneg (hq0 y)]
      exact mul_le_of_le_one_right (hb_nn y) (hq1 y)
    linarith
  have hs_le_qS : s ^ 2 ≤ ∑' y, (a y - b y) * qStar y := by
    have hsum_L : Summable (fun y => 2 * s * |a y - b y| - s ^ 2 * (a y + b y)) :=
      (hsum_abs.mul_left _).sub (hsum_ab.mul_left _)
    have hsum_R : Summable (fun y => 2 * ((a y - b y) * (qStar y - 1 / 2))) := by
      have hhalf : Summable (fun y => (a y - b y) * (1 / 2 : ℝ)) := (hsum_a.sub hsum_b).mul_right _
      exact ((hsum_qS.sub hhalf).congr fun y => by ring).mul_left 2
    have hts := Summable.tsum_le_tsum hpt_amgm hsum_L hsum_R
    rw [Summable.tsum_sub (hsum_abs.mul_left _) (hsum_ab.mul_left _),
      tsum_mul_left, tsum_mul_left, htsum_abs, htsum_ab] at hts
    have hR : (∑' y, 2 * ((a y - b y) * (qStar y - 1 / 2))) = 2 * ∑' y, (a y - b y) * qStar y := by
      have hhalf : Summable (fun y => (a y - b y) * (1 / 2 : ℝ)) := (hsum_a.sub hsum_b).mul_right _
      have hsum0 : ∑' y, (a y - b y) * (1 / 2 : ℝ) = 0 := by
        rw [tsum_mul_right, Summable.tsum_sub hsum_a hsum_b, tsum_pmf_toReal, tsum_pmf_toReal]
        ring
      rw [tsum_mul_left]
      congr 1
      have : (fun y => (a y - b y) * (qStar y - 1 / 2)) =
          fun y => (a y - b y) * qStar y - (a y - b y) * (1 / 2 : ℝ) := funext fun y => by ring
      rw [this, Summable.tsum_sub hsum_qS hhalf, hsum0, sub_zero]
    rw [hR] at hts
    linarith
  have hdiff_le :
      (∑' y, (a y - b y) * qStar y) - (∑' y, (a y - b y) * q y) ≤
        ∑' y, |a y * (1 - q y) - b y * q y| := by
    rw [← Summable.tsum_sub hsum_qS hsum_q]
    refine Summable.tsum_le_tsum (fun y => ?_) (hsum_qS.sub hsum_q) hsum_err
    have hpt : (a y - b y) * qStar y - (a y - b y) * q y = (a y - b y) * (qStar y - q y) := by ring
    rw [hpt]
    calc (a y - b y) * (qStar y - q y)
        ≤ |(a y - b y) * (qStar y - q y)| := le_abs_self _
      _ = |a y - b y| * |qStar y - q y| := abs_mul _ _
      _ ≤ (a y + b y) * |qStar y - q y| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg (ha_nn y), abs_of_nonneg (hb_nn y)])
      _ = |a y * (1 - q y) - b y * q y| := by
          dsimp only [qStar]
          by_cases h0 : a y + b y = 0
          · have ha0 : a y = 0 := by linarith [ha_nn y, hb_nn y]
            have hb0 : b y = 0 := by linarith [ha_nn y, hb_nn y]
            simp [ha0, hb0]
          · simp only [h0, ↓reduceIte]
            have hpos : 0 < a y + b y :=
              lt_of_le_of_ne (add_nonneg (ha_nn y) (hb_nn y)) (Ne.symm h0)
            have heq : (a y + b y) * |a y / (a y + b y) - q y| =
                |(a y + b y) * (a y / (a y + b y) - q y)| := by
              rw [abs_mul, abs_of_pos hpos]
            rw [heq]; congr 1; field_simp; ring
  have hle_abs : ∑' y, (a y - b y) * q y ≤ |∑' y, (a y - b y) * q y| := le_abs_self _
  linarith

private theorem eval_replicate_eq_iid_map_ofFn {α : Type} (k : ℕ) (d : ProbComp α) :
    ProbComp.eval (OracleComp.replicate k d) = (PMF.iid (ProbComp.eval d) k).map List.ofFn := by
  induction k with
  | zero =>
    rw [OracleComp.replicate_zero, ProbComp.eval_pure]
    ext xs
    rw [PMF.map_apply, PMF.pure_apply, tsum_eq_single Fin.elim0]
    · simp [PMF.iid_apply]
    · intro v hv; exact False.elim (hv (funext fun i => Fin.elim0 i))
  | succ k ih =>
    rw [OracleComp.replicate_succ, ProbComp.eval_bind]
    simp_rw [ProbComp.eval_map, ih, PMF.map_comp]
    ext xs
    rw [PMF.bind_apply, PMF.map_apply]
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) := (Fin.consEquiv (fun _ => α)).symm
    rw [← Equiv.tsum_eq e.symm, tsum_prod']
    refine tsum_congr fun a => ?_
    rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    have hof : List.ofFn (e.symm (a, v)) = a :: List.ofFn v := by
      simp [e, List.ofFn_succ]
    rw [hof]
    simp only [e, Equiv.symm_symm, Fin.consEquiv_apply, PMF.iid_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    by_cases h : xs = a :: List.ofFn v <;> simp [h]

private theorem efid_replicate_indist (E : EFIDPair) (K : ℕ → ℕ)
    (hK_pt : ComputableInPolyTime K encUnary encUnary) (A : ClassicalQPT) :
    Negligible fun lam =>
      Real.toNNReal
        |(((ProbComp.eval ((encList encBits) <$> OracleComp.replicate (K lam) (E.d₀ lam))).bind
            fun x => A.evalBit (encPair encUnary encBits (lam, x))) true).toReal -
         (((ProbComp.eval ((encList encBits) <$> OracleComp.replicate (K lam) (E.d₁ lam))).bind
            fun x => A.evalBit (encPair encUnary encBits (lam, x))) true).toReal| := by
  let d₀' (lam : ℕ) : ProbComp (List Bool) :=
    (encList encBits) <$> OracleComp.replicate (K lam) (E.d₀ lam)
  let d₁' (lam : ℕ) : ProbComp (List Bool) :=
    (encList encBits) <$> OracleComp.replicate (K lam) (E.d₁ lam)
  let dec := Decoder.unary.pair Decoder.bits
  have hdec1 : ComputableInPolyTime (fun z => (dec.decode z).1) encBits encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp dec.computableInPolyTime
  have hdec2 : ComputableInPolyTime (fun z => (dec.decode z).2) encBits encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp dec.computableInPolyTime
  let prep (z : List Bool) : ProbComp (List Bool) := do
    let lam := (dec.decode z).1
    let x := (dec.decode z).2
    let j ← ProbComp.sampleDyadicIndex (K lam)
    if decide (j < K lam) then
      let pre ← OracleComp.replicate j (E.d₁ lam)
      let post ← OracleComp.replicate (K lam - 1 - j) (E.d₀ lam)
      pure (encPair encUnary encBits (lam, encList encBits (pre ++ [x] ++ post)))
    else
      pure []
  have hprep : IsPPTOn encBits encBits prep := by
    have hsj : IsPPTOn encBits encUnary (fun z => ProbComp.sampleDyadicIndex (K (dec.decode z).1))
      :=
      isPPTOn_sampleDyadicIndex (hK_pt.comp hdec1)
    let E1 := encPair encBits encUnary
    have hz1 := ComputableInPolyTime.fst encBits encUnary
    have hj1 := ComputableInPolyTime.snd encBits encUnary
    have hlam1 := hdec1.comp hz1
    have hx1 := hdec2.comp hz1
    have hcond : ComputableInPolyTime
        (fun p0 : List Bool × ℕ => decide (p0.2 < K (dec.decode p0.1).1))
        E1 encBool := ComputableInPolyTime.unary_lt.comp (hj1.prod (hK_pt.comp hlam1))
    have hpre : IsPPTOn E1 (encList encBits)
        (fun p0 => OracleComp.replicate p0.2 (E.d₁ (dec.decode p0.1).1)) :=
      (E.ppt_d₁.preprocess hlam1).replicate hj1
    have hrem : ComputableInPolyTime
        (fun p0 : List Bool × ℕ => K (dec.decode p0.1).1 - 1 - p0.2) E1 encUnary :=
      ComputableInPolyTime.unary_sub.comp
        ((ComputableInPolyTime.unary_sub.comp ((hK_pt.comp hlam1).prod (.const 1))).prod hj1)
    have hpost : IsPPTOn (encPair E1 (encList encBits)) (encList encBits)
        (fun p1 => OracleComp.replicate (K (dec.decode p1.1.1).1 - 1 - p1.1.2)
          (E.d₀ (dec.decode p1.1.1).1)) :=
      (E.ppt_d₀.preprocess (hlam1.comp (.fst E1 (encList encBits)))).replicate
        (hrem.comp (.fst E1 (encList encBits)))
    have hjoin : ComputableInPolyTime
        (fun p2 : ((List Bool × ℕ) × List (List Bool)) × List (List Bool) =>
          encPair encUnary encBits ((dec.decode p2.1.1.1).1,
            encList encBits (p2.1.2 ++ [(dec.decode p2.1.1.1).2] ++ p2.2)))
        (encPair (encPair E1 (encList encBits)) (encList encBits)) encBits := by
      let E2 := encPair E1 (encList encBits)
      have hf := ComputableInPolyTime.fst E2 (encList encBits)
      have hpostv := ComputableInPolyTime.snd E2 (encList encBits)
      have hp1 := (ComputableInPolyTime.fst E1 (encList encBits)).comp hf
      have hprev := (ComputableInPolyTime.snd E1 (encList encBits)).comp hf
      have hlam2 := hlam1.comp hp1
      have hx2 := hx1.comp hp1
      have hsing : ComputableInPolyTime (fun x : List Bool => [x]) encBits (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp ((ComputableInPolyTime.id').prod (.const []))
      have happ1 := (ComputableInPolyTime.listAppend encBits).comp (hprev.prod (hsing.comp hx2))
      have happ2 := (ComputableInPolyTime.listAppend encBits).comp (happ1.prod hpostv)
      exact ComputableInPolyTime.encoding_comp
        (hlam2.prod (ComputableInPolyTime.encoding_comp happ2))
    have hbrT : IsPPTOn E1 encBits
        (fun p0 => do
          let pre ← OracleComp.replicate p0.2 (E.d₁ (dec.decode p0.1).1)
          let post ← OracleComp.replicate (K (dec.decode p0.1).1 - 1 - p0.2)
            (E.d₀ (dec.decode p0.1).1)
          pure (encPair encUnary encBits ((dec.decode p0.1).1,
            encList encBits (pre ++ [(dec.decode p0.1).2] ++ post)))) :=
      hpre.bind_with (hpost.bind_with hjoin.isPPTOn)
    have hbrF : IsPPTOn E1 encBits (fun _ => pure []) :=
      (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    exact hsj.bind_with (IsPPTOn.cond hcond hbrT hbrF)
  let B : ClassicalQPT := A.bindProb prep hprep
  have hrep_split (m : ℕ) (d : ProbComp (List Bool)) :
      ProbComp.eval (OracleComp.replicate (m + 1) d) =
        (ProbComp.eval d).bind fun x =>
          (ProbComp.eval (OracleComp.replicate m d)).map fun xs => x :: xs := by
    simp [OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map]
  have hrep_snoc (m : ℕ) (d : ProbComp (List Bool)) :
      ProbComp.eval (OracleComp.replicate (m + 1) d) =
        (ProbComp.eval (OracleComp.replicate m d)).bind fun xs =>
          (ProbComp.eval d).map fun x => xs ++ [x] := by
    induction m with
    | zero =>
      simp [OracleComp.replicate_succ, OracleComp.replicate_zero, ProbComp.eval_map]
    | succ m ih =>
      conv_lhs => rw [hrep_split (m + 1) d, ih]
      conv_rhs => rw [hrep_split m d]
      rw [PMF.bind_bind]
      congr 1; funext a
      rw [PMF.bind_map, PMF.map_bind]
      congr 1; funext xs
      rw [PMF.map_comp]
      rfl
  have htele (lam : ℕ) :
      |(((ProbComp.eval (d₀' lam)).bind fun x =>
          A.evalBit (encPair encUnary encBits (lam, x))) true).toReal -
       (((ProbComp.eval (d₁' lam)).bind fun x =>
          A.evalBit (encPair encUnary encBits (lam, x))) true).toReal| =
      (dyadicSize (K lam) : ℝ) *
        |(((ProbComp.eval (E.d₀ lam)).bind fun x =>
            B.evalBit (encPair encUnary encBits (lam, x))) true).toReal -
         (((ProbComp.eval (E.d₁ lam)).bind fun x =>
            B.evalBit (encPair encUnary encBits (lam, x))) true).toReal| := by
    let hyb (j : ℕ) : ℝ :=
      (((ProbComp.eval (do
        let pre ← OracleComp.replicate j (E.d₁ lam)
        let post ← OracleComp.replicate (K lam - j) (E.d₀ lam)
        pure (encList encBits (pre ++ post)))).bind fun y =>
          A.evalBit (encPair encUnary encBits (lam, y))) true).toReal
    have hhyb0 : hyb 0 =
        (((ProbComp.eval (d₀' lam)).bind fun x =>
          A.evalBit (encPair encUnary encBits (lam, x))) true).toReal := by
      dsimp only [hyb, d₀']
      simp [OracleComp.replicate_zero, ProbComp.eval_map, PMF.bind_map]
    have hhybK : hyb (K lam) =
        (((ProbComp.eval (d₁' lam)).bind fun x =>
          A.evalBit (encPair encUnary encBits (lam, x))) true).toReal := by
      dsimp only [hyb, d₁']
      simp [OracleComp.replicate_zero, ProbComp.eval_map, PMF.bind_map]
    let c0 : ℝ := ((A.evalBit []) true).toReal
    have hB_side (b : Bool) :
        (((ProbComp.eval (if b then E.d₁ lam else E.d₀ lam)).bind fun x =>
          B.evalBit (encPair encUnary encBits (lam, x))) true).toReal =
        ((dyadicSize (K lam) : ℝ)⁻¹) *
          ∑ j : Fin (dyadicSize (K lam)),
            if j.val < K lam then hyb (if b then j.val + 1 else j.val) else c0 := by
      have hBeval (x : List Bool) :
          B.evalBit (encPair encUnary encBits (lam, x)) =
            (ProbComp.eval (prep (encPair encUnary encBits (lam, x)))).bind A.evalBit := by
        rw [ClassicalQPT.evalBit_eq]
        dsimp only [B]
        rw [ClassicalQPT.eval_bindProb, PMF.map_bind]
        congr 1; funext w; exact (ClassicalQPT.evalBit_eq A w).symm
      simp_rw [hBeval]
      rw [← PMF.bind_bind]
      let src : ProbComp (List Bool) := if b then E.d₁ lam else E.d₀ lam
      have hprep_eq (x : List Bool) :
          ProbComp.eval (prep (encPair encUnary encBits (lam, x))) =
            (PMF.uniformOfFintype (Fin (dyadicSize (K lam)))).bind fun j =>
              if j.val < K lam then
                ProbComp.eval (do
                  let pre ← OracleComp.replicate j.val (E.d₁ lam)
                  let post ← OracleComp.replicate (K lam - 1 - j.val) (E.d₀ lam)
                  pure (encPair encUnary encBits (lam, encList encBits (pre ++ [x] ++ post))))
              else PMF.pure [] := by
        dsimp only [prep]
        rw [dec.decode_enc, ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, PMF.bind_map]
        congr 1; funext j
        dsimp only [Function.comp_apply]
        by_cases hj : j.val < K lam
        · simp [hj]
        · simp [hj]
      have hswap :
          ((ProbComp.eval src).bind fun x =>
            ProbComp.eval (prep (encPair encUnary encBits (lam, x)))) =
          (PMF.uniformOfFintype (Fin (dyadicSize (K lam)))).bind fun j =>
            if j.val < K lam then
              (ProbComp.eval src).bind fun x =>
                ProbComp.eval (do
                  let pre ← OracleComp.replicate j.val (E.d₁ lam)
                  let post ← OracleComp.replicate (K lam - 1 - j.val) (E.d₀ lam)
                  pure (encPair encUnary encBits (lam, encList encBits (pre ++ [x] ++ post))))
            else PMF.pure [] := by
        simp_rw [hprep_eq]
        rw [PMF.bind_comm]
        congr 1; funext j
        split_ifs
        · rfl
        · exact PMF.bind_const _ _
      rw [hswap, PMF.bind_bind, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      simp_rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val < K lam
      · simp only [hj, ↓reduceIte]
        cases b with
        | false =>
          dsimp only [src, hyb]
          simp only [Bool.false_eq_true, ↓reduceIte]
          congr 2
          have hKsub : K lam - j.val = (K lam - 1 - j.val) + 1 := by omega
          conv_rhs => rw [hKsub]
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          rw [PMF.bind_comm]
          congr 1; funext pre
          conv_rhs => rw [hrep_split]
          rw [PMF.bind_bind]
          congr 1; funext x
          rw [PMF.bind_map]
          congr 1; funext post
          simp [List.append_assoc]
        | true =>
          dsimp only [src, hyb]
          simp only [↓reduceIte]
          congr 2
          have hKsub : K lam - (j.val + 1) = K lam - 1 - j.val := by omega
          conv_rhs => rw [hKsub]
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          conv_rhs => rw [hrep_snoc]
          rw [PMF.bind_bind, PMF.bind_comm]
          congr 1; funext pre
          rw [PMF.bind_map]
          rfl
      · simp only [hj, ↓reduceIte, PMF.pure_bind]; rfl
    have hB0 := hB_side false
    have hB1 := hB_side true
    simp only [Bool.false_eq_true, ↓reduceIte] at hB0
    simp only [↓reduceIte] at hB1
    have hinv_nn : (0 : ℝ) ≤ (dyadicSize (K lam) : ℝ)⁻¹ := by positivity
    rw [hB0, hB1, ← mul_sub, abs_mul, abs_of_nonneg hinv_nn,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (dyadicSize_pos _).ne'), one_mul]
    rw [← Finset.sum_sub_distrib]
    have hsum_eq :
        (∑ j : Fin (dyadicSize (K lam)),
          ((if j.val < K lam then hyb j.val else c0) -
           (if j.val < K lam then hyb (j.val + 1) else c0))) =
        ∑ j ∈ Finset.range (K lam), (hyb j - hyb (j + 1)) := by
      have hltD : K lam ≤ dyadicSize (K lam) := (lt_dyadicSize (K lam)).le
      rw [← Fin.sum_univ_eq_sum_range (fun j => hyb j - hyb (j + 1)) (K lam)]
      have h1 :
          (∑ j : Fin (dyadicSize (K lam)),
            ((if j.val < K lam then hyb j.val else c0) -
             (if j.val < K lam then hyb (j.val + 1) else c0))) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (dyadicSize (K lam)) => j.val < K lam),
            (hyb j.val - hyb (j.val + 1)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [h1]
      refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.val, lt_of_lt_of_le b.isLt hltD⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, Finset.sum_range_sub' hyb (K lam), hhyb0, hhybK, abs_sub_comm]
  have hD_pb : PolynomiallyBounded (fun lam => dyadicSize (K lam)) :=
    (ComputableInPolyTime.unary_dyadicSize.comp hK_pt).polynomiallyBounded
  have hB_neg := (E.compInd B).polynomiallyBounded_mul hD_pb
  refine negligible_of_le hB_neg fun lam => ?_
  rw [htele lam]
  simp only [Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast]
  exact le_rfl

/-! ### Main Theorem: `EFIDPair → DistQuantumOWF` -/

/-- Every `EFIDPair` yields a post-quantum distributional one-way function family
(`DistQuantumOWF`). -/
theorem EFIDPair.exists_distQuantumOWF (E : EFIDPair) : Nonempty DistQuantumOWF := by
  classical
  obtain ⟨p, N0, hfar⟩ := E.statFar
  let K (lam : ℕ) : ℕ := 8 * (p.eval lam + 1) ^ 2
  have hK_pt : ComputableInPolyTime K encUnary encUnary :=
    (ComputableInPolyTime.const 8).unary_mul'
      ((ComputableInPolyTime.unary_pow 2).comp
        ((ComputableInPolyTime.unary_eval p).unary_add' (.const 1)))
  -- Amplified PPT samplers `d₀'`, `d₁'` encoding `K(lam)` i.i.d. samples.
  let d₀' (lam : ℕ) : ProbComp (List Bool) :=
    (encList encBits) <$> OracleComp.replicate (K lam) (E.d₀ lam)
  let d₁' (lam : ℕ) : ProbComp (List Bool) :=
    (encList encBits) <$> OracleComp.replicate (K lam) (E.d₁ lam)
  have hd₀'_ppt : IsPPTOn encUnary encBits d₀' :=
    (E.ppt_d₀.replicate hK_pt).map (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id'))
  have hd₁'_ppt : IsPPTOn encUnary encBits d₁' :=
    (E.ppt_d₁.replicate hK_pt).map (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id'))
  -- Step 1a: Statistical distance of `(d₀', d₁')` is `≥ 3 / 4` for all `lam ≥ N0`.
  have hstat_amp (lam : ℕ) (hlam : N0 ≤ lam) :
      (3 / 4 : ℝ) ≤ statDist (ProbComp.eval (d₀' lam)) (ProbComp.eval (d₁' lam)) := by
    have hδ_pos : (0 : ℝ) < 1 / (((p.eval lam : ℕ) : ℝ) + 1) := by positivity
    have hK_ge : 8 ≤ (K lam : ℝ) * (1 / (((p.eval lam : ℕ) : ℝ) + 1)) ^ 2 := by
      dsimp only [K]; push_cast
      have hne : (((p.eval lam : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      field_simp; exact le_rfl
    have hiid := statDist_iid_ge_three_fourths (ProbComp.eval (E.d₀ lam)) (ProbComp.eval (E.d₁ lam))
      hδ_pos (hfar lam hlam) hK_ge
    have heval_rep (d : ProbComp (List Bool)) :
        ProbComp.eval ((encList encBits) <$> OracleComp.replicate (K lam) d) =
          (PMF.iid (ProbComp.eval d) (K lam)).map fun v => encList encBits (List.ofFn v) := by
      rw [ProbComp.eval_map, eval_replicate_eq_iid_map_ofFn, PMF.map_comp]; rfl
    rw [heval_rep (E.d₀ lam), heval_rep (E.d₁ lam)]
    let φ : (Fin (K lam) → List Bool) → List Bool := fun v => encList encBits (List.ofFn v)
    have hφ_inj : Function.Injective φ := fun u v huv =>
      List.ofFn_inj.mp ((encList encBits).injective huv)
    obtain ⟨g, hg⟩ := hφ_inj.hasLeftInverse
    have hback (μ : PMF (Fin (K lam) → List Bool)) : (μ.map φ).map g = μ := by
      rw [PMF.map_comp]; have : g ∘ φ = id := funext hg; rw [this, PMF.map_id]
    have hle := statDist_map_le ((PMF.iid (ProbComp.eval (E.d₀ lam)) (K lam)).map φ)
      ((PMF.iid (ProbComp.eval (E.d₁ lam)) (K lam)).map φ) g
    rw [hback, hback] at hle
    exact hiid.trans hle
  -- Step 1b: Computational indistinguishability of `(d₀', d₁')` via `efid_replicate_indist`.
  have hcomp_amp (A : ClassicalQPT) :
      Negligible fun lam =>
        Real.toNNReal
          |(((ProbComp.eval (d₀' lam)).bind fun x =>
              A.evalBit (encPair encUnary encBits (lam, x))) true).toReal -
           (((ProbComp.eval (d₁' lam)).bind fun x =>
              A.evalBit (encPair encUnary encBits (lam, x))) true).toReal| :=
    efid_replicate_indist E K hK_pt A
  -- Step 2: Seeded evaluators with a common polynomial coin budget `r(lam)`.
  obtain ⟨c0, d0, eval0, heval0_pt, _, hlaw0⟩ := hd₀'_ppt.exists_total_seeded_evaluator
  obtain ⟨c1, d1, eval1, heval1_pt, _, hlaw1⟩ := hd₁'_ppt.exists_total_seeded_evaluator
  let r (lam : ℕ) : ℕ := c0 * (lam + 1) ^ d0 + c1 * (lam + 1) ^ d1 + lam
  let n (lam : ℕ) : ℕ := r lam + 1
  have hr_pt : ComputableInPolyTime r encUnary encUnary := by
    unfold r; fun_prop
  have hn_pt : ComputableInPolyTime n encUnary encUnary := hr_pt.unary_add' (.const 1)
  have hn_ge (lam : ℕ) : lam + 1 ≤ n lam := by dsimp [n, r]; omega
  let f_dist (lam : ℕ) (x : List Bool) : List Bool :=
    if x.headD false then eval1 lam x.tail else eval0 lam x.tail
  have hf_dist_pt : ComputableInPolyTime (fun p : ℕ × List Bool => f_dist p.1 p.2)
      (encPair encUnary encBits) encBits := by
    unfold f_dist
    have hlam := ComputableInPolyTime.fst encUnary encBits
    have hx := ComputableInPolyTime.snd encUnary encBits
    have hhd : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
        (encPair encUnary encBits) encBool := by fun_prop
    have htl : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.tail)
        (encPair encUnary encBits) encBits := by fun_prop
    exact hhd.ite (heval1_pt.comp (hlam.prod htl)) (heval0_pt.comp (hlam.prod htl))
  refine ⟨⟨n, hn_pt, hn_ge, f_dist, hf_dist_pt, fun A => ?_⟩⟩
  -- Build the 1-bit distinguisher `D_A` that runs `A` and outputs the head bit of its preimage.
  let D_A : ClassicalQPT := A.postprocess (fun w => [w.headD false]) (by fun_prop)
  have hD_neg := hcomp_amp D_A
  have hsmall := (hD_neg 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 16))
  filter_upwards [eventually_ge_atTop N0, hsmall] with lam hlam hadv
  simp only [pow_zero, one_mul] at hadv
  have hadvR :
      |(((ProbComp.eval (d₀' lam)).bind fun y =>
          D_A.evalBit (encPair encUnary encBits (lam, y))) true).toReal -
       (((ProbComp.eval (d₁' lam)).bind fun y =>
          D_A.evalBit (encPair encUnary encBits (lam, y))) true).toReal| < 1 / 16 := by
    have h := (NNReal.coe_lt_coe.mpr hadv)
    rw [Real.coe_toNNReal _ (abs_nonneg _)] at h
    simpa using h
  -- Relate `eval0`, `eval1` on uniform `r lam` bits to `d₀' lam`, `d₁' lam`.
  have hlaw0_lam : (BitString.uniformList (r lam)).map (eval0 lam) = ProbComp.eval (d₀' lam) :=
    (hlaw0 lam (r lam) (by simp only [encUnary_apply, List.length_replicate, r]; omega)).symm
  have hlaw1_lam : (BitString.uniformList (r lam)).map (eval1 lam) = ProbComp.eval (d₁' lam) :=
    (hlaw1 lam (r lam) (by simp only [encUnary_apply, List.length_replicate, r]; omega)).symm
  let d₀ := ProbComp.eval (d₀' lam)
  let d₁ := ProbComp.eval (d₁' lam)
  let q (y : List Bool) : ℝ := (D_A.evalBit (encPair encUnary encBits (lam, y)) true).toReal
  have hq0 (y : List Bool) : 0 ≤ q y := ENNReal.toReal_nonneg
  have hq1 (y : List Bool) : q y ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal (a := D_A.evalBit (encPair encUnary encBits (lam, y)) true)
      zero_le_one (by simpa using PMF.coe_le_one _ _)
  -- Project `(x, y) ↦ (x.headD false, y)` via `statDist_map_le`.
  let μ_real := (BitString.uniformList (n lam)).map fun x => (x, f_dist lam x)
  let μ_sim := (BitString.uniformList (n lam)).bind fun x =>
    (A.eval (encPair encUnary encBits (lam, f_dist lam x))).map fun x' => (x', f_dist lam x)
  let proj (p0 : List Bool × List Bool) : Bool × List Bool := (p0.1.headD false, p0.2)
  have hproj_le : statDist (μ_real.map proj) (μ_sim.map proj) ≤ statDist μ_real μ_sim :=
    statDist_map_le μ_real μ_sim proj
  -- Split `uniformList (r lam + 1)` into head bit `b` and tail `s`.
  have hunif_cons :
      BitString.uniformList (n lam) =
        (PMF.uniformOfFintype Bool).bind fun b =>
          (BitString.uniformList (r lam)).map fun s => b :: s := by
    ext w
    dsimp only [n, BitString.uniformList]
    let e : BitString (r lam + 1) ≃ Bool × BitString (r lam) :=
      (Fin.consEquiv (fun _ => Bool)).symm
    conv_lhs => rw [PMF.map_apply, ← Equiv.tsum_eq e.symm, tsum_prod', tsum_fintype,
      Fintype.sum_bool]
    conv_rhs => rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hside (b : Bool) :
        (∑' v : BitString (r lam),
          if w = List.ofFn (e.symm (b, v)) then
            PMF.uniformOfFintype (BitString (r lam + 1)) (e.symm (b, v))
          else 0) =
        PMF.uniformOfFintype Bool b *
          (((PMF.uniformOfFintype (BitString (r lam))).map List.ofFn).map
            (fun s => b :: s)) w := by
      rw [PMF.map_comp, PMF.map_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun v => ?_
      have hof : List.ofFn (e.symm (b, v)) = b :: List.ofFn v := by
        simp [e, List.ofFn_succ]
      rw [hof, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
      have hcard : ((Fintype.card (BitString (r lam + 1)) : ENNReal))⁻¹ =
          (Fintype.card Bool : ENNReal)⁻¹ * (Fintype.card (BitString (r lam)) : ENNReal)⁻¹ := by
        simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ',
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
      dsimp only [Function.comp_apply]
      by_cases hw : w = b :: List.ofFn v
      · rw [ite_eq_left hw, ite_eq_left hw, hcard]
      · rw [ite_eq_right hw, ite_eq_right hw, mul_zero]
    convert congrArg₂ (· + ·) (hside true) (hside false)
  have hreal_apply (b : Bool) (y : List Bool) :
      ((μ_real.map proj) (b, y)).toReal = (1 / 2 : ℝ) * (if b then (d₁ y).toReal else (d₀ y).toReal)
      := by
    dsimp only [μ_real, proj]
    rw [PMF.map_comp, hunif_cons, PMF.map_bind]
    have hinner (b' : Bool) :
        (((BitString.uniformList (r lam)).map fun s => b' :: s).map
          ((fun p0 : List Bool × List Bool => (p0.1.headD false, p0.2)) ∘
            fun x => (x, f_dist lam x))) =
        (if b' then d₁ else d₀).map fun y' => (b', y') := by
      rw [PMF.map_comp]
      cases b'
      · simp only [Bool.false_eq_true, ↓reduceIte, d₀, ← hlaw0_lam, PMF.map_comp]
        rfl
      · simp only [↓reduceIte, d₁, ← hlaw1_lam, PMF.map_comp]
        rfl
    simp_rw [hinner, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFintype_apply,
      Fintype.card_bool]
    have hsingle (b' : Bool) (μ : PMF (List Bool)) :
        (μ.map fun y' => (b', y')) (b, y) = if b = b' then μ y else 0 := by
      rw [PMF.map_apply]
      by_cases hb : b = b'
      · subst hb; rw [ite_eq_left rfl, tsum_eq_single y]
        · simp
        · intro y' hy'; simp [Ne.symm hy']
      · rw [ite_eq_right hb, tsum_eq_zero_iff]; intro y'; simp [hb]
    simp_rw [hsingle]
    have h2' : ((2 : ENNReal)⁻¹).toReal = 1 / 2 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
    cases b <;> simp [ENNReal.toReal_mul, h2']
  have hsim_apply (b : Bool) (y : List Bool) :
      ((μ_sim.map proj) (b, y)).toReal =
        (1 / 2 : ℝ) * ((d₀ y).toReal + (d₁ y).toReal) * (if b then q y else 1 - q y) := by
    have hDA_head (y' : List Bool) :
        ((A.eval (encPair encUnary encBits (lam, y'))).map fun x' => x'.headD false) =
          D_A.evalBit (encPair encUnary encBits (lam, y')) := by
      rw [ClassicalQPT.evalBit_eq]
      dsimp only [D_A]
      rw [ClassicalQPT.eval_postprocess, PMF.map_comp]
      rfl
    have hsim_eq :
        μ_sim.map proj =
          ((PMF.uniformOfFintype Bool).bind fun b0 => if b0 then d₁ else d₀).bind fun y' =>
            (D_A.evalBit (encPair encUnary encBits (lam, y'))).map fun b' => (b', y') := by
      dsimp only [μ_sim, proj]
      rw [PMF.map_bind, hunif_cons, PMF.bind_bind]
      conv_rhs => rw [PMF.bind_bind]
      congr 1; funext b0
      rw [PMF.bind_map]
      cases b0
      · simp only [Bool.false_eq_true, ↓reduceIte, d₀, ← hlaw0_lam, PMF.bind_map]
        congr 1; funext s
        dsimp only [Function.comp_apply, f_dist]
        rw [PMF.map_comp, ← hDA_head, PMF.map_comp]; rfl
      · simp only [↓reduceIte, d₁, ← hlaw1_lam, PMF.bind_map]
        congr 1; funext s
        dsimp only [Function.comp_apply, f_dist]
        rw [PMF.map_comp, ← hDA_head, PMF.map_comp]; rfl
    rw [hsim_eq, PMF.bind_apply]
    have hinner (y' : List Bool) :
        ((D_A.evalBit (encPair encUnary encBits (lam, y'))).map fun b' => (b', y')) (b, y) =
          if y = y' then D_A.evalBit (encPair encUnary encBits (lam, y')) b else 0 := by
      rw [PMF.map_apply]
      by_cases hy : y = y'
      · subst hy; rw [ite_eq_left rfl, tsum_eq_single b]
        · simp
        · intro b' hb'; simp [Ne.symm hb']
      · rw [ite_eq_right hy, tsum_eq_zero_iff]; intro b'; simp [hy]
    simp_rw [hinner]
    rw [tsum_eq_single y (fun y' hy' => by simp [Ne.symm hy']), ite_eq_left rfl]
    rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp_rw [PMF.uniformOfFintype_apply, Fintype.card_bool]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hfalse : (D_A.evalBit (encPair encUnary encBits (lam, y)) false).toReal = 1 - q y := by
      have h := (D_A.evalBit (encPair encUnary encBits (lam, y))).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at h
      have h1 := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at h1
      dsimp only [q]; linarith
    have h2 : (((2 : ℕ) : ENNReal)⁻¹).toReal = 1 / 2 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]; norm_num
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hfalse, h2]; ring
    · simp only [Bool.false_eq_true, ↓reduceIte, q, h2]; ring
  -- Evaluate `statDist (μ_real.map proj) (μ_sim.map proj)` explicitly.
  have hsd_proj :
      statDist (μ_real.map proj) (μ_sim.map proj) =
        (1 / 2 : ℝ) * ∑' y, |(d₁ y).toReal * (1 - q y) - (d₀ y).toReal * q y| := by
    rw [statDist_eq_half_tsum]
    have hprod_sum :
        (∑' p0 : Bool × List Bool, |((μ_real.map proj) p0).toReal - ((μ_sim.map proj) p0).toReal|) =
        (∑' y : List Bool, |((μ_real.map proj) (true, y)).toReal -
          ((μ_sim.map proj) (true, y)).toReal|) +
        (∑' y : List Bool, |((μ_real.map proj) (false, y)).toReal -
          ((μ_sim.map proj) (false, y)).toReal|) := by
      have hs := summable_abs_sub_pmf (μ_real.map proj) (μ_sim.map proj)
      rw [Summable.tsum_prod' hs (fun b => hs.comp_injective (fun _ _ h => (Prod.mk.inj h).2)),
        tsum_fintype, Fintype.sum_bool]
    rw [hprod_sum]
    have ht (y : List Bool) :
        |((μ_real.map proj) (true, y)).toReal - ((μ_sim.map proj) (true, y)).toReal| =
          (1 / 2 : ℝ) * |(d₁ y).toReal * (1 - q y) - (d₀ y).toReal * q y| := by
      rw [hreal_apply true y, hsim_apply true y]
      simp only [↓reduceIte]
      rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← abs_mul]; congr 1; ring
    have hf (y : List Bool) :
        |((μ_real.map proj) (false, y)).toReal - ((μ_sim.map proj) (false, y)).toReal| =
          (1 / 2 : ℝ) * |(d₁ y).toReal * (1 - q y) - (d₀ y).toReal * q y| := by
      rw [hreal_apply false y, hsim_apply false y]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← abs_mul, abs_sub_comm]; congr 1; ring
    simp_rw [ht, hf, tsum_mul_left]; ring
  -- Relate `∑' y, ((d₁ y).toReal - (d₀ y).toReal) * q y` to `D_A`'s advantage.
  have hadv_eq :
      |∑' y, ((d₁ y).toReal - (d₀ y).toReal) * q y| =
      |(((ProbComp.eval (d₀' lam)).bind fun y =>
          D_A.evalBit (encPair encUnary encBits (lam, y))) true).toReal -
       (((ProbComp.eval (d₁' lam)).bind fun y =>
          D_A.evalBit (encPair encUnary encBits (lam, y))) true).toReal| := by
    have hbind_eq (μ : PMF (List Bool)) :
        ((μ.bind fun y => D_A.evalBit (encPair encUnary encBits (lam, y))) true).toReal =
          ∑' y, (μ y).toReal * q y := by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun y =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      exact tsum_congr fun y => ENNReal.toReal_mul
    have hs0 : Summable (fun y => (d₀ y).toReal * q y) :=
      Summable.of_nonneg_of_le (fun y => mul_nonneg ENNReal.toReal_nonneg (hq0 y))
        (fun y => mul_le_of_le_one_right ENNReal.toReal_nonneg (hq1 y)) (summable_pmf_toReal d₀)
    have hs1 : Summable (fun y => (d₁ y).toReal * q y) :=
      Summable.of_nonneg_of_le (fun y => mul_nonneg ENNReal.toReal_nonneg (hq0 y))
        (fun y => mul_le_of_le_one_right ENNReal.toReal_nonneg (hq1 y)) (summable_pmf_toReal d₁)
    rw [hbind_eq d₀, hbind_eq d₁, abs_sub_comm, ← Summable.tsum_sub hs1 hs0]
    congr 1; exact tsum_congr fun y => by ring
  have hcs := dist_inversion_lower_bound d₀ d₁ q hq0 hq1
  rw [hadv_eq] at hcs
  have hsd34 : (3 / 4 : ℝ) ≤ statDist d₀ d₁ := hstat_amp lam hlam
  have hsd_sq : (9 / 16 : ℝ) ≤ (statDist d₀ d₁) ^ 2 := by nlinarith
  linarith

end Papers.arxiv_2506_19542
