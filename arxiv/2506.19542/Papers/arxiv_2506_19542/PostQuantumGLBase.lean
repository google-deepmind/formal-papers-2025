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

public import Papers.arxiv_2506_19542.ClassicalQPTLoop
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Basic
public import CslibFrontier.Crypto.Computational.GoldreichLevin.Parameters
public import CslibFrontier.Crypto.Computational.GoldreichLevin.WordDecoder
public import CslibFrontier.Crypto.Computational.Pseudoentropy.HashPair
import CslibFrontier.Crypto.Computational.OneWay.Normalize
import CslibFrontier.Crypto.Computational.Pseudoentropy.HashReduction
import CslibFrontier.Crypto.Computational.Pseudoentropy.OneWay
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.Guessing
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Post-Quantum Fresh-Query Goldreich–Levin and Pseudoentropy Pairs from Quantum OWFs

This module adapts the Goldreich–Levin hardcore-bit reduction and Holenstein's hashed-parity
pseudoentropy-pair theorem to uniform QPT adversaries (`ClassicalQPT`). Because quantum
adversaries cannot in general have their internal measurement randomness rewound or fixed as a
classical coin tape, the decoder executes independent fresh calls to the predictor on every
Goldreich–Levin query using `ClassicalQPT.evalLoop` with workspace reset between calls.

## Main definitions

* `Papers.arxiv_2506_19542.PQHasGap`: post-quantum pseudoentropy prediction gap for a
  `SamplablePair` against all uniform `ClassicalQPT` predictors.
* `Papers.arxiv_2506_19542.finPi`: finite product `PMF` over `Fin m → α`.
* `Papers.arxiv_2506_19542.randAgreement`, `Papers.arxiv_2506_19542.randInvertFixed`:
  fresh-query randomized parity agreement and Goldreich–Levin inversion.

## Main results

* `Papers.arxiv_2506_19542.QuantumOWF.exists_fixedOutputLength`: output-length normalization
  for `QuantumOWF`.
* `Papers.arxiv_2506_19542.randInvertFixed_success_ge_half`: pairwise-independent Chebyshev
  recovery guarantee for fresh-query randomized Goldreich–Levin decoding.
* `Papers.arxiv_2506_19542.QuantumOWF.exists_pqPseudoentropyPair`: every `QuantumOWF` yields a
  `SamplablePair` satisfying `PQHasGap pair (fun n => 1 / (2 * ((n : ℝ) + 7)))`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Cslib.Crypto
open Cslib.Crypto.GoldreichLevin Cslib.Crypto.Pseudoentropy BitString Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-! ### Post-Quantum Pseudoentropy Gap -/

/-- A `SamplablePair` has post-quantum prediction gap `gap` if every uniform `ClassicalQPT`
predictor eventually achieves signed correlation at most `1 - H(b | x) - gap n`. -/
@[expose] def PQHasGap (pair : SamplablePair) (gap : ℕ → ℝ) : Prop :=
  ∀ A : ClassicalQPT,
    ∀ᶠ n in atTop,
      2 * (((ProbComp.eval (pair.sample n)).bind fun xb =>
        (A.evalBit (encPair encUnary encBits (n, xb.1))).map fun b =>
          decide (b = xb.2)) true).toReal - 1 ≤
        1 - PMF.conditionalEntropy (pair.joint n) - gap n

/-- Monotonicity of `PQHasGap` under smaller gaps. -/
theorem PQHasGap.mono {pair : SamplablePair} {gap gap' : ℕ → ℝ}
    (h : PQHasGap pair gap) (hle : ∀ n, gap' n ≤ gap n) : PQHasGap pair gap' := by
  intro A
  filter_upwards [h A] with n hn
  linarith [hle n]

/-- Prediction error form of `PQHasGap`: every uniform `ClassicalQPT` predictor eventually has
misprediction probability at least `(H(b | x) + gap n) / 2`. -/
theorem PQHasGap.eventually_error_ge {pair : SamplablePair} {gap : ℕ → ℝ}
    (h : PQHasGap pair gap) (A : ClassicalQPT) :
    ∀ᶠ n in atTop,
      (PMF.conditionalEntropy (pair.joint n) + gap n) / 2 ≤
        (((ProbComp.eval (pair.sample n)).bind fun xb =>
          (A.evalBit (encPair encUnary encBits (n, xb.1))).map fun b =>
            decide (b ≠ xb.2)) true).toReal := by
  filter_upwards [h A] with n hn
  have hcomp :
      (((ProbComp.eval (pair.sample n)).bind fun xb =>
          (A.evalBit (encPair encUnary encBits (n, xb.1))).map fun b =>
            decide (b = xb.2)) true).toReal +
      (((ProbComp.eval (pair.sample n)).bind fun xb =>
          (A.evalBit (encPair encUnary encBits (n, xb.1))).map fun b =>
            decide (b ≠ xb.2)) true).toReal = 1 := by
    let p : PMF Bool := (ProbComp.eval (pair.sample n)).bind fun xb =>
      (A.evalBit (encPair encUnary encBits (n, xb.1))).map fun b => decide (b = xb.2)
    have hnot :
        ((ProbComp.eval (pair.sample n)).bind fun xb =>
          (A.evalBit (encPair encUnary encBits (n, xb.1))).map fun b => decide (b ≠ xb.2)) =
        p.map Bool.not := by
      dsimp only [p]
      rw [PMF.map_bind]
      congr 1; funext xb
      rw [PMF.map_comp]
      rfl
    rw [hnot]
    have hmapF : (p.map Bool.not true).toReal = (p false).toReal := by
      rw [PMF.map_apply]
      congr 1
      rw [tsum_eq_single false]
      · simp
      · intro b hb
        cases b
        · exact (hb rfl).elim
        · simp
    rw [hmapF]
    exact toReal_true_add_toReal_false p
  linarith

/-! ### Output-Length Normalization for `QuantumOWF` -/

/-- Every `QuantumOWF` yields a `QuantumOWF` whose output length depends only on the input length
and is computable in unary polynomial time. -/
theorem QuantumOWF.exists_fixedOutputLength (W : QuantumOWF) :
    ∃ (W' : QuantumOWF) (outLen : ℕ → ℕ),
      (∀ x : List Bool, (W'.f x).length = outLen x.length) ∧
      ComputableInPolyTime outLen encUnary encUnary := by
  obtain ⟨c, d, hsize⟩ := W.polyTime_f.polyBounded_length.exists_le
  let bound (n : ℕ) : ℕ := c * (n + 1) ^ d
  have hbound : ComputableInPolyTime bound encUnary encUnary := by
    dsimp only [bound]; fun_prop
  let g : List Bool → List Bool := OneWayNormalization.normalize W.f bound
  have hg_pt : ComputableInPolyTime g encBits encBits :=
    OneWayNormalization.computableInPolyTime_normalize W.polyTime_f hbound
  have hg_len (x : List Bool) : (g x).length = 2 * bound x.length + 1 :=
    BitString.length_padWord (hsize x)
  have hg_ow : ∀ A : ClassicalQPT,
      Negligible fun lam =>
        (((BitString.uniformList lam).bind fun x =>
          (A.eval (encPair encUnary encBits (lam, g x))).map fun x' =>
            decide (g x' = g x)) true).toNNReal := by
    intro A
    let decIn := Decoder.pair Decoder.unary Decoder.bits
    let prep (raw : List Bool) : List Bool :=
      let (lam, y) := decIn.decode raw
      encPair encUnary encBits (lam, BitString.padWord (bound lam) y)
    have hprep_pt : ComputableInPolyTime prep encBits encBits := by
      have hlam : ComputableInPolyTime (fun raw => (decIn.decode raw).1) encBits encUnary :=
        (ComputableInPolyTime.fst encUnary encBits).comp decIn.computableInPolyTime
      have hy : ComputableInPolyTime (fun raw => (decIn.decode raw).2) encBits encBits :=
        (ComputableInPolyTime.snd encUnary encBits).comp decIn.computableInPolyTime
      have hpad : ComputableInPolyTime
          (fun raw => BitString.padWord (bound (decIn.decode raw).1) (decIn.decode raw).2)
          encBits encBits :=
        ComputableInPolyTime.bitsPadWord (hbound.comp hlam) hy
      exact (ComputableInPolyTime.of_eq (f := encPair encUnary encBits) (encOut := encBits)
        fun _ => rfl).comp (hlam.prod hpad)
    let A' : ClassicalQPT := A.bindProb (fun raw => pure (prep raw)) hprep_pt.isPPTOn
    have hA'_eval (lam : ℕ) (y : List Bool) :
        A'.eval (encPair encUnary encBits (lam, y)) =
          A.eval (encPair encUnary encBits (lam, BitString.padWord (bound lam) y)) := by
      dsimp only [A']
      rw [ClassicalQPT.eval_bindProb, ProbComp.eval_pure, PMF.pure_bind]
      change A.eval (let (lam', y') := decIn.decode (encPair encUnary encBits (lam, y));
        encPair encUnary encBits (lam', BitString.padWord (bound lam') y')) = _
      rw [decIn.decode_enc]
    refine negligible_of_le (W.oneWay A') fun lam => ?_
    apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ (BitString.uniformList lam).support
    · have hxlen : x.length = lam := BitString.length_of_mem_support_uniformList hx
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [hA'_eval]
      have hgx : g x = BitString.padWord (bound lam) (W.f x) := by
        simp only [g, OneWayNormalization.normalize, hxlen]
      rw [hgx, PMF.map_apply, PMF.map_apply]
      refine tsum_le_tsum fun x' => ?_
      by_cases heq : g x' = BitString.padWord (bound lam) (W.f x)
      · have hfx : W.f x' = W.f x := BitString.word_eq_of_padWord_eq heq
        simp [heq, hfx]
      · simp [heq]
    · have h0 : BitString.uniformList lam x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hx
      simp [h0]
  refine ⟨⟨g, hg_pt, hg_ow⟩, fun n => 2 * bound n + 1, hg_len, by fun_prop⟩

/-! ### Finite Product PMFs (`finPi`) and Deterministic-Query Loop Evaluation -/

/-- Finite independent product distribution on `Fin m → α`. -/
noncomputable def finPi {α : Type*} : ∀ {m : ℕ}, (Fin m → PMF α) → PMF (Fin m → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, p =>
    (finPi (fun i => p i.castSucc)).bind fun f =>
      (p (Fin.last _)).map fun a => Fin.snoc (α := fun _ => α) f a

/-- Exact point mass of `finPi` as a product over `Fin m`. -/
theorem finPi_apply {α : Type*} : ∀ {m : ℕ} (p : Fin m → PMF α) (f : Fin m → α),
    finPi p f = ∏ i : Fin m, p i (f i)
  | 0, _, f => by
    have hf : f = Fin.elim0 := funext fun i => i.elim0
    subst hf; simp [finPi]
  | m + 1, p, f => by
    rw [finPi, PMF.bind_apply, Fin.prod_univ_castSucc]
    rw [tsum_eq_single (Fin.init f)]
    · rw [finPi_apply, PMF.map_apply, tsum_eq_single (f (Fin.last m))]
      · have hsnoc : Fin.snoc (α := fun _ => α) (Fin.init f) (f (Fin.last m)) = f :=
          Fin.snoc_init_self f
        simp [hsnoc, Fin.init]
      · intro a ha
        have hne : f ≠ Fin.snoc (α := fun _ => α) (Fin.init f) a := fun h => by
          have := congrFun h (Fin.last m)
          rw [Fin.snoc_last] at this
          exact ha this.symm
        simp [hne]
    · intro g hg
      have hz : ((p (Fin.last m)).map fun a => Fin.snoc (α := fun _ => α) g a) f = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]; intro a
        have hne : f ≠ Fin.snoc (α := fun _ => α) g a := fun h => by
          apply hg; funext i
          have := congrFun h i.castSucc
          rw [Fin.snoc_castSucc] at this
          exact this.symm
        simp [hne]
      rw [hz, mul_zero]

/-- Single-coordinate marginal of `finPi`. -/
theorem finPi_map_eval {α : Type*} : ∀ {m : ℕ} (p : Fin m → PMF α) (i : Fin m),
    (finPi p).map (fun f => f i) = p i
  | 0, _, i => i.elim0
  | m + 1, p, i => by
    rw [finPi, PMF.map_bind]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hconst :
          (fun f : Fin m → α =>
            ((p (Fin.last m)).map fun a => Fin.snoc (α := fun _ => α) f a).map
              fun g => g (Fin.last m)) = fun _ => p (Fin.last m) := by
        funext f; rw [PMF.map_comp]
        have hfun : (fun a => Fin.snoc (α := fun _ => α) f a (Fin.last m)) = id :=
          funext fun a => by simp [Fin.snoc_last]
        exact (congrArg (fun h => (p (Fin.last m)).map h) hfun).trans (PMF.map_id _)
      rw [hconst, PMF.bind_const]
    · have hstep :
          (fun f : Fin m → α =>
            ((p (Fin.last m)).map fun a => Fin.snoc (α := fun _ => α) f a).map
              fun g => g j.castSucc) = fun f => PMF.pure (f j) := by
        funext f; rw [PMF.map_comp]
        have hfun : (fun a => Fin.snoc (α := fun _ => α) f a j.castSucc) = fun _ => f j :=
          funext fun a => by simp [Fin.snoc_castSucc]
        exact (congrArg (fun h => (p (Fin.last m)).map h) hfun).trans (PMF.map_const _ _)
      rw [hstep]
      exact finPi_map_eval (fun k => p k.castSucc) j

/-- Two-coordinate joint marginal of `finPi` at distinct indices `i ≠ j`. -/
theorem finPi_map_pair {α : Type*} : ∀ {m : ℕ} (p : Fin m → PMF α) (i j : Fin m), i ≠ j →
    (finPi p).map (fun f => (f i, f j)) =
      (p i).bind fun a => (p j).map fun b => (a, b)
  | 0, _, i, _, _ => i.elim0
  | m + 1, p, i, j, hij => by
    rw [finPi, PMF.map_bind]
    revert hij
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) j
      have hstep :
          (fun f : Fin m → α =>
            ((p (Fin.last m)).map fun a => Fin.snoc (α := fun _ => α) f a).map
              fun g => (g (Fin.last m), g j'.castSucc)) =
          fun f => (p (Fin.last m)).map fun a => (a, f j') := by
        funext f; rw [PMF.map_comp]; congr 1; funext a
        simp [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hstep]
      calc (finPi fun k => p k.castSucc).bind (fun f => (p (Fin.last m)).map fun a => (a, f j'))
          = (p (Fin.last m)).bind fun a =>
              (finPi fun k => p k.castSucc).map fun f => (a, f j') := by
            simp only [PMF.map]; exact PMF.bind_comm _ _ _
        _ = (p (Fin.last m)).bind fun a => (p j'.castSucc).map fun b => (a, b) := by
            congr 1; funext a
            rw [← finPi_map_eval (fun k => p k.castSucc) j', PMF.map_comp]; rfl
    · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
      · have hstep :
            (fun f : Fin m → α =>
              ((p (Fin.last m)).map fun a => Fin.snoc (α := fun _ => α) f a).map
                fun g => (g i'.castSucc, g (Fin.last m))) =
            fun f => (p (Fin.last m)).map fun b => (f i', b) := by
          funext f; rw [PMF.map_comp]; congr 1; funext b
          simp [Fin.snoc_last, Fin.snoc_castSucc]
        rw [hstep]
        rw [← finPi_map_eval (fun k => p k.castSucc) i', PMF.bind_map]; rfl
      · have hne : i' ≠ j' := fun h => hij' (by rw [h])
        have hstep :
            (fun f : Fin m → α =>
              ((p (Fin.last m)).map fun a => Fin.snoc (α := fun _ => α) f a).map
                fun g => (g i'.castSucc, g j'.castSucc)) =
            fun f => PMF.pure (f i', f j') := by
          funext f; rw [PMF.map_comp]
          have hfun : (fun a =>
              (Fin.snoc (α := fun _ => α) f a i'.castSucc,
                Fin.snoc (α := fun _ => α) f a j'.castSucc)) =
              fun _ => (f i', f j') := funext fun a => by simp [Fin.snoc_castSucc]
          exact (congrArg (fun h => (p (Fin.last m)).map h) hfun).trans (PMF.map_const _ _)
        rw [hstep]
        exact finPi_map_pair (fun k => p k.castSucc) i' j' hne

/-- Unrolling `bindIterate` for a counter-driven loop of `m` independent fresh calls collecting
their outputs into a list reproduces `(finPi p).map List.ofFn`. -/
theorem bindIterate_collect_eq_finPi {α : Type*} (O : ℕ → PMF α) (m : ℕ) :
    let step (st : ℕ × List α) : PMF (ℕ × List α) :=
      (O st.1).map fun a => (st.1 + 1, st.2 ++ [a])
    (bindIterate m step (0, [])).map Prod.snd =
      (finPi fun t : Fin m => O t.val).map List.ofFn := by
  intro step
  have hfull (k : ℕ) :
      bindIterate k step (0, []) =
        (finPi fun t : Fin k => O t.val).map fun f => (k, List.ofFn f) := by
    induction k with
    | zero =>
      simp [bindIterate_zero, finPi]
    | succ k ih =>
      rw [bindIterate_succ, ih, PMF.bind_map, finPi, PMF.map_bind]
      congr 1; funext f
      dsimp only [Function.comp_apply, step]
      rw [PMF.map_comp]
      congr 1; funext a
      congr 1
      rw [List.ofFn_succ']
      simp [Fin.snoc_last]
  rw [hfull m, PMF.map_comp]
  rfl

/-! ### Fresh-Query Randomized Goldreich–Levin Decoding -/

/-- The canonical ordered list of nonempty subsets of `Fin k`, matching `nonzeroSelectors k`. -/
def nonemptySubsetList (k : ℕ) : List (Finset (Fin k)) :=
  ((BitString.enum k).map BitString.supportEquiv).filter (fun s => decide s.Nonempty)

/-- `nonemptySubsetList k` has no duplicates. -/
theorem nodup_nonemptySubsetList (k : ℕ) : (nonemptySubsetList k).Nodup :=
  ((BitString.nodup_enum k).map BitString.supportEquiv.injective).filter _

/-- Every nonempty subset of `Fin k` appears in `nonemptySubsetList k`. -/
theorem mem_nonemptySubsetList_iff {k : ℕ} (s : Finset (Fin k)) :
    s ∈ nonemptySubsetList k ↔ s.Nonempty := by
  simp only [nonemptySubsetList, List.mem_filter, List.mem_map, decide_eq_true_eq,
    and_iff_right_iff_imp]
  intro _
  exact ⟨BitString.supportEquiv.symm s, BitString.mem_enum _ _, by simp⟩

/-- `nonemptySubsetList k` has length `2 ^ k - 1`. -/
@[simp] theorem length_nonemptySubsetList (k : ℕ) :
    (nonemptySubsetList k).length = 2 ^ k - 1 := by
  have htoFinset : (nonemptySubsetList k).toFinset = nonemptySubsets k := by
    ext s
    simp [mem_nonemptySubsetList_iff, mem_nonemptySubsets]
  rw [← List.toFinset_card_of_nodup (nodup_nonemptySubsetList k), htoFinset, card_nonemptySubsets]

/-- Mapping indicator vectors over `nonemptySubsetList k` reproduces `nonzeroSelectors k`. -/
theorem nonzeroSelectors_eq_map_nonemptySubsetList (k : ℕ) :
    nonzeroSelectors k =
      (nonemptySubsetList k).map (fun s => List.ofFn (fun i : Fin k => decide (i ∈ s))) := by
  simp only [nonzeroSelectors, enumList, nonemptySubsetList, List.filter_map, List.map_map,
    Function.comp_def, BitString.supportEquiv_apply, Finset.mem_filter, Finset.mem_univ,
    true_and, Bool.decide_coe]
  congr 2 with guess : 1
  apply Bool.eq_iff_iff.mpr
  simp [Finset.Nonempty]

/-- Length of `nonzeroSelectors k` is `2 ^ k - 1`. -/
@[simp] theorem length_nonzeroSelectors (k : ℕ) : (nonzeroSelectors k).length = 2 ^ k - 1 := by
  rw [nonzeroSelectors_eq_map_nonemptySubsetList, List.length_map, length_nonemptySubsetList]

/-- The `j`-th nonempty subset of `Fin k`. -/
@[expose] def selSubset (k : ℕ) (j : Fin (2 ^ k - 1)) : Finset (Fin k) :=
  (nonemptySubsetList k)[j.val]'(by rw [length_nonemptySubsetList]; exact j.isLt)

/-- Indexing formula for `selSubset`. -/
theorem selSubset_eq (k : ℕ) (j : Fin (2 ^ k - 1)) :
    selSubset k j =
      (nonemptySubsetList k)[j.val]'(by rw [length_nonemptySubsetList]; exact j.isLt) := rfl

/-- Every `selSubset k j` is nonempty. -/
theorem selSubset_nonempty (k : ℕ) (j : Fin (2 ^ k - 1)) : (selSubset k j).Nonempty :=
  (mem_nonemptySubsetList_iff _).mp (List.getElem_mem _)

/-- `selSubset k` is injective across `Fin (2 ^ k - 1)`. -/
theorem selSubset_injective (k : ℕ) : Function.Injective (selSubset k) := by
  intro j₁ j₂ h
  have hnd := List.nodup_iff_injective_getElem.mp (nodup_nonemptySubsetList k)
  have hi : j₁.val < (nonemptySubsetList k).length := by
    rw [length_nonemptySubsetList]; exact j₁.isLt
  have hj : j₂.val < (nonemptySubsetList k).length := by
    rw [length_nonemptySubsetList]; exact j₂.isLt
  have heq := @hnd ⟨j₁.val, hi⟩ ⟨j₂.val, hj⟩ h
  exact Fin.ext (congrArg (Fin.val : Fin (nonemptySubsetList k).length → ℕ) heq)

/-- Agreement of a randomized parity oracle `O` with `x ⬝ᵥ r` averaged over uniform `r`. -/
noncomputable def randAgreement {n : ℕ} (O : BitString n → PMF Bool) (x : BitString n) : ℝ :=
  ∑ r : BitString n, (PMF.uniformOfFintype (BitString n) r).toReal * ((O r) (x ⬝ᵥ r)).toReal

/-- `randAgreement` lies in `[0, 1]`. -/
theorem randAgreement_mem_Icc {n : ℕ} (O : BitString n → PMF Bool) (x : BitString n) :
    randAgreement O x ∈ Set.Icc 0 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  exact PMF.sum_mul_le _ _ 1 fun r =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (O r) (x ⬝ᵥ r))

/-- `randAgreement` equals the exact probability that a random query predicts `x ⬝ᵥ r`. -/
theorem randAgreement_eq_prob {n : ℕ} (O : BitString n → PMF Bool) (x : BitString n) :
    randAgreement O x =
      (((PMF.uniformOfFintype (BitString n)).bind fun r =>
        (O r).map fun b => decide (b = x ⬝ᵥ r)) true).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ENNReal.toReal_mul]; congr 1
  rw [PMF.map_apply]
  congr 1
  rw [tsum_eq_single (x ⬝ᵥ r)]
  · simp
  · intro b hb; simp [hb]

/-- Corrected vote for coordinate `i` from a pre-queried answer row `ansRow` and parity guess. -/
@[expose] def randVote {k : ℕ} (ansRow : Fin (2 ^ k - 1) → Bool) (guess : BitString k)
    (j : Fin (2 ^ k - 1)) : Bool :=
  ansRow j ^^ ∑ l ∈ selSubset k j, guess l

/-- Vote formula for `randVote`. -/
theorem randVote_eq {k : ℕ} (ansRow : Fin (2 ^ k - 1) → Bool) (guess : BitString k)
    (j : Fin (2 ^ k - 1)) :
    randVote ansRow guess j = (ansRow j ^^ ∑ l ∈ selSubset k j, guess l) := rfl

/-- Candidate decoded from an answer table `ans : Fin n → Fin (2 ^ k - 1) → Bool` and guess. -/
@[expose] def randCandidate {n k : ℕ} (ans : Fin n → Fin (2 ^ k - 1) → Bool) (guess : BitString k) :
    BitString n :=
  fun i => BitString.strictMajorityOn Finset.univ (randVote (ans i) guess)

/-- Ordered list of all `2 ^ k` candidates decoded from an answer table. -/
@[expose] def randCandidateList {n k : ℕ} (ans : Fin n → Fin (2 ^ k - 1) → Bool) :
    List (BitString n) :=
  (BitString.enum k).map (randCandidate ans)

/-- Enumeration formula for `randCandidateList`. -/
theorem randCandidateList_eq {n k : ℕ} (ans : Fin n → Fin (2 ^ k - 1) → Bool) :
    randCandidateList ans = (BitString.enum k).map (randCandidate ans) := rfl

/-- Fresh-query Goldreich–Levin inverter for a randomized oracle `O : BitString n → PMF Bool`. -/
@[expose] noncomputable def randInvertFixed {n : ℕ} {Image : Type*} [BEq Image]
    (f : BitString n → Image) (O : BitString n → PMF Bool) (k : ℕ) (image : Image) :
    PMF (BitString n) :=
  (PMF.uniformOfFintype (Fin k → BitString n)).bind fun masks =>
    (finPi fun i : Fin n =>
      finPi fun j : Fin (2 ^ k - 1) =>
        O (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l)).map fun ans =>
      checkCandidates f image (randCandidateList ans)

/-- Distribution expansion of `randInvertFixed`. -/
theorem randInvertFixed_eq {n : ℕ} {Image : Type*} [BEq Image]
    (f : BitString n → Image) (O : BitString n → PMF Bool) (k : ℕ) (image : Image) :
    randInvertFixed f O k image =
      (PMF.uniformOfFintype (Fin k → BitString n)).bind fun masks =>
        (finPi fun i : Fin n =>
          finPi fun j : Fin (2 ^ k - 1) =>
            O (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l)).map fun ans =>
          checkCandidates f image (randCandidateList ans) := rfl

/-- Re-encoding images injectively preserves `randInvertFixed`. -/
theorem randInvertFixed_comp_injective {n : ℕ} {Image Encoded : Type*}
    [BEq Image] [LawfulBEq Image] [BEq Encoded] [LawfulBEq Encoded]
    (f : BitString n → Image) (encode : Image → Encoded) (hencode : Function.Injective encode)
    (O : BitString n → PMF Bool) (k : ℕ) (image : Image) :
    randInvertFixed (encode ∘ f) O k (encode image) = randInvertFixed f O k image := by
  have heq (a b : Image) : (encode a == encode b) = (a == b) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, hencode.eq_iff]
  simp only [randInvertFixed, checkCandidates, Function.comp_apply, heq]

/-- Helper: uniform shift of a nonempty subset sum of base masks is uniform on `BitString n`. -/
private theorem randQuery_uniform {n k : ℕ} (i : Fin n) (s : Finset (Fin k)) (hs : s.Nonempty) :
    (PMF.uniformOfFintype (Fin k → BitString n)).map
        (fun masks => Pi.single i 1 + ∑ l ∈ s, masks l) =
      PMF.uniformOfFintype (BitString n) := by
  change (PMF.uniformOfFintype (Fin k → BitString n)).map
    ((Pi.single i 1 + ·) ∘ (fun masks => ∑ l ∈ s, masks l)) = _
  rw [← PMF.map_comp, PMF.uniformOfFintype_map_sum s hs, PMF.uniformOfFintype_map_add_left]

/-- Helper: uniform shift of two distinct nonempty subset sums is uniform on pairs. -/
private theorem randQuery_pair_uniform {n k : ℕ} (i : Fin n)
    (s t : Finset (Fin k)) (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ≠ t) :
    (PMF.uniformOfFintype (Fin k → BitString n)).map
        (fun masks => (Pi.single i 1 + ∑ l ∈ s, masks l,
          Pi.single i 1 + ∑ l ∈ t, masks l)) =
      PMF.uniformOfFintype (BitString n × BitString n) := by
  change (PMF.uniformOfFintype (Fin k → BitString n)).map
    (((Pi.single i 1, Pi.single i 1) + ·) ∘
      (fun masks => (∑ l ∈ s, masks l, ∑ l ∈ t, masks l))) = _
  rw [← PMF.map_comp, PMF.uniformOfFintype_map_sum_pair s t hs ht hst,
    PMF.uniformOfFintype_map_add_left]

/-- Single-coordinate Chebyshev bound for fresh-query randomized Goldreich–Levin voting. -/
private theorem randCoord_failure_le {n k : ℕ} (O : BitString n → PMF Bool)
    (x : BitString n) (i : Fin n) (ε : ℝ) (hε : 0 < ε) (hk : 0 < k)
    (hagree : 1 / 2 + ε ≤ randAgreement O x) :
    (((PMF.uniformOfFintype (Fin k → BitString n)).bind fun masks =>
      (finPi fun j : Fin (2 ^ k - 1) =>
        O (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l)).map fun ansRow =>
        decide (BitString.strictMajorityOn Finset.univ
          (randVote ansRow (fun l => x ⬝ᵥ masks l)) ≠ x i)) true).toReal ≤
      1 / (4 * ε ^ 2 * (2 ^ k - 1 : ℕ)) := by
  classical
  let M : ℕ := 2 ^ k - 1
  have hM_pos : 0 < M := Nat.sub_pos_of_lt (Nat.one_lt_pow hk.ne' (by decide))
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let μ : ℝ := randAgreement O x
  let q (masks : Fin k → BitString n) (j : Fin M) : BitString n :=
    Pi.single i 1 + ∑ l ∈ selSubset k j, masks l
  let pMask := PMF.uniformOfFintype (Fin k → BitString n)
  let pRow (masks : Fin k → BitString n) : PMF (Fin M → Bool) :=
    finPi fun j : Fin M => O (q masks j)
  let X (masks : Fin k → BitString n) (ansRow : Fin M → Bool) (j : Fin M) : ℝ :=
    if ansRow j = x ⬝ᵥ q masks j then 1 else 0
  let Y (masks : Fin k → BitString n) (ansRow : Fin M → Bool) : ℝ :=
    ∑ j : Fin M, X masks ansRow j
  have hfail_Y (masks : Fin k → BitString n) (ansRow : Fin M → Bool)
      (hfail : BitString.strictMajorityOn Finset.univ
        (randVote ansRow (fun l => x ⬝ᵥ masks l)) ≠ x i) :
      ((M : ℝ) * ε) ^ 2 ≤ (Y masks ansRow - (M : ℝ) * μ) ^ 2 := by
    have hcard := BitString.card_filter_eq_le_half_of_strictMajorityOn_ne
      Finset.univ (randVote ansRow (fun l => x ⬝ᵥ masks l)) (x i) hfail
    have h2le : 2 * (Finset.univ.filter fun j : Fin M =>
        randVote ansRow (fun l => x ⬝ᵥ masks l) j = x i).card ≤ M := by
      have h := (Nat.mul_le_mul_left 2 hcard).trans (Nat.mul_div_le _ 2)
      simpa [M] using h
    have hvote_iff (j : Fin M) :
        randVote ansRow (fun l => x ⬝ᵥ masks l) j = x i ↔ ansRow j = x ⬝ᵥ q masks j := by
      dsimp only [randVote, q]
      rw [dotProduct_add, dotProduct_single_one, dotProduct_sum]
      simp only [Bool.add_eq_xor]
      generalize ansRow j = a
      generalize (∑ l ∈ selSubset k j, x ⬝ᵥ masks l) = b
      cases a <;> cases b <;> cases x i <;> decide
    have hY_eq : Y masks ansRow =
        ((Finset.univ.filter fun j : Fin M =>
          randVote ansRow (fun l => x ⬝ᵥ masks l) j = x i).card : ℝ) := by
      dsimp only [Y, X]
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun j _ => by simp [hvote_iff j]
    have hY_le : Y masks ansRow ≤ (M : ℝ) / 2 := by
      rw [hY_eq]
      have hR : (2 : ℝ) * ((Finset.univ.filter fun j : Fin M =>
          randVote ansRow (fun l => x ⬝ᵥ masks l) j = x i).card : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast h2le
      linarith
    have hdiff : (M : ℝ) * ε ≤ (M : ℝ) * μ - Y masks ansRow := by nlinarith
    have hsq : ((M : ℝ) * ε) ^ 2 ≤ ((M : ℝ) * μ - Y masks ansRow) ^ 2 := by
      nlinarith [mul_pos hMR_pos hε]
    linarith [show ((M : ℝ) * μ - Y masks ansRow) ^ 2 = (Y masks ansRow - (M : ℝ) * μ) ^ 2 by ring]
  have hprob_eq :
      ((pMask.bind fun masks =>
        (pRow masks).map fun ansRow =>
          decide (BitString.strictMajorityOn Finset.univ
            (randVote ansRow (fun l => x ⬝ᵥ masks l)) ≠ x i)) true).toReal =
      ∑ masks, (pMask masks).toReal *
        ∑ ansRow, (pRow masks ansRow).toReal *
          if BitString.strictMajorityOn Finset.univ
            (randVote ansRow (fun l => x ⬝ᵥ masks l)) ≠ x i then (1 : ℝ) else 0 := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun masks _ => ?_
    rw [ENNReal.toReal_mul]; congr 1
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    refine Finset.sum_congr rfl fun ansRow _ => ?_
    by_cases h : BitString.strictMajorityOn Finset.univ
        (randVote ansRow (fun l => x ⬝ᵥ masks l)) ≠ x i
    · rw [ite_eq_left (by simp [h]), ite_eq_left h, mul_one]
    · rw [ite_eq_right (by simp [h]), ite_eq_right h, ENNReal.toReal_zero, mul_zero]
  have hmarkov :
      ((M : ℝ) * ε) ^ 2 *
        (∑ masks, (pMask masks).toReal *
          ∑ ansRow, (pRow masks ansRow).toReal *
            if BitString.strictMajorityOn Finset.univ
              (randVote ansRow (fun l => x ⬝ᵥ masks l)) ≠ x i then (1 : ℝ) else 0) ≤
      ∑ masks, (pMask masks).toReal *
        ∑ ansRow, (pRow masks ansRow).toReal * (Y masks ansRow - (M : ℝ) * μ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun masks _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ansRow _ => ?_) ENNReal.toReal_nonneg
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases h : BitString.strictMajorityOn Finset.univ
        (randVote ansRow (fun l => x ⬝ᵥ masks l)) ≠ x i
    · rw [ite_eq_left h, mul_one]; exact hfail_Y masks ansRow h
    · rw [ite_eq_right h, mul_zero]; positivity
  have hvar_expand :
      (∑ masks, (pMask masks).toReal *
        ∑ ansRow, (pRow masks ansRow).toReal * (Y masks ansRow - (M : ℝ) * μ) ^ 2) =
      ∑ j₁ : Fin M, ∑ j₂ : Fin M,
        ∑ masks, (pMask masks).toReal *
          ∑ ansRow, (pRow masks ansRow).toReal *
            ((X masks ansRow j₁ - μ) * (X masks ansRow j₂ - μ)) := by
    have hinner_exp (masks : Fin k → BitString n) :
        (∑ ansRow, (pRow masks ansRow).toReal * (Y masks ansRow - (M : ℝ) * μ) ^ 2) =
        ∑ j₁ : Fin M, ∑ j₂ : Fin M,
          ∑ ansRow, (pRow masks ansRow).toReal *
            ((X masks ansRow j₁ - μ) * (X masks ansRow j₂ - μ)) := by
      have hpt (ansRow : Fin M → Bool) :
          (Y masks ansRow - (M : ℝ) * μ) ^ 2 =
            ∑ j₁ : Fin M, ∑ j₂ : Fin M, (X masks ansRow j₁ - μ) * (X masks ansRow j₂ - μ) := by
        have hsub : Y masks ansRow - (M : ℝ) * μ = ∑ j : Fin M, (X masks ansRow j - μ) := by
          dsimp only [Y]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        rw [hsub, sq, Finset.sum_mul_sum]
      simp_rw [hpt, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
    simp_rw [hinner_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
  have hdiag (j : Fin M) :
      (∑ masks, (pMask masks).toReal *
        ∑ ansRow, (pRow masks ansRow).toReal *
          ((X masks ansRow j - μ) * (X masks ansRow j - μ))) ≤ 1 / 4 := by
    have hinner (masks : Fin k → BitString n) :
        (∑ ansRow, (pRow masks ansRow).toReal *
          ((X masks ansRow j - μ) * (X masks ansRow j - μ))) =
        ((O (q masks j) (x ⬝ᵥ q masks j)).toReal) * (1 - 2 * μ) + μ ^ 2 := by
      let f_b (b : Bool) : ℝ := ((if b = x ⬝ᵥ q masks j then (1 : ℝ) else 0) - μ) *
        ((if b = x ⬝ᵥ q masks j then (1 : ℝ) else 0) - μ)
      have h1 : (∑ ansRow, (pRow masks ansRow).toReal *
            ((X masks ansRow j - μ) * (X masks ansRow j - μ))) =
          ∑ b : Bool, (O (q masks j) b).toReal * f_b b := by
        have hm := PMF.sum_map_mul (pRow masks) (fun ansRow : Fin M → Bool => ansRow j) f_b
        rw [finPi_map_eval] at hm
        exact hm.symm
      rw [h1]
      have hsum1 := toReal_true_add_toReal_false (O (q masks j))
      cases hbit : x ⬝ᵥ q masks j <;>
        simp [f_b, hbit] <;> nlinarith
    simp_rw [hinner]
    have havg :
        (∑ masks, (pMask masks).toReal * ((O (q masks j) (x ⬝ᵥ q masks j)).toReal)) = μ := by
      have hm := PMF.sum_map_mul pMask (fun masks => q masks j)
        (fun r => (O r (x ⬝ᵥ r)).toReal)
      rw [randQuery_uniform i (selSubset k j) (selSubset_nonempty k j)] at hm
      exact hm.symm
    have htot : ∑ masks, (pMask masks).toReal = 1 := PMF.sum_toReal pMask
    have hcalc :
        (∑ masks, (pMask masks).toReal *
          (((O (q masks j) (x ⬝ᵥ q masks j)).toReal) * (1 - 2 * μ) + μ ^ 2)) =
        μ * (1 - μ) := by
      simp_rw [mul_add, ← mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, havg, htot, one_mul]
      ring
    rw [hcalc]
    nlinarith [sq_nonneg (μ - 1 / 2)]
  have hoff (j₁ j₂ : Fin M) (hne : j₁ ≠ j₂) :
      (∑ masks, (pMask masks).toReal *
        ∑ ansRow, (pRow masks ansRow).toReal *
          ((X masks ansRow j₁ - μ) * (X masks ansRow j₂ - μ))) = 0 := by
    have hinner (masks : Fin k → BitString n) :
        (∑ ansRow, (pRow masks ansRow).toReal *
          ((X masks ansRow j₁ - μ) * (X masks ansRow j₂ - μ))) =
        ((O (q masks j₁) (x ⬝ᵥ q masks j₁)).toReal - μ) *
        ((O (q masks j₂) (x ⬝ᵥ q masks j₂)).toReal - μ) := by
      let f₁ (b : Bool) : ℝ := (if b = x ⬝ᵥ q masks j₁ then (1 : ℝ) else 0) - μ
      let f₂ (b : Bool) : ℝ := (if b = x ⬝ᵥ q masks j₂ then (1 : ℝ) else 0) - μ
      have hm := PMF.sum_map_mul (pRow masks)
        (fun ansRow : Fin M → Bool => (ansRow j₁, ansRow j₂))
        (fun p => f₁ p.1 * f₂ p.2)
      rw [finPi_map_pair _ j₁ j₂ hne, PMF.sum_bind_mul] at hm
      have h2 :
          (∑ a : Bool, (O (q masks j₁) a).toReal *
            ∑ p : Bool × Bool, (((O (q masks j₂)).map fun b => (a, b)) p).toReal *
              (f₁ p.1 * f₂ p.2)) =
          (∑ a : Bool, (O (q masks j₁) a).toReal * f₁ a) *
          (∑ b : Bool, (O (q masks j₂) b).toReal * f₂ b) := by
        simp_rw [PMF.sum_map_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      have heval (j : Fin M) :
          (∑ b : Bool, (O (q masks j) b).toReal *
            ((if b = x ⬝ᵥ q masks j then (1 : ℝ) else 0) - μ)) =
          (O (q masks j) (x ⬝ᵥ q masks j)).toReal - μ := by
        have hsum1 := toReal_true_add_toReal_false (O (q masks j))
        cases hbit : x ⬝ᵥ q masks j <;> simp <;> nlinarith
      rw [← hm, h2]
      exact congrArg₂ (· * ·) (heval j₁) (heval j₂)
    simp_rw [hinner]
    have hst : selSubset k j₁ ≠ selSubset k j₂ := fun h => hne (selSubset_injective k h)
    have hm := PMF.sum_map_mul pMask (fun masks => (q masks j₁, q masks j₂))
      (fun rr : BitString n × BitString n =>
        ((O rr.1 (x ⬝ᵥ rr.1)).toReal - μ) * ((O rr.2 (x ⬝ᵥ rr.2)).toReal - μ))
    rw [randQuery_pair_uniform i (selSubset k j₁) (selSubset k j₂)
      (selSubset_nonempty k j₁) (selSubset_nonempty k j₂) hst] at hm
    rw [← hm, ← PMF.uniformOfFintype_prod, PMF.sum_bind_mul]
    simp_rw [PMF.sum_map_mul]
    have hzero :
        ∑ r : BitString n, (PMF.uniformOfFintype (BitString n) r).toReal *
          ((O r (x ⬝ᵥ r)).toReal - μ) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
      exact sub_self μ
    calc ∑ r₁ : BitString n, (PMF.uniformOfFintype (BitString n) r₁).toReal *
            ∑ r₂ : BitString n, (PMF.uniformOfFintype (BitString n) r₂).toReal *
              (((O r₁ (x ⬝ᵥ r₁)).toReal - μ) * ((O r₂ (x ⬝ᵥ r₂)).toReal - μ))
        = (∑ r₁ : BitString n, (PMF.uniformOfFintype (BitString n) r₁).toReal *
              ((O r₁ (x ⬝ᵥ r₁)).toReal - μ)) *
          (∑ r₂ : BitString n, (PMF.uniformOfFintype (BitString n) r₂).toReal *
              ((O r₂ (x ⬝ᵥ r₂)).toReal - μ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => by ring
      _ = 0 := by rw [hzero, zero_mul]
  have hvar_le :
      (∑ masks, (pMask masks).toReal *
        ∑ ansRow, (pRow masks ansRow).toReal * (Y masks ansRow - (M : ℝ) * μ) ^ 2) ≤
      (M : ℝ) / 4 := by
    rw [hvar_expand]
    calc ∑ j₁ : Fin M, ∑ j₂ : Fin M,
            ∑ masks, (pMask masks).toReal *
              ∑ ansRow, (pRow masks ansRow).toReal *
                ((X masks ansRow j₁ - μ) * (X masks ansRow j₂ - μ))
        = ∑ j₁ : Fin M,
            ∑ masks, (pMask masks).toReal *
              ∑ ansRow, (pRow masks ansRow).toReal *
                ((X masks ansRow j₁ - μ) * (X masks ansRow j₁ - μ)) := by
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_eq_single j₁]
          · intro j₂ _ hne; exact hoff j₁ j₂ hne.symm
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ ≤ ∑ _j₁ : Fin M, (1 / 4 : ℝ) := Finset.sum_le_sum fun j₁ _ => hdiag j₁
      _ = (M : ℝ) / 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one_div]
  rw [hprob_eq]
  have hdenom : (0 : ℝ) < ((M : ℝ) * ε) ^ 2 := sq_pos_of_pos (mul_pos hMR_pos hε)
  calc _ ≤ ((M : ℝ) / 4) / ((M : ℝ) * ε) ^ 2 :=
        (le_div_iff₀' hdenom).mpr (hmarkov.trans hvar_le)
    _ = 1 / (4 * ε ^ 2 * (M : ℝ)) := by field_simp

/-- Fresh-query Goldreich–Levin inversion succeeds with probability at least `1 / 2` whenever
`randAgreement O x ≥ 1 / 2 + ε` and `n ≤ 2 * ε ^ 2 * (2 ^ k - 1)`. -/
theorem randInvertFixed_success_ge_half {n k : ℕ} {Image : Type*} [BEq Image] [LawfulBEq Image]
    (f : BitString n → Image) (O : BitString n → PMF Bool) (x : BitString n) (ε : ℝ)
    (hε : 0 < ε) (hk : 0 < k) (hagree : 1 / 2 + ε ≤ randAgreement O x)
    (hsize : (n : ℝ) ≤ 2 * ε ^ 2 * (2 ^ k - 1 : ℕ)) :
    1 / 2 ≤ (((randInvertFixed f O k (f x)).map (fun z => f z == f x)) true).toReal := by
  classical
  let p := (randInvertFixed f O k (f x)).map (fun z => f z == f x)
  have hfalse_le : (p false).toReal ≤ 1 / 2 := by
    let pMask := PMF.uniformOfFintype (Fin k → BitString n)
    let pTable (masks : Fin k → BitString n) : PMF (Fin n → Fin (2 ^ k - 1) → Bool) :=
      finPi fun i : Fin n => finPi fun j : Fin (2 ^ k - 1) =>
        O (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l)
    have hp_false : (p false).toReal ≤
        ∑ i : Fin n,
          ((pMask.bind fun masks =>
            (finPi fun j : Fin (2 ^ k - 1) =>
              O (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l)).map fun ansRow =>
              decide (BitString.strictMajorityOn Finset.univ
                (randVote ansRow (fun l => x ⬝ᵥ masks l)) ≠ x i)) true).toReal := by
      have hlhs :
          (p false).toReal =
            ∑ masks, (pMask masks).toReal *
              ∑ ans, (pTable masks ans).toReal *
                if f (checkCandidates f (f x)
                  (randCandidateList ans)) == f x then (0 : ℝ) else 1 := by
        dsimp only [p, randInvertFixed]
        rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        refine Finset.sum_congr rfl fun masks _ => ?_
        rw [ENNReal.toReal_mul]; congr 1
        rw [PMF.map_comp, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        refine Finset.sum_congr rfl fun ans _ => ?_
        dsimp only [Function.comp_apply]
        by_cases h : (f (checkCandidates f (f x) (randCandidateList ans)) == f x) = true <;>
          simp [h, pTable]
      have hrhs (i : Fin n) :
          ((pMask.bind fun masks =>
            (finPi fun j : Fin (2 ^ k - 1) =>
              O (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l)).map fun ansRow =>
              decide (BitString.strictMajorityOn Finset.univ
                (randVote ansRow (fun l => x ⬝ᵥ masks l)) ≠ x i)) true).toReal =
          ∑ masks, (pMask masks).toReal *
            ∑ ans, (pTable masks ans).toReal *
              if randCandidate ans (fun l => x ⬝ᵥ masks l) i ≠ x i then (1 : ℝ) else 0 := by
        rw [PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        refine Finset.sum_congr rfl fun masks _ => ?_
        rw [ENNReal.toReal_mul]; congr 1
        have hpt (ans : Fin n → Fin (2 ^ k - 1) → Bool) :
            (if randCandidate ans (fun l => x ⬝ᵥ masks l) i ≠ x i then (1 : ℝ) else 0) =
            (if BitString.strictMajorityOn Finset.univ
              (randVote (ans i) (fun l => x ⬝ᵥ masks l)) ≠ x i then (1 : ℝ) else 0) := by
          by_cases hc : randCandidate ans (fun l => x ⬝ᵥ masks l) i ≠ x i
          · rw [ite_eq_left hc]
            have hc' : BitString.strictMajorityOn Finset.univ
                (randVote (ans i) (fun l => x ⬝ᵥ masks l)) ≠ x i := hc
            rw [ite_eq_left hc']
          · rw [ite_eq_right hc]
            have hc' : ¬ BitString.strictMajorityOn Finset.univ
                (randVote (ans i) (fun l => x ⬝ᵥ masks l)) ≠ x i := hc
            rw [ite_eq_right hc']
        simp_rw [hpt]
        have hm := PMF.sum_map_mul (pTable masks) (fun ans => ans i)
          (fun ansRow => if BitString.strictMajorityOn Finset.univ
            (randVote ansRow (fun l => x ⬝ᵥ masks l)) ≠ x i then (1 : ℝ) else 0)
        rw [finPi_map_eval] at hm
        rw [← hm, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        refine Finset.sum_congr rfl fun ansRow _ => ?_
        by_cases h : BitString.strictMajorityOn Finset.univ
            (randVote ansRow (fun l => x ⬝ᵥ masks l)) ≠ x i
        · rw [ite_eq_left (by simp [h]), ite_eq_left h, mul_one]
        · rw [ite_eq_right (by simp [h]), ite_eq_right h, ENNReal.toReal_zero, mul_zero]
      rw [hlhs]
      simp_rw [hrhs]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun masks _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ans _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hhit : (f (checkCandidates f (f x) (randCandidateList ans)) == f x) = true
      · rw [ite_eq_left hhit]
        exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
      · rw [ite_eq_right hhit]
        have hnot_mem : x ∉ randCandidateList ans := fun hmem => by
          have hc := checkCandidates_correct f x (randCandidateList ans) hmem
          simp [hc] at hhit
        have hne_cand : randCandidate ans (fun l => x ⬝ᵥ masks l) ≠ x := fun heq =>
          hnot_mem (List.mem_map.mpr ⟨fun l => x ⬝ᵥ masks l, BitString.mem_enum _ _, heq⟩)
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, randCandidate ans (fun l => x ⬝ᵥ masks l) i₀ ≠ x i₀ := by
          by_contra hall
          push Not at hall
          exact hne_cand (funext hall)
        have h1 : (1 : ℝ) ≤
            if randCandidate ans (fun l => x ⬝ᵥ masks l) i₀ ≠ x i₀ then 1 else 0 := by
          rw [ite_eq_left hi₀]
        exact h1.trans (Finset.single_le_sum
          (f := fun i =>
            if randCandidate ans (fun l => x ⬝ᵥ masks l) i ≠ x i then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀))
    have hM_pos : (0 : ℝ) < (2 ^ k - 1 : ℕ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.one_lt_pow hk.ne' (by decide)))
    calc (p false).toReal
        ≤ ∑ _i : Fin n, (1 / (4 * ε ^ 2 * (2 ^ k - 1 : ℕ))) :=
          hp_false.trans (Finset.sum_le_sum fun i _ =>
            randCoord_failure_le O x i ε hε hk hagree)
      _ = (n : ℝ) / (4 * ε ^ 2 * (2 ^ k - 1 : ℕ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  linarith [toReal_true_add_toReal_false p]

/-- Pointwise correlation bound for fresh-query randomized Goldreich–Levin inversion. -/
theorem randCorrelation_le_invertFixed {n : ℕ} {Image : Type*} [BEq Image] [LawfulBEq Image]
    (f : BitString n → Image) (O : BitString n → PMF Bool) (x : BitString n)
    (prec : ℕ) (hp : 0 < prec) :
    2 * randAgreement O x - 1 ≤ 1 / (prec : ℝ) +
      2 * (((randInvertFixed f O (maskCount n prec) (f x)).map (fun z => f z == f x)) true).toReal
    := by
  have hpR : (0 : ℝ) < prec := by exact_mod_cast hp
  by_cases h : 1 / 2 + (1 / (prec : ℝ)) / 2 ≤ randAgreement O x
  · linarith [randInvertFixed_success_ge_half f O x _ (by positivity)
      (maskCount_pos n prec) h (maskCount_sufficient n prec hp),
      (randAgreement_mem_Icc O x).2, one_div_pos.mpr hpR]
  · linarith [ENNReal.toReal_nonneg (a :=
      ((randInvertFixed f O (maskCount n prec) (f x)).map (fun z => f z == f x)) true)]

/-! ### Randomized Holenstein Matrix-Hash Reduction -/

/-- Randomized parity predictor taking `(image, i, rows, digest, query)` and returning a `PMF Bool`
on each fresh call. -/
abbrev RandMatrixPredictor (n count : ℕ) (Image : Type*) :=
  Image → (i : Fin count) → (Fin count → BitString n) → BitString (i.val + 1) →
    BitString n → PMF Bool

/-- Prediction game for a randomized matrix predictor. -/
@[expose] noncomputable def randMatrixPrediction {n count : ℕ} [NeZero count] {Image : Type*}
    (f : BitString n → Image) (O : RandMatrixPredictor n count Image) : PMF Bool :=
  (PMF.uniformOfFintype (BitString n)).bind fun x =>
    (PMF.uniformOfFintype (Fin count)).bind fun i =>
      (PMF.uniformOfFintype (Fin count → BitString n)).bind fun rows =>
        (PMF.uniformOfFintype (BitString n)).bind fun query =>
          (O (f x) i rows
            (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x) query).map
            fun b => decide (b = x ⬝ᵥ query)

/-- Distribution expansion of `randMatrixPrediction`. -/
theorem randMatrixPrediction_eq {n count : ℕ} [NeZero count] {Image : Type*}
    (f : BitString n → Image) (O : RandMatrixPredictor n count Image) :
    randMatrixPrediction f O =
      (PMF.uniformOfFintype (BitString n)).bind fun x =>
        (PMF.uniformOfFintype (Fin count)).bind fun i =>
          (PMF.uniformOfFintype (Fin count → BitString n)).bind fun rows =>
            (PMF.uniformOfFintype (BitString n)).bind fun query =>
              (O (f x) i rows
                (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x) query).map
                fun b => decide (b = x ⬝ᵥ query) := rfl

/-- Guess the digest uniformly and invoke fresh-query `randInvertFixed`. -/
@[expose] noncomputable def randGuessInverter {n : ℕ} {Image Seed Digest : Type*}
    [DecidableEq Image] [Fintype Digest] [Nonempty Digest]
    (f : BitString n → Image) (O : Seed → Digest → BitString n → PMF Bool)
    (seed : PMF Seed) (prec : ℕ) (image : Image) : PMF (BitString n) :=
  seed.bind fun s => (PMF.uniformOfFintype Digest).bind fun digest =>
    randInvertFixed f (O s digest) (maskCount n prec) image

/-- Distribution expansion of `randGuessInverter`. -/
theorem randGuessInverter_eq {n : ℕ} {Image Seed Digest : Type*}
    [DecidableEq Image] [Fintype Digest] [Nonempty Digest]
    (f : BitString n → Image) (O : Seed → Digest → BitString n → PMF Bool)
    (seed : PMF Seed) (prec : ℕ) (image : Image) :
    randGuessInverter f O seed prec image =
      seed.bind fun s => (PMF.uniformOfFintype Digest).bind fun digest =>
        randInvertFixed f (O s digest) (maskCount n prec) image := rfl

/-- Re-encoding the guessed digest by an equivalence preserves `randGuessInverter`. -/
private theorem randGuessInverter_equiv {n : ℕ} {Image Seed Digest Other : Type*}
    [DecidableEq Image] [Fintype Digest] [Nonempty Digest] [Fintype Other] [Nonempty Other]
    (f : BitString n → Image) (O : Seed → Digest → BitString n → PMF Bool)
    (seed : PMF Seed) (prec : ℕ) (image : Image) (e : Other ≃ Digest) :
    randGuessInverter f (fun s d => O s (e d)) seed prec image =
      randGuessInverter f O seed prec image := by
  unfold randGuessInverter
  congr 1 with s : 1
  rw [← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  rfl

/-- Fresh-query matrix inverter guessing length, matrix, and digest. -/
@[expose] noncomputable def randMatrixInverter {n count : ℕ} [NeZero count] {Image : Type*}
    [DecidableEq Image] (f : BitString n → Image) (O : RandMatrixPredictor n count Image)
    (prec : ℕ) (image : Image) : PMF (BitString n) :=
  (PMF.uniformOfFintype (Fin count)).bind fun i =>
    randGuessInverter f (O image i) (PMF.uniformOfFintype (Fin count → BitString n)) prec image

/-- Distribution expansion of `randMatrixInverter`. -/
theorem randMatrixInverter_eq {n count : ℕ} [NeZero count] {Image : Type*}
    [DecidableEq Image] (f : BitString n → Image) (O : RandMatrixPredictor n count Image)
    (prec : ℕ) (image : Image) :
    randMatrixInverter f O prec image =
      (PMF.uniformOfFintype (Fin count)).bind fun i =>
        randGuessInverter f (O image i) (PMF.uniformOfFintype (Fin count → BitString n))
          prec image := rfl

/-- Guessing leakage converts fresh-query parity correlation into inversion success. -/
private theorem randCorrelation_le_guessInverter {n : ℕ} {Image Seed Prefix Suffix : Type*}
    [DecidableEq Image] [Fintype Seed] [Fintype Prefix] [Fintype Suffix]
    [Nonempty Prefix] [Nonempty Suffix]
    (f : BitString n → Image) (image : Image) (source : PMF (BitString n))
    (hsource : ∀ x ∈ source.support, f x = image)
    (O : Seed → Prefix × Suffix → BitString n → PMF Bool)
    (seed : PMF Seed) (hash : Seed → BitString n → Prefix × Suffix)
    (prec : ℕ) (hp : 0 < prec) :
    (∑ s, (seed s).toReal * ∑ x, (source x).toReal *
      (2 * randAgreement (O s (hash s x)) x - 1)) ≤
      1 / (prec : ℝ) +
      4 * dist (seededHash seed source (fun s x => (hash s x).1))
        (seed.bind (fun s => (PMF.uniformOfFintype Prefix).map (s, ·))) +
      2 * Fintype.card Suffix *
        (((randGuessInverter f O seed prec image).map (fun x => f x == image)) true).toReal := by
  let success (s : Seed) (digest : Prefix × Suffix) : ℝ :=
    (((randInvertFixed f (O s digest) (maskCount n prec) image).map
      (fun x => f x == image)) true).toReal
  have hsuccess (s : Seed) (digest : Prefix × Suffix) :
      0 ≤ success s digest ∧ success s digest ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, toReal_apply_le_one _ _⟩
  have hpoint (s : Seed) (x : BitString n) :
      (source x).toReal * (2 * randAgreement (O s (hash s x)) x - 1) ≤
        (source x).toReal * (1 / (prec : ℝ) + 2 * success s (hash s x)) := by
    rcases eq_or_ne (source x) 0 with hx | hx
    · simp [hx]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      simpa only [hsource x ((PMF.mem_support_iff _ _).2 hx), success] using
        randCorrelation_le_invertFixed f (O s (hash s x)) x prec hp
  have hprediction :
      (∑ s, (seed s).toReal * ∑ x, (source x).toReal *
        (2 * randAgreement (O s (hash s x)) x - 1)) ≤
      1 / (prec : ℝ) + 2 *
        ∑ s, (seed s).toReal * ∑ x, (source x).toReal * success s (hash s x) :=
    sum_le_affine seed fun s =>
      (Finset.sum_le_sum fun x _ => hpoint s x).trans_eq (sum_affine source _ _ _)
  have hguess := score_le_uniform_guess (seededHash seed source hash) seed success hsuccess
  simp only [seededHash, PMF.map_bind, PMF.map_comp, Function.comp_def, sum_bind_mul,
    sum_map_mul] at hguess
  have hprob : (((randGuessInverter f O seed prec image).map
      (fun x => f x == image)) true).toReal =
      ∑ s, (seed s).toReal * ∑ digest,
        (PMF.uniformOfFintype (Prefix × Suffix) digest).toReal * success s digest := by
    simp only [randGuessInverter, PMF.map_bind, bind_apply_toReal, success]
  rw [hprob]
  dsimp only [seededHash]
  nlinarith

/-- Finite entropy-versus-prediction bound for fresh-query randomized matrix predictors. -/
theorem randMatrixPrediction_entropy_le {n count : ℕ} [NeZero count] {Image : Type*}
    [Finite Image] [DecidableEq Image] (f : BitString n → Image) (hcount : n + 6 ≤ count)
    (O : RandMatrixPredictor n count Image) (prec : ℕ) (hp : 8 * count ≤ prec) :
    2 * (randMatrixPrediction f O true).toReal - 1 +
        conditionalEntropy (HashPair.joint (count := count) f) ≤
      1 - 2 / (count : ℝ) + 128 * (dyadicSize (16 * count) : ℝ) ^ 2 *
        (inversionExperiment (PMF.uniformOfFintype _) f
          (randMatrixInverter f O prec) true).toReal := by
  classical
  have hfiber (image : Image) [Nonempty {x // f x = image}] :
      (∑ i : Fin count, (PMF.uniformOfFintype (Fin count) i).toReal *
        ∑ rows, (PMF.uniformOfFintype (Fin count → BitString n) rows).toReal *
          ∑ x : {x // f x = image}, (PMF.uniformOfFintype {x // f x = image} x).toReal *
            (2 * randAgreement (O image i rows
              (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x)) x - 1)) ≤
        1 - ((Nat.log 2 (Nat.card {x // f x = image}) : ℝ) + 6) / count +
          1 / (4 * (count : ℝ)) + 128 * (dyadicSize (16 * count) : ℝ) ^ 2 *
          (((randMatrixInverter f O prec image).map
            (fun x => f x == image)) true).toReal := by
    let cutoff := Nat.log 2 (Nat.card {x // f x = image}) + 6
    let success (i : Fin count) : ℝ :=
      (((randGuessInverter f (O image i) (PMF.uniformOfFintype (Fin count → BitString n))
        prec image).map (fun x => f x == image)) true).toReal
    have hcutoff : cutoff ≤ count := by
      have hcard : Nat.card {x // f x = image} ≤ 2 ^ n := by
        simpa [Nat.card_eq_fintype_card] using Fintype.card_subtype_le fun x => f x = image
      have hlog := (Nat.log_mono_right hcard).trans_eq (Nat.log_pow Nat.one_lt_two n)
      omega
    have hpoint (i : Fin count) :
        (∑ rows, (PMF.uniformOfFintype (Fin count → BitString n) rows).toReal *
          ∑ x : {x // f x = image}, (PMF.uniformOfFintype {x // f x = image} x).toReal *
            (2 * randAgreement (O image i rows
              (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x)) x - 1)) ≤
        (if cutoff ≤ i.val then 1 else 0) + 1 / (4 * (count : ℝ)) +
          128 * (dyadicSize (16 * count) : ℝ) ^ 2 * success i := by
      split_ifs with hlong
      · rw [add_assoc]
        refine le_add_of_le_of_nonneg (sum_mul_le _ _ _ fun rows => sum_mul_le _ _ _ fun x => ?_)
          (by dsimp only [success]; positivity)
        linarith [(randAgreement_mem_Icc (O image i rows
          (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x)) x).2]
      · simp only [zero_add]
        have hlen : i.val + 1 ≤ count := Nat.succ_le_of_lt i.isLt
        obtain ⟨initial, rest, hsplit, herror, hguess⟩ :=
          exists_short_hash_split (Nat.card {x // f x = image}) (i.val + 1) count
            Nat.card_pos (by omega) (by dsimp [cutoff] at hlong; omega)
        let seed := PMF.uniformOfFintype (Fin count → BitString n)
        let source := (PMF.uniformOfFintype {x // f x = image}).map Subtype.val
        let eSplit : BitString initial × BitString rest ≃ BitString (i.val + 1) :=
          (Fin.appendEquiv (α := Bool) initial rest).trans (Equiv.arrowCongr (finCongr hsplit.symm)
            (Equiv.refl Bool))
        let hash (rows : Fin count → BitString n) (x : BitString n) :
            BitString initial × BitString rest :=
          eSplit.symm (LinearHash.hash (rows ∘ Fin.castLE hlen) x)
        have hsource : ∀ x ∈ source.support, f x = image := fun _ hx => by
          obtain ⟨pre, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
          exact pre.property
        have h1 := randCorrelation_le_guessInverter f image source hsource
          (fun rows d => O image i rows (eSplit d)) seed hash prec (by omega)
        have hpref_eq (rows : Fin count → BitString n) (x : BitString n) :
            (hash rows x).1 =
              LinearHash.hash (rows ∘ Fin.castLE (by omega : initial ≤ count)) x := by
          funext l
          dsimp only [hash, eSplit, LinearHash.hash]
          simp [Fin.appendEquiv]
          rfl
        have hprefix : 4 * dist (seededHash seed source (fun rows x => (hash rows x).1))
            (seed.bind (fun rows => (PMF.uniformOfFintype (BitString initial)).map (rows, ·))) ≤
            if initial = 0 then 0 else
              2 * Real.sqrt ((2 : ℝ) ^ initial / Nat.card {x // f x = image}) := by
          split_ifs with hzero
          · subst initial
            rw [seededHash_eq_uniform_of_subsingleton, dist_self, mul_zero]
          · have hhash_fn : (fun rows x => (hash rows x).1) =
                (fun rows x => LinearHash.hash (rows ∘ Fin.castLE (by omega : initial ≤
                  count)) x) :=
              funext fun rows => funext fun x => hpref_eq rows x
            rw [hhash_fn]
            have h2u : IsTwoUniversal seed
                (fun rows x => LinearHash.hash (rows ∘ Fin.castLE (by omega : initial ≤
                  count)) x) :=
              LinearHash.isTwoUniversal_prefix (by omega : initial ≤ count)
            have hdist := h2u.leftover_hash source
            simp only [source, collisionProbability_map_of_injective _ _ Subtype.val_injective,
              collisionProbability_uniform, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_inv] at hdist
            rw [Nat.card_eq_fintype_card]
            dsimp only [source]
            linarith only [hdist]
        simp only [source, sum_map_mul, hash, Equiv.apply_symm_apply,
          randGuessInverter_equiv f (O image i) seed prec image eSplit, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ'] at h1
        have haccuracy := one_div_le_one_div_of_le (b := (prec : ℝ))
          (by exact_mod_cast Nat.mul_pos (by decide) (by omega : 0 < count) : (0 : ℝ) < 8 * count)
          (by exact_mod_cast hp)
        have hweighted := mul_le_mul_of_nonneg_right hguess
          (ENNReal.toReal_nonneg (a :=
            ((randGuessInverter f (O image i) seed prec image).map (fun x => f x == image)) true))
        have hcancel : 1 / (8 * (count : ℝ)) + 1 / (8 * count) = 1 / (4 * count) := by ring
        dsimp only [seed, success] at h1 hprefix hweighted ⊢
        linarith only [h1, hprefix, herror, haccuracy, hweighted, hcancel]
    calc _ ≤ ∑ i : Fin count, (PMF.uniformOfFintype (Fin count) i).toReal *
            ((if cutoff ≤ i.val then 1 else 0) + 1 / (4 * (count : ℝ)) +
              128 * (dyadicSize (16 * count) : ℝ) ^ 2 * success i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) ENNReal.toReal_nonneg
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
            mul_left_comm _ (128 * (dyadicSize (16 * count) : ℝ) ^ 2), ← Finset.mul_sum,
            sum_uniformFin_mul_ite_le count cutoff hcutoff, cutoff, Nat.cast_add, Nat.cast_ofNat,
            randMatrixInverter, PMF.map_bind, bind_apply_toReal, success]
  let source := PMF.uniformOfFintype (BitString n)
  let joint := source.map (fun x => (f x, x))
  let correlation (image : Image) (x : BitString n) : ℝ :=
    ∑ i : Fin count, (PMF.uniformOfFintype (Fin count) i).toReal *
      ∑ rows, (PMF.uniformOfFintype (Fin count → BitString n) rows).toReal *
        (2 * randAgreement (O image i rows
          (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x)) x - 1)
  let success (image : Image) : ℝ :=
    (((randMatrixInverter f O prec image).map (fun x => f x == image)) true).toReal
  have hpoint (x : BitString n) :
      (∑ y, (conditionalSnd joint (f x) y).toReal * correlation (f x) y) ≤
        1 - (Real.logb 2 (Nat.card {y // f y = f x}) + 4) / count +
          128 * (dyadicSize (16 * count) : ℝ) ^ 2 * success (f x) := by
    let : Nonempty {y // f y = f x} := ⟨⟨x, rfl⟩⟩
    have h := hfiber (f x)
    have hgroup : (∑ y, (conditionalSnd joint (f x) y).toReal * correlation (f x) y) =
        ∑ i : Fin count, (PMF.uniformOfFintype (Fin count) i).toReal *
          ∑ rows, (PMF.uniformOfFintype (Fin count → BitString n) rows).toReal *
            ∑ y : {y // f y = f x},
              (PMF.uniformOfFintype {y // f y = f x} y).toReal *
                (2 * randAgreement (O (f x) i rows
                  (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) y)) y - 1) := by
      dsimp only [joint, source]
      rw [conditionalSnd_uniform_map, sum_map_mul]
      simp only [correlation, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rows _ => Finset.sum_congr rfl fun y _ =>
        (mul_left_comm _ _ _).trans (congrArg (_ * ·)
          ((mul_left_comm _ _ _).trans (congrArg (_ * ·) (congrArg (· * _)
            (congrArg (fun inst => (@PMF.uniformOfFintype {y // f y = f x} inst _ y).toReal)
              (Subsingleton.elim _ _))))))
    have hlog : Real.logb 2 (Nat.card {y // f y = f x}) <
        (Nat.log 2 (Nat.card {y // f y = f x}) : ℝ) + 1 := by
      simpa only [← Nat.cast_ofNat (R := ℝ) (n := 2), Real.natFloor_logb_natCast] using
        Nat.lt_floor_add_one (Real.logb 2 (Nat.card {y // f y = f x}))
    have hmargin : (Real.logb 2 (Nat.card {y // f y = f x}) + 4) / (count : ℝ) ≤
        ((Nat.log 2 (Nat.card {y // f y = f x}) : ℝ) + 6) / count - 1 / (4 * count) := by
      calc _ ≤ ((Nat.log 2 (Nat.card {y // f y = f x}) : ℝ) + 23 / 4) / count :=
            div_le_div_of_nonneg_right (by linarith only [hlog]) (Nat.cast_nonneg count)
        _ = _ := by ring
    rw [hgroup]
    dsimp only [success]
    linarith only [h, hmargin]
  have havg := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hpoint x) (ENNReal.toReal_nonneg (a := source x))
  rw [sum_conditionalSnd_map] at havg
  have hprediction : (∑ x, (source x).toReal * correlation (f x) x) =
      2 * (randMatrixPrediction f O true).toReal - 1 := by
    have ha (v : ℝ) : 2 * v - 1 = -1 + 2 * v := by ring
    simp only [correlation, ha, sum_affine, randAgreement_eq_prob, randMatrixPrediction,
      bind_apply_toReal, source]
  have hcorr :
      2 * (randMatrixPrediction f O true).toReal - 1 ≤
        1 - ((∑ x, (PMF.uniformOfFintype (BitString n) x).toReal *
          Real.logb 2 (Nat.card {y // f y = f x})) + 4) / count +
        128 * (dyadicSize (16 * count) : ℝ) ^ 2 *
          (inversionExperiment (PMF.uniformOfFintype _) f
            (randMatrixInverter f O prec) true).toReal := by
    refine (hprediction ▸ havg).trans_eq ?_
    simp only [mul_add, mul_sub, mul_one, ← mul_div_assoc, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, sum_toReal, one_mul,
      mul_left_comm _ (128 * (dyadicSize (16 * count) : ℝ) ^ 2), ← Finset.mul_sum,
      inversionExperiment_eq_bind_map, bind_apply_toReal, success, source]
  have hentropy := HashPair.conditionalEntropy_joint_le (count := count) f
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ← div_eq_inv_mul, ← Finset.sum_div] at hcorr
  have hcancel :
      1 - ((∑ x, Real.logb 2 (Nat.card {y // f y = f x})) / (2 : ℝ) ^ n + 4) / (count : ℝ) +
      ((∑ x, Real.logb 2 (Nat.card {y // f y = f x})) / (2 : ℝ) ^ n + 2) / (count : ℝ) =
      1 - 2 / (count : ℝ) := by ring
  linarith only [hcorr, hentropy, hcancel]


end Papers.arxiv_2506_19542
