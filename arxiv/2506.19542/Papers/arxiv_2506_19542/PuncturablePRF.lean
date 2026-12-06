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

public import Papers.arxiv_2506_19542.PostQuantumHILL
public import CslibFrontier.Crypto.Computational.GGM.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.UniformNat

/-!
# Post-Quantum Puncturable PRFs from GGM Trees

This module constructs a single-point puncturable pseudorandom function from any length-doubling
`QuantumPRG (fun n => 2 * n + 1)` using the Goldreich–Goldwasser–Micali binary tree evaluator
`Cslib.Crypto.GGM.eval`, providing the punctured-key correctness, polynomial-time certificates,
and selective post-quantum pseudorandomness needed for the Sahai–Waters PKE construction
(`lem:PKE` and `cor:QCCCPKE` of `arXiv:2506.19542`).

## Main definitions

* `Papers.arxiv_2506_19542.ggmPuncKey`: sibling-path punctured key along a target point `x*`.
* `Papers.arxiv_2506_19542.firstDiffIdx`: first index where two bit strings differ.
* `Papers.arxiv_2506_19542.ggmPuncEval`: evaluation from a punctured key on any `x ≠ x*`.

## Main results

* `Papers.arxiv_2506_19542.ggmPuncEval_eq_eval`: exact punctured evaluation correctness for all
  `x ≠ x*` of equal length.
* `Papers.arxiv_2506_19542.computableInPolyTime_ggmPuncKey`,
  `Papers.arxiv_2506_19542.computableInPolyTime_ggmPuncEval`: deterministic polynomial-time
  certificates for key puncturing and punctured evaluation.
* `Papers.arxiv_2506_19542.QuantumPRG.ggmPunc_indistinguishable`: for any polytime input length
  `L(λ)`, `(x*, ggmPuncKey G k x*, GGM.eval G k x*)` is post-quantum computationally
  indistinguishable from `(x*, pk_unif, y_unif)`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Cslib.Crypto ProbComp
open BitString Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-! ### Punctured GGM Key and Evaluator -/

/-- Auxiliary fold computing `(GGM.eval G k xStar, siblingPath)` along `xStar`. -/
def ggmPuncKeyAux (G : List Bool → List Bool) (k xStar : List Bool) :
    List Bool × List (List Bool) :=
  xStar.foldl (fun st b => (GGM.child G st.1 b, st.2 ++ [GGM.child G st.1 (!b)])) (k, [])

/-- Single-point punctured GGM key storing the `xStar.length` sibling nodes along the path `xStar`.
-/
def ggmPuncKey (G : List Bool → List Bool) (k xStar : List Bool) : List (List Bool) :=
  (ggmPuncKeyAux G k xStar).2

private theorem ggmPuncKeyAux_foldl_shift (G : List Bool → List Bool)
    (cur : List Bool) (acc : List (List Bool)) (xs : List Bool) :
    xs.foldl (fun st b => (GGM.child G st.1 b, st.2 ++ [GGM.child G st.1 (!b)])) (cur, acc) =
      ((ggmPuncKeyAux G cur xs).1, acc ++ (ggmPuncKeyAux G cur xs).2) := by
  induction xs generalizing cur acc with
  | nil => simp [ggmPuncKeyAux]
  | cons b xs ih =>
    simp only [ggmPuncKeyAux, List.foldl_cons, List.nil_append]
    rw [ih (GGM.child G cur b) (acc ++ [GGM.child G cur (!b)]),
      ih (GGM.child G cur b) [GGM.child G cur (!b)]]
    simp [List.append_assoc]

/-- `ggmPuncKeyAux` computes `GGM.eval G k xStar` in its first component. -/
theorem ggmPuncKeyAux_fst (G : List Bool → List Bool) (k xStar : List Bool) :
    (ggmPuncKeyAux G k xStar).1 = GGM.eval G k xStar := by
  induction xStar generalizing k with
  | nil => rfl
  | cons b xs ih =>
    simp only [ggmPuncKeyAux, List.foldl_cons, GGM.eval_cons]
    rw [ggmPuncKeyAux_foldl_shift]
    exact ih (GGM.child G k b)

/-- `ggmPuncKey` on the empty path is empty. -/
@[simp] theorem ggmPuncKey_nil (G : List Bool → List Bool) (k : List Bool) :
    ggmPuncKey G k [] = [] := by
  unfold ggmPuncKey ggmPuncKeyAux; rfl

/-- Recursive unfolding of `ggmPuncKey` on a non-empty path. -/
@[simp] theorem ggmPuncKey_cons (G : List Bool → List Bool) (k : List Bool) (b : Bool)
    (xs : List Bool) :
    ggmPuncKey G k (b :: xs) = GGM.child G k (!b) :: ggmPuncKey G (GGM.child G k b) xs := by
  unfold ggmPuncKey ggmPuncKeyAux
  simp only [List.foldl_cons, List.nil_append]
  rw [ggmPuncKeyAux_foldl_shift]
  rfl

/-- `ggmPuncKey G k xStar` has length `xStar.length`. -/
@[simp] theorem length_ggmPuncKey (G : List Bool → List Bool) (k xStar : List Bool) :
    (ggmPuncKey G k xStar).length = xStar.length := by
  induction xStar generalizing k with
  | nil => rfl
  | cons b xs ih => simp [ih]

/-- Every sibling node in `ggmPuncKey G k xStar` has length at most `k.length`. -/
theorem length_le_of_mem_ggmPuncKey (G : List Bool → List Bool) (k xStar : List Bool) :
    ∀ w ∈ ggmPuncKey G k xStar, w.length ≤ k.length := by
  induction xStar generalizing k with
  | nil => intro w hw; simp at hw
  | cons b xs ih =>
    intro w hw
    simp only [ggmPuncKey_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact GGM.length_child_le G k (!b)
    · exact (ih (GGM.child G k b) w hw).trans (GGM.length_child_le G k b)

/-- Every sibling node in `ggmPuncKey G k xStar` has exact length `k.length` when `G` doubles. -/
theorem length_of_mem_ggmPuncKey {G : List Bool → List Bool}
    (hG : ∀ s, 2 * s.length ≤ (G s).length) (k xStar : List Bool) :
    ∀ w ∈ ggmPuncKey G k xStar, w.length = k.length := by
  induction xStar generalizing k with
  | nil => intro w hw; simp at hw
  | cons b xs ih =>
    intro w hw
    simp only [ggmPuncKey_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact GGM.length_child hG k (!b)
    · exact (ih (GGM.child G k b) w hw).trans (GGM.length_child hG k b)

/-- The `j`-th entry of `ggmPuncKey G k xStar` is the sibling at depth `j`. -/
theorem getD_ggmPuncKey (G : List Bool → List Bool) (k xStar : List Bool) {j : ℕ}
    (hj : j < xStar.length) :
    (ggmPuncKey G k xStar).getD j [] =
      GGM.child G (GGM.eval G k (xStar.take j)) (!(xStar.getD j false)) := by
  induction xStar generalizing k j with
  | nil => simp at hj
  | cons b xs ih =>
    cases j with
    | zero =>
      simp [ggmPuncKey_cons, GGM.eval_nil]
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      simp only [ggmPuncKey_cons, List.getD_cons_succ, List.take_succ_cons, GGM.eval_cons]
      exact ih (GGM.child G k b) hj

/-- First index `j < xStar.length` at which `xStar` and `x` differ, or `xStar.length` if none. -/
def firstDiffIdx (xStar x : List Bool) : ℕ :=
  ((List.range xStar.length).find? fun j => xStar.getD j false != x.getD j false).getD xStar.length

/-- When `x.length = xStar.length` and `x ≠ xStar`, `firstDiffIdx xStar x` gives the exact first
index where they disagree. -/
theorem firstDiffIdx_spec {xStar x : List Bool} (hlen : x.length = xStar.length) (hne : x ≠ xStar) :
    firstDiffIdx xStar x < xStar.length ∧
      (∀ i < firstDiffIdx xStar x, xStar.getD i false = x.getD i false) ∧
      xStar.getD (firstDiffIdx xStar x) false ≠ x.getD (firstDiffIdx xStar x) false := by
  unfold firstDiffIdx
  cases hfind : (List.range xStar.length).find? fun j => xStar.getD j false != x.getD j false with
  | none =>
    exfalso; apply hne
    have hall := List.find?_eq_none.mp hfind
    refine List.ext_getElem hlen fun i hi1 hi2 => ?_
    have h0 := hall i (List.mem_range.mpr hi2)
    simp only [bne_iff_ne, ne_eq, not_not] at h0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.getD_some] at h0
    exact h0.symm
  | some j =>
    rw [Option.getD_some]
    obtain ⟨hj_neq, k, hk_lt, hk_val, hprev⟩ := List.find?_eq_some_iff_getElem.mp hfind
    simp only [List.length_range, List.getElem_range] at hk_lt hk_val
    subst hk_val
    refine ⟨hk_lt, fun i hi => ?_, fun heq => ?_⟩
    · have h0 := hprev i hi
      simp only [List.getElem_range, Bool.not_eq_true', bne_eq_false_iff_eq] at h0
      exact h0
    · rw [heq] at hj_neq
      simp at hj_neq

/-- Evaluate the GGM PRF at `x` using a punctured key `pk` punctured at `xStar`. -/
def ggmPuncEval (G : List Bool → List Bool) (pk : List (List Bool)) (xStar x : List Bool) :
    List Bool :=
  let j := firstDiffIdx xStar x
  GGM.eval G (pk.getD j []) (x.drop (j + 1))

/-- Exact punctured evaluation correctness: for every `x ≠ xStar` of the same length,
`ggmPuncEval G (ggmPuncKey G k xStar) xStar x = GGM.eval G k x`. -/
theorem ggmPuncEval_eq_eval (G : List Bool → List Bool) (k xStar x : List Bool)
    (hlen : x.length = xStar.length) (hne : x ≠ xStar) :
    ggmPuncEval G (ggmPuncKey G k xStar) xStar x = GGM.eval G k x := by
  obtain ⟨hj_lt, hprev, hdiff⟩ := firstDiffIdx_spec hlen hne
  set j := firstDiffIdx xStar x
  have htake : x.take j = xStar.take j := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    have hi_j : i < j := by simp only [List.length_take, lt_min_iff] at hi1; exact hi1.1
    have h0 := hprev i hi_j
    have hi_x : i < x.length := by omega
    have hi_xs : i < xStar.length := by omega
    simp only [List.getElem_take]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_x,
      List.getElem?_eq_getElem hi_xs, Option.getD_some] at h0
    exact h0.symm
  have hbit : x.getD j false = !(xStar.getD j false) := by
    cases hx : x.getD j false <;> cases hxs : xStar.getD j false
    · rw [hx, hxs] at hdiff; exact absurd rfl hdiff
    · rfl
    · rfl
    · rw [hx, hxs] at hdiff; exact absurd rfl hdiff
  calc ggmPuncEval G (ggmPuncKey G k xStar) xStar x
      = GGM.eval G ((ggmPuncKey G k xStar).getD j []) (x.drop (j + 1)) := rfl
    _ = GGM.eval G (GGM.child G (GGM.eval G k (xStar.take j)) (!(xStar.getD j false)))
          (x.drop (j + 1)) := by rw [getD_ggmPuncKey G k xStar hj_lt]
    _ = GGM.eval G (GGM.child G (GGM.eval G k (x.take j)) (x.getD j false)) (x.drop (j + 1)) := by
          rw [htake, hbit]
    _ = GGM.eval G (GGM.eval G k (x.take j)) (x.drop j) := by
          simpa only [List.getD_eq_getElem?_getD] using
            (GGM.eval_drop_succ G (GGM.eval G k (x.take j)) x j (by omega)).symm
    _ = GGM.eval G k (x.take j ++ x.drop j) := (GGM.eval_append G k (x.take j) (x.drop j)).symm
    _ = GGM.eval G k x := by rw [List.take_append_drop]

/-! ### Polynomial-Time Certificates -/

private theorem length_encList_bits_le (L : List (List Bool)) (K : ℕ)
    (hK : ∀ w ∈ L, w.length ≤ K) :
    (encList encBits L).length ≤ L.length * (2 * K + 1) := by
  induction L with
  | nil => simp [encList_nil]
  | cons w ws ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons, encBits_apply]
    have hw : w.length ≤ K := hK w (by simp)
    have hws : (encList encBits ws).length ≤ ws.length * (2 * K + 1) :=
      ih fun u hu => hK u (by simp [hu])
    nlinarith

/-- Computing `ggmPuncKey G k xStar` is polynomial time whenever `G` is polynomial time. -/
theorem computableInPolyTime_ggmPuncKey {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) :
    ComputableInPolyTime (fun p : List Bool × List Bool => ggmPuncKey G p.1 p.2)
      (encPair encBits encBits) (encList encBits) := by
  let stEnc := encPair encBits (encList encBits)
  have hstep : ComputableInPolyTime
      (fun p : (List Bool × List (List Bool)) × Bool =>
        (GGM.child G p.1.1 p.2, p.1.2 ++ [GGM.child G p.1.1 (!p.2)]))
      (encPair stEnc encBool) stEnc := by
    have hst := ComputableInPolyTime.fst stEnc encBool
    have hb := ComputableInPolyTime.snd stEnc encBool
    have hcur := (ComputableInPolyTime.fst encBits (encList encBits)).comp hst
    have hacc := (ComputableInPolyTime.snd encBits (encList encBits)).comp hst
    have hchild := GGM.computableInPolyTime_child hG
    have hc1 := hchild.comp (hcur.prod hb)
    have hc2 := hchild.comp (hcur.prod (ComputableInPolyTime.bool_not.comp hb))
    have hsing : ComputableInPolyTime (fun w : List Bool => [w]) encBits (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
    have hacc' := (ComputableInPolyTime.listAppend encBits).comp (hacc.prod (hsing.comp hc2))
    exact hc1.prod hacc'
  have haux : ComputableInPolyTime
      (fun p : List Bool × List Bool => ggmPuncKeyAux G p.1 p.2)
      (encPair encBits encBits) stEnc := by
    unfold ggmPuncKeyAux
    refine ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits) (encB := stEnc)
      (ComputableInPolyTime.snd encBits encBits)
      ((ComputableInPolyTime.fst encBits encBits).prod (.const []))
      hstep
      (B := fun p : List Bool × List Bool =>
        2 * (encPair encBits encBits p).length + 1 +
          (encPair encBits encBits p).length * (2 * (encPair encBits encBits p).length + 1))
      (PolyBounded.of_forall_le 4 2 fun p => by nlinarith)
      fun p i _ => by
        change (encPair encBits (encList encBits) (ggmPuncKeyAux G p.1 (p.2.take i))).length ≤ _
        rw [length_encPair, ggmPuncKeyAux_fst, encBits_apply]
        have h1 : (GGM.eval G p.1 (p.2.take i)).length ≤ p.1.length :=
          GGM.length_eval_le G p.1 (p.2.take i)
        have h2 : (encList encBits (ggmPuncKeyAux G p.1 (p.2.take i)).2).length ≤
            (p.2.take i).length * (2 * p.1.length + 1) := by
          have := length_encList_bits_le (ggmPuncKey G p.1 (p.2.take i)) p.1.length
            (length_le_of_mem_ggmPuncKey G p.1 (p.2.take i))
          rw [length_ggmPuncKey] at this
          exact this
        have hL1 : p.1.length ≤ (encPair encBits encBits p).length := by
          rw [length_encPair]; simp [encBits_apply]; omega
        have hL2 : (p.2.take i).length ≤ (encPair encBits encBits p).length := by
          rw [length_encPair]; simp only [List.length_take, encBits_apply]; omega
        nlinarith
  exact (ComputableInPolyTime.snd encBits (encList encBits)).comp haux

/-- Computing `firstDiffIdx xStar x` is polynomial time. -/
theorem computableInPolyTime_firstDiffIdx :
    ComputableInPolyTime (fun p : List Bool × List Bool => firstDiffIdx p.1 p.2)
      (encPair encBits encBits) encUnary := by
  let eIn := encPair encBits encBits
  have hxs := ComputableInPolyTime.fst encBits encBits
  have hx := ComputableInPolyTime.snd encBits encBits
  have hlen := ComputableInPolyTime.length_bits.comp hxs
  have hrange := ComputableInPolyTime.range.comp hlen
  have htest : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => q.1.1.getD q.2 false != q.1.2.getD q.2 false)
      (encPair eIn encUnary) encBool := by
    have hp := ComputableInPolyTime.fst eIn encUnary
    have hj := ComputableInPolyTime.snd eIn encUnary
    have hb1 := ComputableInPolyTime.bitsGetDWithInput (hxs.comp hp) hj false
    have hb2 := ComputableInPolyTime.bitsGetDWithInput (hx.comp hp) hj false
    exact ComputableInPolyTime.of_enc_eq
      (hb1.ite (ComputableInPolyTime.bool_not.comp hb2) hb2)
      fun q => by simp only [Function.comp_apply]; cases q.1.1.getD q.2 false <;> simp
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun p j => p.1.getD j false != p.2.getD j false) hrange htest
  exact (ComputableInPolyTime.optionGetD encUnary).comp (hfind.prod hlen)

/-- Computing `ggmPuncEval G pk xStar x` is polynomial time whenever `G` is polynomial time. -/
theorem computableInPolyTime_ggmPuncEval {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) :
    ComputableInPolyTime
      (fun p : List (List Bool) × (List Bool × List Bool) => ggmPuncEval G p.1 p.2.1 p.2.2)
      (encPair (encList encBits) (encPair encBits encBits)) encBits := by
  let eIn := encPair (encList encBits) (encPair encBits encBits)
  have hpk := ComputableInPolyTime.fst (encList encBits) (encPair encBits encBits)
  have hpair := ComputableInPolyTime.snd (encList encBits) (encPair encBits encBits)
  have hx := (ComputableInPolyTime.snd encBits encBits).comp hpair
  have hj := computableInPolyTime_firstDiffIdx.comp hpair
  have hseed := ComputableInPolyTime.listGetDWithInput hpk hj []
  have hdrop := ComputableInPolyTime.bitsDropWithInput hx (hj.unary_add' (.const 1))
  exact (GGM.computableInPolyTime_eval hG).comp (hseed.prod hdrop)

/-! ### Selective Post-Quantum Pseudorandomness of Punctured GGM Keys -/

private theorem uniformList_selectChild_pair (lam : ℕ) (b : Bool) :
    (BitString.uniformList (2 * lam + 1)).map
      (fun z => (GGM.selectChild lam z (!b), GGM.selectChild lam z b)) =
    (BitString.uniformList lam).bind fun u =>
      (BitString.uniformList lam).map fun v => (u, v) := by
  have hsplit : 2 * lam + 1 = lam + (lam + 1) := by omega
  rw [hsplit, PMF.map]
  have hfn :
      (BitString.uniformList (lam + (lam + 1))).bind
        (PMF.pure ∘ fun z => (GGM.selectChild lam z (!b), GGM.selectChild lam z b)) =
      (BitString.uniformList (lam + (lam + 1))).bind fun z =>
        PMF.pure (if !b then (z.drop lam).take lam else z.take lam,
          if b then (z.drop lam).take lam else z.take lam) := rfl
  rw [hfn, uniformList_bind_split lam (lam + 1)
    (fun left rest => PMF.pure (if !b then rest.take lam else left,
      if b then rest.take lam else left))]
  have hinner (left : List Bool) :
      (BitString.uniformList (lam + 1)).bind
        (fun rest => PMF.pure (if !b then rest.take lam else left,
          if b then rest.take lam else left)) =
      (BitString.uniformList lam).map
        (fun right => (if !b then right else left, if b then right else left)) := by
    rw [← uniformList_take (Nat.le_succ lam), PMF.map_comp]
    rfl
  simp_rw [hinner]
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, PMF.map]
    rw [PMF.bind_comm]
    rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- **Post-Quantum Selective Punctured GGM Security**: for any `QuantumPRG (fun n => 2 * n + 1)`
and polynomial-time input length `L(λ)`, `(x*, ggmPuncKey G k x*, GGM.eval G k x*)` is
computationally indistinguishable against all uniform `ClassicalQPT` distinguishers from
`(x*, pk_unif, y_unif)` where `pk_unif` consists of `L(λ)` independent uniform `λ`-bit strings and
`y_unif ← {0, 1}^λ`. -/
theorem QuantumPRG.ggmPunc_indistinguishable (G : QuantumPRG (fun n => 2 * n + 1))
    (L : ℕ → ℕ) (hL : ComputableInPolyTime L encUnary encUnary) (A : ClassicalQPT) :
    Negligible fun lam =>
      Game.advantage
        ((BitString.uniformList (L lam)).bind fun xStar =>
          (BitString.uniformList lam).bind fun k =>
            A.evalBit (encPair encUnary (encPair encBits (encPair (encList encBits) encBits))
              (lam, (xStar, (ggmPuncKey G.G k xStar, GGM.eval G.G k xStar)))))
        ((BitString.uniformList (L lam)).bind fun xStar =>
          (BitString.uniformList (L lam * lam)).bind fun pkBits =>
            (BitString.uniformList lam).bind fun y =>
              A.evalBit (encPair encUnary (encPair encBits (encPair (encList encBits) encBits))
                (lam, (xStar, (BitString.listRows (L lam) lam pkBits, y))))) := by
  let eOut := encPair encUnary (encPair encBits (encPair (encList encBits) encBits))
  let eIn := encPair encUnary encBits
  let decIn : Decoder eIn := Decoder.pair Decoder.unary Decoder.bits
  let eHop := encPair encBool eOut
  let decHop : Decoder eHop := Decoder.pair Decoder.bool
    (Decoder.pair Decoder.unary (Decoder.pair Decoder.bits
      (Decoder.pair (Decoder.list Decoder.bits) Decoder.bits)))
  let prepHop (raw : List Bool) : ProbComp (List Bool) := do
    let lam := (decIn.decode raw).1
    let z := (decIn.decode raw).2
    let j ← sampleBoundedIndex (L lam)
    if j < L lam then
      let xStar ← BitString.sampleList (L lam)
      let prefBits ← BitString.sampleList (j * lam)
      let pref := BitString.listRows j lam prefBits
      let b := xStar.getD j false
      let sib := GGM.selectChild lam z (!b)
      let nextCur := GGM.selectChild lam z b
      let suf := xStar.drop (j + 1)
      let pk := pref ++ sib :: ggmPuncKey G.G nextCur suf
      let y := GGM.eval G.G nextCur suf
      return eHop (true, (lam, (xStar, (pk, y))))
    else
      return eHop (false, (lam, ([], ([], []))))
  have hprepHop : IsPPTOn encBits encBits prepHop := by
    have hd := decIn.computableInPolyTime
    have hlam0 := (ComputableInPolyTime.fst encUnary encBits).comp hd
    have hz0 := (ComputableInPolyTime.snd encUnary encBits).comp hd
    have hj := isPPTOn_sampleBoundedIndex (hL.comp hlam0)
    let e1 := encPair encBits encUnary
    have hcond : ComputableInPolyTime
        (fun p : List Bool × ℕ => decide (p.2 < L (decIn.decode p.1).1)) e1 encBool :=
      ComputableInPolyTime.unary_lt' (.snd _ _) (hL.comp (hlam0.comp (.fst _ _)))
    have hyes : IsPPTOn e1 encBits (fun p : List Bool × ℕ => do
        let lam := (decIn.decode p.1).1
        let z := (decIn.decode p.1).2
        let xStar ← BitString.sampleList (L lam)
        let prefBits ← BitString.sampleList (p.2 * lam)
        let pref := BitString.listRows p.2 lam prefBits
        let b := xStar.getD p.2 false
        let sib := GGM.selectChild lam z (!b)
        let nextCur := GGM.selectChild lam z b
        let suf := xStar.drop (p.2 + 1)
        return eHop (true, (lam, (xStar, (pref ++ sib :: ggmPuncKey G.G nextCur suf,
          GGM.eval G.G nextCur suf))))) := by
      have hxStar : IsPPTOn e1 encBits (fun p : List Bool × ℕ =>
          BitString.sampleList (L (decIn.decode p.1).1)) :=
        (hL.comp (hlam0.comp (.fst _ _))).sampleList
      let e2 := encPair e1 encBits
      have hp12 := ComputableInPolyTime.fst e1 encBits
      have hlam2 := hlam0.comp ((ComputableInPolyTime.fst encBits encUnary).comp hp12)
      have hj2 := (ComputableInPolyTime.snd encBits encUnary).comp hp12
      have hprefS : IsPPTOn e2 encBits (fun q : (List Bool × ℕ) × List Bool =>
          BitString.sampleList (q.1.2 * (decIn.decode q.1.1).1)) :=
        (hj2.unary_mul' hlam2).sampleList
      let e3 := encPair e2 encBits
      have hret : ComputableInPolyTime
          (fun r : ((List Bool × ℕ) × List Bool) × List Bool =>
            let lam := (decIn.decode r.1.1.1).1
            let z := (decIn.decode r.1.1.1).2
            let j := r.1.1.2
            let xStar := r.1.2
            let prefBits := r.2
            let pref := BitString.listRows j lam prefBits
            let b := xStar.getD j false
            let sib := GGM.selectChild lam z (!b)
            let nextCur := GGM.selectChild lam z b
            let suf := xStar.drop (j + 1)
            eHop (true, (lam, (xStar, (pref ++ sib :: ggmPuncKey G.G nextCur suf,
              GGM.eval G.G nextCur suf))))) e3 encBits := by
        have hr2 := ComputableInPolyTime.fst e2 encBits
        have hraw3 := (ComputableInPolyTime.fst encBits encUnary).comp (hp12.comp hr2)
        have hlam3 := hlam0.comp hraw3
        have hz3 := hz0.comp hraw3
        have hj3 := (ComputableInPolyTime.snd encBits encUnary).comp (hp12.comp hr2)
        have hxs3 := (ComputableInPolyTime.snd e1 encBits).comp hr2
        have hpb3 := ComputableInPolyTime.snd e2 encBits
        have hpref3 := ComputableInPolyTime.bitsRowsWithInput hj3 hlam3 hpb3
        have hb3 := ComputableInPolyTime.bitsGetDWithInput hxs3 hj3 false
        have hsib3 := GGM.computableInPolyTime_selectChild hlam3 hz3
          (ComputableInPolyTime.bool_not.comp hb3)
        have hcur3 := GGM.computableInPolyTime_selectChild hlam3 hz3 hb3
        have hsuf3 := ComputableInPolyTime.bitsDropWithInput hxs3 (hj3.unary_add' (.const 1))
        have htail3 := (computableInPolyTime_ggmPuncKey G.polyTime_G).comp (hcur3.prod hsuf3)
        have hcons3 := (ComputableInPolyTime.cons encBits).comp (hsib3.prod htail3)
        have hpk3 := (ComputableInPolyTime.listAppend encBits).comp (hpref3.prod hcons3)
        have hy3 := (GGM.computableInPolyTime_eval G.polyTime_G).comp (hcur3.prod hsuf3)
        exact (ComputableInPolyTime.of_eq (f := eHop) (encOut := encBits) fun _ => rfl).comp
          ((ComputableInPolyTime.const true).prod
            (hlam3.prod (hxs3.prod (hpk3.prod hy3))))
      exact hxStar.bind_with (hprefS.bind_with hret.isPPTOn)
    have hno : IsPPTOn e1 encBits (fun p : List Bool × ℕ =>
        pure (eHop (false, ((decIn.decode p.1).1, ([], ([], [])))))) :=
      ((ComputableInPolyTime.of_eq (f := eHop) (encOut := encBits) fun _ => rfl).comp
        ((ComputableInPolyTime.const false).prod
          ((hlam0.comp (.fst _ _)).prod
            ((ComputableInPolyTime.const []).prod
              ((ComputableInPolyTime.const []).prod (.const [])))))).isPPTOn
    exact hj.bind_with (IsPPTOn.ite hcond hyes hno)
  let Qfalse : ClassicalQPT :=
    { width := fun _ => 0
      program := fun _ => pure [false]
      polyTime_width := ComputableInPolyTime.const 0
      oraclePPT := (ComputableInPolyTime.const [false]).isOraclePPTOn }
  let Qrun : ClassicalQPT := A.bindProb
    (fun raw => pure (eOut (decHop.decode raw).2))
    (((ComputableInPolyTime.of_eq (f := eOut) (encOut := encBits) fun _ => rfl).comp
      ((ComputableInPolyTime.snd _ _).comp decHop.computableInPolyTime)).isPPTOn)
  let Qbranch : ClassicalQPT := ClassicalQPT.condQPT
    (fun raw => (decHop.decode raw).1)
    ((ComputableInPolyTime.fst _ _).comp decHop.computableInPolyTime)
    Qrun Qfalse
  let B : ClassicalQPT := Qbranch.bindProb prepHop hprepHop
  have hB_eval (lam : ℕ) (z : List Bool) :
      B.evalBit (encPair encUnary encBits (lam, z)) =
      (PMF.uniformOfFintype (Fin (2 ^ (Nat.log 2 (L lam) + 1)))).bind fun j =>
        if j.val < L lam then
          (BitString.uniformList (L lam)).bind fun xStar =>
            (BitString.uniformList (j.val * lam)).bind fun prefBits =>
              let pref := BitString.listRows j.val lam prefBits
              let b := xStar.getD j.val false
              let sib := GGM.selectChild lam z (!b)
              let nextCur := GGM.selectChild lam z b
              let suf := xStar.drop (j.val + 1)
              A.evalBit (eOut (lam, (xStar, (pref ++ sib :: ggmPuncKey G.G nextCur suf,
                GGM.eval G.G nextCur suf))))
        else PMF.pure false := by
    rw [ClassicalQPT.evalBit_eq]
    have hdecIn : decIn.1 (encPair encUnary encBits (lam, z)) = (lam, z) := decIn.decode_enc _
    dsimp only [B]
    rw [ClassicalQPT.eval_bindProb]
    dsimp only [prepHop]
    rw [hdecIn, ProbComp.eval_bind, eval_sampleBoundedIndex, PMF.bind_bind, PMF.bind_map,
      PMF.map_bind]
    congr 1; funext j
    dsimp only [Function.comp_def]
    by_cases hj : j.val < L lam
    · have hmin : min (L lam) j.val = j.val := Nat.min_eq_right hj.le
      simp only [hmin, hj, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList,
        ProbComp.eval_pure, PMF.bind_bind, PMF.map_bind, PMF.pure_bind]
      congr 1; funext xStar
      congr 1; funext prefBits
      have hdecH : decHop.1 (eHop (true, (lam, (xStar,
          (BitString.listRows j.val lam prefBits ++
            GGM.selectChild lam z (!(xStar.getD j.val false)) ::
              ggmPuncKey G.G (GGM.selectChild lam z (xStar.getD j.val false))
                (xStar.drop (j.val + 1)),
           GGM.eval G.G (GGM.selectChild lam z (xStar.getD j.val false))
             (xStar.drop (j.val + 1))))))) = _ := decHop.decode_enc _
      dsimp only [Qbranch]
      rw [ClassicalQPT.eval_condQPT, hdecH]
      simp only [↓reduceIte]
      dsimp only [Qrun]
      rw [ClassicalQPT.eval_bindProb, hdecH, ProbComp.eval_pure, PMF.pure_bind,
        ClassicalQPT.evalBit_eq]
    · have hmin : min (L lam) j.val = L lam := Nat.min_eq_left (Nat.le_of_not_lt hj)
      simp only [hmin, lt_irrefl, hj, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      have hdecH : decHop.1 (eHop (false, (lam, ([], ([], []))))) = _ := decHop.decode_enc _
      dsimp only [Qbranch]
      rw [ClassicalQPT.eval_condQPT, hdecH]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Qfalse]
      rw [ClassicalQPT.eval_eq, ProbOracleComp.runWith_pure]
      simp only [PMF.map, PMF.pure_bind, Function.comp_def, List.headD_cons]
  have hadv_eq (lam : ℕ) :
      Game.advantage
        ((BitString.uniformList (L lam)).bind fun xStar =>
          (BitString.uniformList lam).bind fun k =>
            A.evalBit (eOut (lam, (xStar, (ggmPuncKey G.G k xStar, GGM.eval G.G k xStar)))))
        ((BitString.uniformList (L lam)).bind fun xStar =>
          (BitString.uniformList (L lam * lam)).bind fun pkBits =>
            (BitString.uniformList lam).bind fun y =>
              A.evalBit (eOut (lam, (xStar, (BitString.listRows (L lam) lam pkBits, y))))) =
      (2 ^ (Nat.log 2 (L lam) + 1) : ℕ) *
        Game.advantage
          ((BitString.uniformList lam).bind fun s =>
            B.evalBit (encPair encUnary encBits (lam, G.G s)))
          ((BitString.uniformList (2 * lam + 1)).bind fun z =>
            B.evalBit (encPair encUnary encBits (lam, z))) := by
    let hyb (j : ℕ) : PMF Bool :=
      (BitString.uniformList (L lam)).bind fun xStar =>
        (BitString.uniformList (j * lam)).bind fun prefBits =>
          (BitString.uniformList lam).bind fun cur =>
            A.evalBit (eOut (lam, (xStar,
              (BitString.listRows j lam prefBits ++ ggmPuncKey G.G cur (xStar.drop j),
               GGM.eval G.G cur (xStar.drop j)))))
    have hhyb0 : hyb 0 =
        (BitString.uniformList (L lam)).bind fun xStar =>
          (BitString.uniformList lam).bind fun k =>
            A.evalBit (eOut (lam, (xStar, (ggmPuncKey G.G k xStar, GGM.eval G.G k xStar)))) := by
      dsimp only [hyb]
      congr 1; funext xStar
      have h0 : BitString.uniformList (0 * lam) = PMF.pure [] := by
        simp [uniformList_zero]
      rw [h0, PMF.pure_bind]
      simp [BitString.listRows]
    have hhybL : hyb (L lam) =
        (BitString.uniformList (L lam)).bind fun xStar =>
          (BitString.uniformList (L lam * lam)).bind fun pkBits =>
            (BitString.uniformList lam).bind fun y =>
              A.evalBit (eOut (lam, (xStar, (BitString.listRows (L lam) lam pkBits, y)))) := by
      dsimp only [hyb]
      refine PMF.bind_congr_on_support _ _ _ fun xStar hxStar => ?_
      have hxlen : xStar.length = L lam := length_of_mem_support_uniformList hxStar
      have hdrop : xStar.drop (L lam) = [] := by rw [← hxlen, List.drop_length]
      simp only [hdrop, ggmPuncKey_nil, List.append_nil, GGM.eval_nil]
    have hreal :
        ((BitString.uniformList lam).bind fun s =>
          B.evalBit (encPair encUnary encBits (lam, G.G s))) =
        (PMF.uniformOfFintype (Fin (2 ^ (Nat.log 2 (L lam) + 1)))).bind fun j =>
          if j.val < L lam then hyb j.val else PMF.pure false := by
      simp_rw [hB_eval]
      rw [PMF.bind_comm]
      congr 1; funext j
      by_cases hj : j.val < L lam
      · simp only [hj, ↓reduceIte, hyb]
        rw [PMF.bind_comm (BitString.uniformList lam)]
        refine PMF.bind_congr_on_support _ _ _ fun xStar hxStar => ?_
        have hxlen : xStar.length = L lam := length_of_mem_support_uniformList hxStar
        rw [PMF.bind_comm (BitString.uniformList lam)]
        congr 1; funext prefBits
        refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
        have hslen : s.length = lam := length_of_mem_support_uniformList hs
        have hdrop : xStar.drop j.val = xStar.getD j.val false :: xStar.drop (j.val + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          simp [List.getD_eq_getElem?_getD, show j.val < xStar.length by omega]
        rw [hdrop, ggmPuncKey_cons, GGM.eval_cons]
        simp only [GGM.child, hslen]
      · simp only [hj, ↓reduceIte, PMF.bind_const]
    have hideal :
        ((BitString.uniformList (2 * lam + 1)).bind fun z =>
          B.evalBit (encPair encUnary encBits (lam, z))) =
        (PMF.uniformOfFintype (Fin (2 ^ (Nat.log 2 (L lam) + 1)))).bind fun j =>
          if j.val < L lam then hyb (j.val + 1) else PMF.pure false := by
      simp_rw [hB_eval]
      rw [PMF.bind_comm]
      congr 1; funext j
      by_cases hj : j.val < L lam
      · simp only [hj, ↓reduceIte, hyb]
        rw [PMF.bind_comm (BitString.uniformList (2 * lam + 1))]
        congr 1; funext xStar
        rw [PMF.bind_comm (BitString.uniformList (2 * lam + 1))]
        have hmul : (j.val + 1) * lam = j.val * lam + lam := by ring
        rw [hmul, uniformList_add (j.val * lam) lam, PMF.bind_bind]
        refine PMF.bind_congr_on_support _ _ _ fun prefBits hpb => ?_
        rw [PMF.bind_map]
        dsimp only [Function.comp_def]
        have hpblen : prefBits.length = j.val * lam := length_of_mem_support_uniformList hpb
        have hpair := congrArg (fun d : PMF (List Bool × List Bool) =>
            d.bind fun uv =>
              A.evalBit (eOut (lam, (xStar,
                (BitString.listRows j.val lam prefBits ++
                  uv.1 :: ggmPuncKey G.G uv.2 (xStar.drop (j.val + 1)),
                 GGM.eval G.G uv.2 (xStar.drop (j.val + 1)))))))
          (uniformList_selectChild_pair lam (xStar.getD j.val false))
        simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def] at hpair
        rw [hpair]
        refine PMF.bind_congr_on_support _ _ _ fun u hu => ?_
        have hulen : u.length = lam := length_of_mem_support_uniformList hu
        congr 1; funext v
        have hrows : BitString.listRows (j.val + 1) lam (prefBits ++ u) =
            BitString.listRows j.val lam prefBits ++ [u] := by
          simp only [BitString.listRows, List.range_succ, List.map_append, List.map_singleton]
          congr 1
          · refine List.map_congr_left fun r hr => ?_
            have hr_lt : r < j.val := List.mem_range.mp hr
            refine List.ext_getElem (by simp) fun i hi1 _ => ?_
            simp only [BitString.length_listRow] at hi1
            rw [BitString.getElem_listRow hi1, BitString.getElem_listRow hi1]
            have hidx : r * lam + i < prefBits.length := by
              have hle : (r + 1) * lam ≤ j.val * lam := Nat.mul_le_mul_right lam hr_lt
              rw [Nat.add_mul, Nat.one_mul] at hle
              omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
          · simp only [BitString.listRow, List.drop_left' hpblen, List.take_left' hulen]
        rw [hrows, List.append_assoc, List.singleton_append]
      · simp only [hj, ↓reduceIte, PMF.bind_const]
    have havg := Game.advantage_hybrid_average hyb (L lam) (2 ^ (Nat.log 2 (L lam) + 1))
      (Nat.le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two (L lam)))
    rw [← hreal, ← hideal, hhyb0, hhybL] at havg
    exact havg
  have hG_neg : Negligible fun lam =>
      Game.advantage
        ((BitString.uniformList lam).bind fun s =>
          B.evalBit (encPair encUnary encBits (lam, G.G s)))
        ((BitString.uniformList (2 * lam + 1)).bind fun z =>
          B.evalBit (encPair encUnary encBits (lam, z))) := by
    refine (G.indistinguishable B).congr fun lam => ?_
    rw [game_advantage_eq_toNNReal]
  have hloss : PolynomiallyBounded (fun lam => 2 ^ (Nat.log 2 (L lam) + 1)) :=
    dyadicSize_polynomiallyBounded.comp hL.polynomiallyBounded
  refine (hG_neg.polynomiallyBounded_mul hloss).congr fun lam => ?_
  rw [hadv_eq lam]

end Papers.arxiv_2506_19542
