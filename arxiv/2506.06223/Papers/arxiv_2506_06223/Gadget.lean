module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthon, Joost-Pieter Katoen, Zihan
   Zhou, "A Direct Reduction from Stochastic Parity Games to Simple Stochastic Games",
   arXiv:2506.06223, https://arxiv.org/abs/2506.06223. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06223.LowerBound
public import Papers.arxiv_2506_06223.StochasticGame

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Probability.ProbabilityMassFunction.Monad
import TauCeti.Probability.Kernel.ClosedClass.Basic
import TauCeti.Probability.Kernel.Reachability

/-!
# Gadget Construction and Cross-Path Bound for Transforming SPGs into SSGs

This module formalizes Section 3.1–3.2 and Appendix A.2 of Berthon, Katoen, and Zhou
(`arXiv:2506.06223`):

1. The gadget arena `G̃ = gadgetArena G p α` on `Ṽ ⊎ {v_win, v_lose}` (`GadgetVertex V`) of size
   `2 |V| + 2`, with canonical 1-to-1 strategy bijections `liftPureEve`, `liftPureAdam`.
2. **Lemma `lm:formal-crosspath`** (`formal_crosspath_of_le`, `formal_crosspath`): lower bound on
   the probability `Pr̃^{v̄}_{σ,γ}(crossPath)` of reaching a pBSCC before hitting a sink.

The BSCC winning bounds (Lemma `lm:formal-wineven`) and interval theorem (Lemma `lm:interval`)
live in `Papers.arxiv_2506_06223.GadgetBounds`.

## Main definitions

* `GadgetVertex`, `gadgetArena`, `liftPureEve`, `liftPureAdam`, `gadgetMC`.
* `deltaMin`, `pBSCC`, `crossPathBound`.

## Main results

* `card_gadgetVertex`: `|GadgetVertex V| = 2 * |V| + 2`.
* `formal_crosspath_of_le`, `formal_crosspath`: Lemma `lm:formal-crosspath`.
-/

namespace Papers.arxiv_2506_06223

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

public section

/-- Vertices of the gadget SSG `G̃`: for each `v ∈ V`, a bar copy `v̄` and a hat copy `v̂`, plus
absorbing sinks `v_win` and `v_lose`. -/
inductive GadgetVertex (V : Type*) where
  | bar (v : V)
  | hat (v : V)
  | win
  | lose
  deriving DecidableEq, Repr

/-- Equivalence `GadgetVertex V ≃ (V ⊕ V) ⊕ Bool`. -/
def gadgetVertexEquiv (V : Type*) : GadgetVertex V ≃ (V ⊕ V) ⊕ Bool where
  toFun
    | .bar v => Sum.inl (Sum.inl v)
    | .hat v => Sum.inl (Sum.inr v)
    | .win => Sum.inr true
    | .lose => Sum.inr false
  invFun
    | Sum.inl (Sum.inl v) => .bar v
    | Sum.inl (Sum.inr v) => .hat v
    | Sum.inr true => .win
    | Sum.inr false => .lose
  left_inv := by rintro (v | v | _ | _) <;> rfl
  right_inv := by rintro ((v | v) | (_ | _)) <;> rfl

instance {V : Type*} [Fintype V] : Fintype (GadgetVertex V) :=
  Fintype.ofEquiv ((V ⊕ V) ⊕ Bool) (gadgetVertexEquiv V).symm

instance {V : Type*} [Countable V] : Countable (GadgetVertex V) :=
  Countable.of_equiv ((V ⊕ V) ⊕ Bool) (gadgetVertexEquiv V).symm

instance {V : Type*} : MeasurableSpace (GadgetVertex V) := ⊤

instance {V : Type*} : DiscreteMeasurableSpace (GadgetVertex V) := ⟨fun _ => trivial⟩

/-- The gadget vertex set has size `2 * |V| + 2`. -/
theorem card_gadgetVertex (V : Type*) [Fintype V] :
    Fintype.card (GadgetVertex V) = 2 * Fintype.card V + 2 := by
  rw [Fintype.card_congr (gadgetVertexEquiv V), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_bool]
  omega

/-- Two-point probability mass function assigning mass `q` to `a` and `1 - q` to `b` (`a ≠ b`). -/
noncomputable def twoPointPMF {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF α :=
  ⟨fun x => if x = a then ENNReal.ofReal q else if x = b then ENNReal.ofReal (1 - q) else 0, by
    have hsum : HasSum (fun x : α =>
        (if x = a then ENNReal.ofReal q else 0) +
        (if x = b then ENNReal.ofReal (1 - q) else 0))
        (ENNReal.ofReal q + ENNReal.ofReal (1 - q)) :=
      (hasSum_ite_eq a (ENNReal.ofReal q)).add (hasSum_ite_eq b (ENNReal.ofReal (1 - q)))
    have hone : ENNReal.ofReal q + ENNReal.ofReal (1 - q) = 1 := by
      rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1)]
      simp
    rw [hone] at hsum
    refine hsum.congr_fun fun x => ?_
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]⟩

private theorem twoPointPMF_apply_toReal {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : α) :
    (twoPointPMF a b hab q hq0 hq1 x).toReal =
      if x = a then q else if x = b then 1 - q else 0 := by
  change (if x = a then ENNReal.ofReal q else if x = b then ENNReal.ofReal (1 - q) else 0).toReal
    = _
  split_ifs
  · exact ENNReal.toReal_ofReal hq0
  · exact ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)
  · simp

/-- **Gadget Arena Construction (`subsec:gadgets`, main.tex:790–810)**:
Given an SPG `(G, PA(p))` and priority-to-sink probabilities `α : ℕ → (0, 1)`, constructs the SSG
arena `G̃` on `GadgetVertex V = V̄ ⊎ V̂ ⊎ {v_win, v_lose}`. -/
noncomputable def gadgetArena {V : Type*} (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) :
    StochasticArena (GadgetVertex V) := by
  classical
  exact
    { owner := fun
        | .bar v => G.owner v
        | .hat _ => Owner.rand
        | .win => Owner.rand
        | .lose => Owner.rand
      edges := {e | match e.1, e.2 with
        | .bar u, .hat v => G.edge u v
        | .hat v, .bar w => v = w
        | .hat v, .win => Even (p v)
        | .hat v, .lose => Odd (p v)
        | .win, .win => True
        | .lose, .lose => True
        | _, _ => False}
      trans := fun
        | .bar u => (G.trans u).map GadgetVertex.hat
        | .hat v =>
            let sink : GadgetVertex V := if Even (p v) then .win else .lose
            have hne : GadgetVertex.bar v ≠ sink := by
              dsimp only [sink]; split_ifs <;> intro h <;> cases h
            twoPointPMF (.bar v) sink hne (1 - α (p v))
              (sub_nonneg.mpr (le_of_lt (hα1 (p v)))) (by linarith [hα0 (p v)])
        | .win => PMF.pure .win
        | .lose => PMF.pure .lose
      nonBlocking := fun
        | .bar u => let ⟨w, hw⟩ := G.nonBlocking u; ⟨.hat w, hw⟩
        | .hat v => ⟨.bar v, rfl⟩
        | .win => ⟨.win, trivial⟩
        | .lose => ⟨.lose, trivial⟩
      edge_iff_rand := by
        intro x hx y
        cases x with
        | bar u =>
          cases y with
          | hat w =>
            have hmem : ((G.trans u).map GadgetVertex.hat) (.hat w) ≠ 0 ↔ G.trans u w ≠ 0 := by
              rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
              constructor
              · rintro ⟨z, hz, heq⟩
                cases heq
                exact (PMF.mem_support_iff _ _).mp hz
              · intro hw
                exact ⟨w, (PMF.mem_support_iff _ _).mpr hw, rfl⟩
            exact (G.edge_iff_rand u hx w).trans hmem.symm
          | bar w =>
            simp only [Set.mem_ofPred_eq, false_iff, not_not]
            by_contra hne
            obtain ⟨z, _, heq⟩ :=
              (PMF.mem_support_map_iff ..).mp ((PMF.mem_support_iff _ _).mpr hne)
            cases heq
          | win =>
            simp only [Set.mem_ofPred_eq, false_iff, not_not]
            by_contra hne
            obtain ⟨z, _, heq⟩ :=
              (PMF.mem_support_map_iff ..).mp ((PMF.mem_support_iff _ _).mpr hne)
            cases heq
          | lose =>
            simp only [Set.mem_ofPred_eq, false_iff, not_not]
            by_contra hne
            obtain ⟨z, _, heq⟩ :=
              (PMF.mem_support_map_iff ..).mp ((PMF.mem_support_iff _ _).mpr hne)
            cases heq
        | hat v =>
          have h1pos : ENNReal.ofReal (1 - α (p v)) ≠ 0 :=
            (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hα1 (p v)))).ne'
          have hαpos : ENNReal.ofReal (1 - (1 - α (p v))) ≠ 0 :=
            (ENNReal.ofReal_pos.mpr (by linarith [hα0 (p v)])).ne'
          cases y with
          | bar w =>
            change v = w ↔ (if GadgetVertex.bar w = GadgetVertex.bar v then
              ENNReal.ofReal (1 - α (p v)) else
              if GadgetVertex.bar w = (if Even (p v) then .win else .lose) then
                ENNReal.ofReal (1 - (1 - α (p v))) else 0) ≠ 0
            by_cases hvw : v = w
            · subst hvw; simp [h1pos]
            · have hne1 : GadgetVertex.bar w ≠ GadgetVertex.bar v := fun h => hvw (by cases h; rfl)
              have hne2 : GadgetVertex.bar w ≠ (if Even (p v) then .win else .lose) := by
                split_ifs <;> intro h <;> cases h
              simp [hvw, hne1, hne2]
          | hat w =>
            change False ↔ (if GadgetVertex.hat w = GadgetVertex.bar v then
              ENNReal.ofReal (1 - α (p v)) else
              if GadgetVertex.hat w = (if Even (p v) then .win else .lose) then
                ENNReal.ofReal (1 - (1 - α (p v))) else 0) ≠ 0
            have hne1 : GadgetVertex.hat w ≠ GadgetVertex.bar v := by intro h; cases h
            have hne2 : GadgetVertex.hat w ≠ (if Even (p v) then .win else .lose) := by
              split_ifs <;> intro h <;> cases h
            simp [hne1, hne2]
          | win =>
            change Even (p v) ↔ (if GadgetVertex.win = GadgetVertex.bar v then
              ENNReal.ofReal (1 - α (p v)) else
              if GadgetVertex.win = (if Even (p v) then .win else .lose) then
                ENNReal.ofReal (1 - (1 - α (p v))) else 0) ≠ 0
            have hne1 : (GadgetVertex.win : GadgetVertex V) ≠ .bar v := by intro h; cases h
            by_cases he : Even (p v)
            · simp [he, hne1, hα0 (p v)]
            · simp [he, hne1]
          | lose =>
            change Odd (p v) ↔ (if GadgetVertex.lose = GadgetVertex.bar v then
              ENNReal.ofReal (1 - α (p v)) else
              if GadgetVertex.lose = (if Even (p v) then .win else .lose) then
                ENNReal.ofReal (1 - (1 - α (p v))) else 0) ≠ 0
            have hne1 : (GadgetVertex.lose : GadgetVertex V) ≠ .bar v := by intro h; cases h
            by_cases he : Even (p v)
            · have hno : ¬ Odd (p v) := Nat.not_odd_iff_even.mpr he
              simp [he, hno, hne1]
            · have ho : Odd (p v) := Nat.not_even_iff_odd.mp he
              simp [he, ho, hne1, hα0 (p v)]
        | win =>
          cases y <;> simp [PMF.pure_apply]
        | lose =>
          cases y <;> simp [PMF.pure_apply] }

/-- Canonical bijection `Σ_∃(G) ≃ Σ_∃(G̃)` on pure memoryless Eve strategies. -/
noncomputable def liftPureEve {V : Type*} (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) :
    PureMemorylessEve G ≃ PureMemorylessEve (gadgetArena G p α hα0 hα1) where
  toFun σ :=
    { next := fun x hx =>
        match x, hx with
        | .bar v, hv => .hat (σ.next v hv)
        | .hat _, h => by cases h
        | .win, h => by cases h
        | .lose, h => by cases h
      valid := fun x hx => by
        cases x with
        | bar v => exact σ.valid v hx
        | hat _ => cases hx
        | win => cases hx
        | lose => cases hx }
  invFun σ' :=
    { next := fun v hv =>
        match σ'.next (.bar v) hv with
        | .hat w => w
        | _ => v
      valid := fun v hv => by
        have hvalid := σ'.valid (.bar v) hv
        cases hnext : σ'.next (.bar v) hv with
        | hat w => simpa [hnext, gadgetArena, StochasticArena.edge_iff] using hvalid
        | bar _ => simp [hnext, gadgetArena, StochasticArena.edge_iff] at hvalid
        | win => simp [hnext, gadgetArena, StochasticArena.edge_iff] at hvalid
        | lose => simp [hnext, gadgetArena, StochasticArena.edge_iff] at hvalid }
  left_inv σ := by
    ext v hv
    rfl
  right_inv σ' := by
    ext x hx
    cases x with
    | bar v =>
      have hvalid := σ'.valid (.bar v) hx
      cases hnext : σ'.next (.bar v) hx with
      | hat w => simp [hnext]
      | bar _ => simp [hnext, gadgetArena, StochasticArena.edge_iff] at hvalid
      | win => simp [hnext, gadgetArena, StochasticArena.edge_iff] at hvalid
      | lose => simp [hnext, gadgetArena, StochasticArena.edge_iff] at hvalid
    | hat _ => cases hx
    | win => cases hx
    | lose => cases hx

/-- Canonical bijection `Σ_∀(G) ≃ Σ_∀(G̃)` on pure memoryless Adam strategies. -/
noncomputable def liftPureAdam {V : Type*} (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) :
    PureMemorylessAdam G ≃ PureMemorylessAdam (gadgetArena G p α hα0 hα1) where
  toFun γ :=
    { next := fun x hx =>
        match x, hx with
        | .bar v, hv => .hat (γ.next v hv)
        | .hat _, h => by cases h
        | .win, h => by cases h
        | .lose, h => by cases h
      valid := fun x hx => by
        cases x with
        | bar v => exact γ.valid v hx
        | hat _ => cases hx
        | win => cases hx
        | lose => cases hx }
  invFun γ' :=
    { next := fun v hv =>
        match γ'.next (.bar v) hv with
        | .hat w => w
        | _ => v
      valid := fun v hv => by
        have hvalid := γ'.valid (.bar v) hv
        cases hnext : γ'.next (.bar v) hv with
        | hat w => simpa [hnext, gadgetArena, StochasticArena.edge_iff] using hvalid
        | bar _ => simp [hnext, gadgetArena, StochasticArena.edge_iff] at hvalid
        | win => simp [hnext, gadgetArena, StochasticArena.edge_iff] at hvalid
        | lose => simp [hnext, gadgetArena, StochasticArena.edge_iff] at hvalid }
  left_inv γ := by
    ext v hv
    rfl
  right_inv γ' := by
    ext x hx
    cases x with
    | bar v =>
      have hvalid := γ'.valid (.bar v) hx
      cases hnext : γ'.next (.bar v) hx with
      | hat w => simp [hnext]
      | bar _ => simp [hnext, gadgetArena, StochasticArena.edge_iff] at hvalid
      | win => simp [hnext, gadgetArena, StochasticArena.edge_iff] at hvalid
      | lose => simp [hnext, gadgetArena, StochasticArena.edge_iff] at hvalid
    | hat _ => cases hx
    | win => cases hx
    | lose => cases hx

/-- Induced Markov chain `M̃_{σ,γ}` on `GadgetVertex V` for pure memoryless strategies `(σ, γ)`. -/
noncomputable def gadgetMC {V : Type*} (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) :
    Cslib.Probability.MarkovChain (GadgetVertex V) :=
  inducedMC (gadgetArena G p α hα0 hα1)
    (liftPureEve G p α hα0 hα1 σ) (liftPureAdam G p α hα0 hα1 γ)

theorem gadgetMC_eq {V : Type*} (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) :
    gadgetMC G p α hα0 hα1 σ γ =
      inducedMC (gadgetArena G p α hα0 hα1)
        (liftPureEve G p α hα0 hα1 σ) (liftPureAdam G p α hα0 hα1 γ) := by
  unfold gadgetMC
  exact show inducedMC (gadgetArena G p α hα0 hα1) _ _ = _ from rfl

section GadgetMCTransitions

variable {V : Type*} (G : StochasticArena V) (p : V → ℕ)
  (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1)
  (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G)

theorem transProb_gadgetMC_bar_hat (u w : V) :
    transProb (gadgetMC G p α hα0 hα1 σ γ) (.bar u) (.hat w) =
      transProb (inducedMC G σ γ) u w := by
  classical
  cases ho : G.owner u with
  | eve =>
    have ho' : (gadgetArena G p α hα0 hα1).owner (.bar u) = Owner.eve := ho
    rw [gadgetMC, transProb_inducedMC_eve _ _ _ ho', transProb_inducedMC_eve G σ γ ho]
    have hiff : (GadgetVertex.hat w = (liftPureEve G p α hα0 hα1 σ).next (.bar u) ho') ↔
        w = σ.next u ho := by
      change (GadgetVertex.hat w = GadgetVertex.hat (σ.next u ho)) ↔ w = σ.next u ho
      constructor <;> intro h
      · cases h; rfl
      · rw [h]
    simp [hiff]
  | adam =>
    have ho' : (gadgetArena G p α hα0 hα1).owner (.bar u) = Owner.adam := ho
    rw [gadgetMC, transProb_inducedMC_adam _ _ _ ho', transProb_inducedMC_adam G σ γ ho]
    have hiff : (GadgetVertex.hat w = (liftPureAdam G p α hα0 hα1 γ).next (.bar u) ho') ↔
        w = γ.next u ho := by
      change (GadgetVertex.hat w = GadgetVertex.hat (γ.next u ho)) ↔ w = γ.next u ho
      constructor <;> intro h
      · cases h; rfl
      · rw [h]
    simp [hiff]
  | rand =>
    have ho' : (gadgetArena G p α hα0 hα1).owner (.bar u) = Owner.rand := ho
    rw [gadgetMC, transProb_inducedMC_rand _ _ _ ho', transProb_inducedMC_rand G σ γ ho,
      randProb_eq, randProb_eq]
    change (((G.trans u).map GadgetVertex.hat) (.hat w)).toReal = _
    rw [PMF.map_apply]
    congr 1
    rw [tsum_eq_single w]
    · simp
    · intro a ha
      have hne : GadgetVertex.hat w ≠ GadgetVertex.hat a := fun he => ha (by cases he; rfl)
      simp [hne]

theorem transProb_gadgetMC_bar_nonhat (u : V) {x : GadgetVertex V} (hx : ∀ w, x ≠ .hat w) :
    transProb (gadgetMC G p α hα0 hα1 σ γ) (.bar u) x = 0 := by
  classical
  cases ho : G.owner u with
  | eve =>
    have ho' : (gadgetArena G p α hα0 hα1).owner (.bar u) = Owner.eve := ho
    rw [gadgetMC, transProb_inducedMC_eve _ _ _ ho']
    have hne : x ≠ (liftPureEve G p α hα0 hα1 σ).next (.bar u) ho' := hx _
    simp [hne]
  | adam =>
    have ho' : (gadgetArena G p α hα0 hα1).owner (.bar u) = Owner.adam := ho
    rw [gadgetMC, transProb_inducedMC_adam _ _ _ ho']
    have hne : x ≠ (liftPureAdam G p α hα0 hα1 γ).next (.bar u) ho' := hx _
    simp [hne]
  | rand =>
    have ho' : (gadgetArena G p α hα0 hα1).owner (.bar u) = Owner.rand := ho
    rw [gadgetMC, transProb_inducedMC_rand _ _ _ ho', randProb_eq]
    change (((G.trans u).map GadgetVertex.hat) x).toReal = 0
    rw [PMF.map_apply]
    simp [hx]

theorem transProb_gadgetMC_hat_bar [DecidableEq V] (u w : V) :
    transProb (gadgetMC G p α hα0 hα1 σ γ) (.hat u) (.bar w) =
      if w = u then 1 - α (p u) else 0 := by
  have ho' : (gadgetArena G p α hα0 hα1).owner (.hat u) = Owner.rand := rfl
  rw [gadgetMC, transProb_inducedMC_rand _ _ _ ho', randProb_eq]
  dsimp only [gadgetArena]
  rw [@twoPointPMF_apply_toReal (GadgetVertex V)
    (@instDecidableEqGadgetVertex V (fun a b => Classical.propDecidable (a = b)))]
  have hne2 : GadgetVertex.bar w ≠ (if Even (p u) then .win else .lose) := by
    split_ifs <;> intro h <;> cases h
  by_cases hwu : w = u
  · subst hwu; simp
  · have hne1 : GadgetVertex.bar w ≠ GadgetVertex.bar u := fun h => hwu (by cases h; rfl)
    simp [hwu, hne1, hne2]

theorem transProb_gadgetMC_hat_hat (u w : V) :
    transProb (gadgetMC G p α hα0 hα1 σ γ) (.hat u) (.hat w) = 0 := by
  classical
  have ho' : (gadgetArena G p α hα0 hα1).owner (.hat u) = Owner.rand := rfl
  rw [gadgetMC, transProb_inducedMC_rand _ _ _ ho', randProb_eq]
  dsimp only [gadgetArena]
  rw [twoPointPMF_apply_toReal]
  have hne1 : GadgetVertex.hat w ≠ GadgetVertex.bar u := by intro h; cases h
  have hne2 : GadgetVertex.hat w ≠ (if Even (p u) then .win else .lose) := by
    split_ifs <;> intro h <;> cases h
  simp [hne1, hne2]

theorem transProb_gadgetMC_hat_win (u : V) [Decidable (Even (p u))] :
    transProb (gadgetMC G p α hα0 hα1 σ γ) (.hat u) .win =
      if Even (p u) then α (p u) else 0 := by
  classical
  have ho' : (gadgetArena G p α hα0 hα1).owner (.hat u) = Owner.rand := rfl
  rw [gadgetMC, transProb_inducedMC_rand _ _ _ ho', randProb_eq]
  dsimp only [gadgetArena]
  rw [twoPointPMF_apply_toReal]
  have hne1 : (GadgetVertex.win : GadgetVertex V) ≠ .bar u := by intro h; cases h
  by_cases he : Even (p u) <;> simp [he, hne1]

theorem transProb_gadgetMC_hat_lose (u : V) [Decidable (Odd (p u))] :
    transProb (gadgetMC G p α hα0 hα1 σ γ) (.hat u) .lose =
      if Odd (p u) then α (p u) else 0 := by
  classical
  have ho' : (gadgetArena G p α hα0 hα1).owner (.hat u) = Owner.rand := rfl
  rw [gadgetMC, transProb_inducedMC_rand _ _ _ ho', randProb_eq]
  dsimp only [gadgetArena]
  rw [twoPointPMF_apply_toReal]
  have hne1 : (GadgetVertex.lose : GadgetVertex V) ≠ .bar u := by intro h; cases h
  by_cases he : Even (p u)
  · have hno : ¬ Odd (p u) := Nat.not_odd_iff_even.mpr he
    simp [he, hno, hne1]
  · have ho : Odd (p u) := Nat.not_even_iff_odd.mp he
    simp [he, ho, hne1]

theorem transProb_gadgetMC_win [DecidableEq V] (x : GadgetVertex V) :
    transProb (gadgetMC G p α hα0 hα1 σ γ) .win x = if x = .win then 1 else 0 := by
  have ho' : (gadgetArena G p α hα0 hα1).owner .win = Owner.rand := rfl
  rw [gadgetMC, transProb_inducedMC_rand _ _ _ ho', randProb_eq]
  change ((PMF.pure GadgetVertex.win) x).toReal = _
  rw [PMF.pure_apply]
  split_ifs <;> simp

theorem transProb_gadgetMC_lose [DecidableEq V] (x : GadgetVertex V) :
    transProb (gadgetMC G p α hα0 hα1 σ γ) .lose x = if x = .lose then 1 else 0 := by
  have ho' : (gadgetArena G p α hα0 hα1).owner .lose = Owner.rand := rfl
  rw [gadgetMC, transProb_inducedMC_rand _ _ _ ho', randProb_eq]
  change ((PMF.pure GadgetVertex.lose) x).toReal = _
  rw [PMF.pure_apply]
  split_ifs <;> simp

theorem sum_gadgetVertex {V : Type*} [Fintype V] (f : GadgetVertex V → ℝ) :
    ∑ x : GadgetVertex V, f x =
      (∑ v : V, f (.bar v)) + (∑ v : V, f (.hat v)) + f .win + f .lose := by
  have he : ∑ x : GadgetVertex V, f x =
      ∑ y : (V ⊕ V) ⊕ Bool, f ((gadgetVertexEquiv V).symm y) :=
    Fintype.sum_equiv (gadgetVertexEquiv V) _ _ fun x => by simp
  rw [he, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  dsimp [gadgetVertexEquiv]
  ring

/-- Absorbing sinks `v_win` and `v_lose` have disjoint reachability events, so
`Pr̃^x(Reach(v_win)) + Pr̃^x(Reach(v_lose)) ≤ 1`. -/
theorem reachProb_gadgetMC_win_add_lose_le_one [Finite V] (x : GadgetVertex V) :
    reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} x +
      reachProb (gadgetMC G p α hα0 hα1 σ γ) {.lose} x ≤ 1 := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let Pt := gadgetMC G p α hα0 hα1 σ γ
  have hclW : (mcKernel Pt).IsClosedSet ({.win} : Set (GadgetVertex V)) := by
    rw [isClosedSet_iff_transProb]
    intro u hu w huw
    rw [Set.mem_singleton_iff] at hu
    rw [hu, transProb_gadgetMC_win] at huw
    split_ifs at huw with hw
    · exact hw
    · linarith
  have hclL : (mcKernel Pt).IsClosedSet ({.lose} : Set (GadgetVertex V)) := by
    rw [isClosedSet_iff_transProb]
    intro u hu w huw
    rw [Set.mem_singleton_iff] at hu
    rw [hu, transProb_gadgetMC_lose] at huw
    split_ifs at huw with hw
    · exact hw
    · linarith
  have hdisj : pathMeasure Pt x (reachEvent {.win} ∩ reachEvent {.lose}) = 0 := by
    have hae : ∀ᵐ π ∂pathMeasure Pt x, π ∉ reachEvent {.win} ∩ reachEvent {.lose} := by
      filter_upwards [ae_forall_reaches_pathMeasure Pt x] with π hr ⟨hw, hl⟩
      obtain ⟨i, hi⟩ := (mem_reachEvent_iff _ π).mp hw
      obtain ⟨j, hj⟩ := (mem_reachEvent_iff _ π).mp hl
      rcases le_total i j with hij | hji
      · have h := (Kernel.isClosedSet_iff_forall_reaches_mem.mp hclW) (π i) hi (π j) (hr i j hij)
        rw [Set.mem_singleton_iff] at h hj
        have : (GadgetVertex.win : GadgetVertex V) = .lose := h.symm.trans hj
        cases this
      · have h := (Kernel.isClosedSet_iff_forall_reaches_mem.mp hclL) (π j) hj (π i) (hr j i hji)
        rw [Set.mem_singleton_iff] at h hi
        have : (GadgetVertex.lose : GadgetVertex V) = .win := h.symm.trans hi
        cases this
    have h0 := ae_iff.mp hae
    simpa using h0
  have hadd := measureReal_union_add_inter (μ := pathMeasure Pt x)
    (s := reachEvent {.win}) (t := reachEvent {.lose}) (measurableSet_reachEvent _)
  have h0r : (pathMeasure Pt x).real (reachEvent {.win} ∩ reachEvent {.lose}) = 0 := by
    simp [Measure.real, hdisj]
  have _ : IsProbabilityMeasure (pathMeasure Pt x) := pathMeasure_isProbabilityMeasure Pt x
  have hle1 : (pathMeasure Pt x).real (reachEvent {.win} ∪ reachEvent {.lose}) ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  rw [reachProb_eq, reachProb_eq]
  linarith

end GadgetMCTransitions

/-- Minimum positive random transition probability `δ_min` of a finite stochastic arena `G`
(defaulting to `1` if `V_R = ∅`). -/
noncomputable def deltaMin {V : Type*} [Fintype V] (G : StochasticArena V) : ℝ := by
  classical
  let S : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter fun e => G.owner e.1 = Owner.rand ∧ 0 < randProb G e.1 e.2
  exact if h : S.Nonempty then S.inf' h (fun e => randProb G e.1 e.2) else 1

theorem deltaMin_pos {V : Type*} [Fintype V] (G : StochasticArena V) : 0 < deltaMin G := by
  classical
  unfold deltaMin
  dsimp only
  split_ifs with h
  · obtain ⟨e, he, hmin⟩ := Finset.exists_mem_eq_inf' h (fun e => randProb G e.1 e.2)
    rw [hmin]
    exact (Finset.mem_filter.mp he).2.2
  · exact zero_lt_one

theorem deltaMin_le_one {V : Type*} [Fintype V] (G : StochasticArena V) : deltaMin G ≤ 1 := by
  classical
  unfold deltaMin
  dsimp only
  split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact (Finset.inf'_le (fun e => randProb G e.1 e.2) he).trans (randProb_le_one G e.1 e.2)
  · exact le_rfl

theorem le_deltaMin {V : Type*} [Fintype V] (G : StochasticArena V) {c : ℝ}
    (hc1 : c ≤ 1)
    (hpos : ∀ u w : V, G.owner u = Owner.rand → 0 < randProb G u w → c ≤ randProb G u w) :
    c ≤ deltaMin G := by
  classical
  unfold deltaMin
  dsimp only
  split_ifs with h
  · refine Finset.le_inf' h _ fun e he => ?_
    have hm : G.owner e.1 = Owner.rand ∧ 0 < randProb G e.1 e.2 :=
      (Finset.mem_filter.mp he).2
    exact hpos e.1 e.2 hm.1 hm.2
  · exact hc1

theorem deltaMin_le_randProb {V : Type*} [Fintype V] (G : StochasticArena V) {u w : V}
    (hu : G.owner u = Owner.rand) (hpos : 0 < randProb G u w) :
    deltaMin G ≤ randProb G u w := by
  classical
  unfold deltaMin
  dsimp only
  have hmem : (u, w) ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun e : V × V => G.owner e.1 = Owner.rand ∧ 0 < randProb G e.1 e.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hu, hpos⟩
  have hne : ((Finset.univ ×ˢ Finset.univ).filter
      (fun e : V × V => G.owner e.1 = Owner.rand ∧ 0 < randProb G e.1 e.2)).Nonempty :=
    ⟨(u, w), hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (fun e => randProb G e.1 e.2) hmem

theorem deltaMin_le_transProb {V : Type*} [Fintype V] (G : StochasticArena V)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) {u w : V}
    (hpos : 0 < transProb (inducedMC G σ γ) u w) :
    deltaMin G ≤ transProb (inducedMC G σ γ) u w := by
  classical
  cases ho : G.owner u with
  | eve =>
    rw [transProb_inducedMC_eve G σ γ ho w] at hpos ⊢
    split_ifs at hpos ⊢
    · exact deltaMin_le_one G
    · linarith
  | adam =>
    rw [transProb_inducedMC_adam G σ γ ho w] at hpos ⊢
    split_ifs at hpos ⊢
    · exact deltaMin_le_one G
    · linarith
  | rand =>
    rw [transProb_inducedMC_rand G σ γ ho w] at hpos ⊢
    exact deltaMin_le_randProb G ho hpos

/-- The pBSCC counterpart `Ũ = Ū ⊎ Û` in `G̃` of a vertex subset `U ⊆ V`. -/
def pBSCC {V : Type*} (U : Set V) : Set (GadgetVertex V) :=
  {x | ∃ u ∈ U, x = .bar u ∨ x = .hat u}


theorem mem_pBSCC_iff {V : Type*} {U : Set V} {x : GadgetVertex V} :
    x ∈ pBSCC U ↔ ∃ u ∈ U, x = .bar u ∨ x = .hat u := by
  rfl
/-- Explicit lower-bound expression of Lemma `lm:formal-crosspath` (main.tex:899):
`((1 - x_0) * x_0 ^ n) / ((1 - x_0) - (1 - x_0 ^ n) * x_1)` where `x_0 = s(1 - α_0)` and
`x_1 = (1 - s)(1 - α_0)`. -/
noncomputable def crossPathBound (n : ℕ) (s α₀ : ℝ) : ℝ :=
  let x₀ := s * (1 - α₀)
  let x₁ := (1 - s) * (1 - α₀)
  ((1 - x₀) * x₀ ^ n) / ((1 - x₀) - (1 - x₀ ^ n) * x₁)

theorem crossPathBound_eq_sinkLowerBound {n : ℕ} (hn : 1 ≤ n) (s α₀ : ℝ) :
    crossPathBound n s α₀ =
      sinkLowerBound (n - 1) α₀ (s * (1 - α₀)) ((1 - s) * (1 - α₀)) (s * (1 - α₀)) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [crossPathBound, sinkLowerBound_eq]
    simp only [Nat.add_sub_cancel]
    congr 1
    · rw [pow_succ]; ring
    · rw [pow_succ]; ring


section FormalCrossPath

/-- **Generalized Lemma `lm:formal-crosspath`**: for any lower bound `s ∈ (0, 1)` on positive
transitions of `G` (`s ≤ δ_min`) and antitone `α : ℕ → (0, 1)`, the probability of reaching a
pBSCC from `v̄` in `M̃_{σ,γ}` is at least `crossPathBound |V| s (α 0)`. -/
theorem formal_crosspath_of_le {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hs_le : s ≤ deltaMin G)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V) :
    crossPathBound (Fintype.card V) s (α 0) ≤
      reachProb (gadgetMC G p α hα0 hα1 σ γ) (pBSCC (bsccUnion (inducedMC G σ γ))) (.bar v) := by
  classical
  let P := inducedMC G σ γ
  let Pt := gadgetMC G p α hα0 hα1 σ γ
  let B := bsccUnion P
  let T := pBSCC B
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [crossPathBound_eq_sinkLowerBound hn1]
  let s₀ : ℝ := s * (1 - α 0)
  let x₁ : ℝ := (1 - s) * (1 - α 0)
  have hs₀0 : 0 < s₀ := mul_pos hs0 (sub_pos.mpr (hα1 0))
  have hs₀1 : s₀ < 1 := by
    have h1 : 1 - α 0 < 1 := by linarith [hα0 0]
    nlinarith
  have hx₁1 : x₁ < 1 := by
    have h1 : 1 - α 0 < 1 := by linarith [hα0 0]
    nlinarith
  by_cases hvB : v ∈ B
  · have hmem : GadgetVertex.bar v ∈ T := ⟨v, hvB, Or.inl rfl⟩
    rw [reachProb_eq_one_of_mem Pt hmem]
    have hd := sinkLowerBound_denom_pos (Fintype.card V - 1) (le_of_lt (hα0 0)) hs₀0 hs₀1 hx₁1
    dsimp only at hd
    rw [sinkLowerBound_eq]
    dsimp only
    rw [div_le_one hd, sinkLowerBound_denom_eq]
    have hsm1 : s₀ ^ (Fintype.card V - 1) ≤ 1 := pow_le_one₀ (le_of_lt hs₀0) (le_of_lt hs₀1)
    have hsm0 : 0 ≤ s₀ ^ (Fintype.card V - 1) := pow_nonneg (le_of_lt hs₀0) _
    have h1 : (1 - s₀) * s₀ ^ (Fintype.card V - 1) * s₀ ≤
        (1 - s₀) * (1 - x₁) * s₀ ^ (Fintype.card V - 1) := by
      have hle : s₀ ≤ 1 - x₁ := by dsimp only [s₀, x₁]; nlinarith [hα0 0]
      have hfac : 0 ≤ (1 - s₀) * s₀ ^ (Fintype.card V - 1) :=
        mul_nonneg (sub_nonneg.mpr (le_of_lt hs₀1)) hsm0
      nlinarith
    nlinarith [hα0 0]
  · -- Transient case: build `M_3` directly on `W := {u : V // u ∉ B} ⊕ Bool`.
    let VT_sub := {u : V // u ∉ B}
    let W := VT_sub ⊕ Bool
    have : DiscreteMeasurableSpace W :=
      ⟨fun s => ⟨show MeasurableSet (Sum.inl ⁻¹' s) from MeasurableSet.of_discrete, trivial⟩⟩
    let vb : W := Sum.inr true
    let vs : W := Sum.inr false
    let VT_fin : Finset W := Finset.univ.image Sum.inl
    let f3 : W → W → ℝ := fun a b =>
      match a, b with
      | Sum.inl u, Sum.inl w => transProb P u.1 w.1 * (1 - α 0)
      | Sum.inl u, Sum.inr true => transProbSet P u.1 B * (1 - α 0)
      | Sum.inl _, Sum.inr false => α 0
      | Sum.inr true, Sum.inr true => 1
      | Sum.inr false, Sum.inr false => 1
      | _, _ => 0
    have hf3_nn : ∀ a b, 0 ≤ f3 a b := by
      intro a b
      cases a with
      | inl u =>
        cases b with
        | inl w => exact mul_nonneg (transProb_nonneg P u.1 w.1) (sub_nonneg.mpr (le_of_lt (hα1 0)))
        | inr c =>
          cases c
          · exact le_of_lt (hα0 0)
          · exact mul_nonneg (transProbSet_nonneg P u.1 B) (sub_nonneg.mpr (le_of_lt (hα1 0)))
      | inr c =>
        cases c <;> cases b with
        | inl _ => exact le_rfl
        | inr d => cases d <;> norm_num
    have hf3_sum : ∀ a : W, ∑ b : W, f3 a b = 1 := by
      intro a
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      cases a with
      | inl u =>
        dsimp only [f3]
        have hpart : (∑ w : VT_sub, transProb P u.1 w.1) + transProbSet P u.1 B = 1 := by
          rw [transProbSet_eq_sum]
          have hsub : ∑ w : VT_sub, transProb P u.1 w.1 =
              ∑ w : V, if w ∉ B then transProb P u.1 w else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun w _ => w.1)
              (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [hsub, ← Finset.sum_add_distrib]
          have heq : ∑ w : V, ((if w ∉ B then transProb P u.1 w else 0) +
              if w ∈ B then transProb P u.1 w else 0) = ∑ w : V, transProb P u.1 w :=
            Finset.sum_congr rfl fun w _ => by by_cases hw : w ∈ B <;> simp [hw]
          rw [heq, sum_transProb_eq_one]
        rw [← Finset.sum_mul]
        nlinarith
      | inr c =>
        cases c <;> simp [f3]
    let M3 : Cslib.Probability.MarkovChain W := mkMarkovChainReal f3 hf3_nn hf3_sum
    -- Step 1-3 combined: `reachProb M3 {vb} (Sum.inl u) ≤ reachProb Pt T (.bar u)` via
    -- superharmonicity.
    have hwin_not_T : ∀ (u : GadgetVertex V), u = .win ∨ u = .lose →
        reachProb Pt T u = 0 := by
      intro u hu
      have hcl : (mcKernel Pt).IsClosedSet ({u} : Set (GadgetVertex V)) := by
        rw [isClosedSet_iff_transProb]
        intro a ha b hab
        rw [Set.mem_singleton_iff] at ha
        rw [ha] at hab
        rcases hu with rfl | rfl
        · rw [transProb_gadgetMC_win] at hab
          split_ifs at hab with hb
          · exact hb
          · linarith
        · rw [transProb_gadgetMC_lose] at hab
          split_ifs at hab with hb
          · exact hb
          · linarith
      refine reachProb_eq_zero_of_notMem_preStar Pt fun hpre => ?_
      obtain ⟨t, ht, hreach⟩ := (mem_preStar_iff Pt T u).mp hpre
      have hmem := (Kernel.isClosedSet_iff_forall_reaches_mem.mp hcl) u rfl t hreach
      rw [Set.mem_singleton_iff] at hmem
      obtain ⟨_, _, h1 | h1⟩ := ht <;> rcases hu with rfl | rfl <;>
        rw [hmem] at h1 <;> cases h1
    have hM3_le_Pt : ∀ a : W, reachProb M3 {vb} a ≤
        match a with
        | Sum.inl u => reachProb Pt T (.bar u.1)
        | Sum.inr true => 1
        | Sum.inr false => 0 := by
      let x : W → ℝ := fun
        | Sum.inl u => reachProb Pt T (.bar u.1)
        | Sum.inr true => 1
        | Sum.inr false => 0
      refine reachProb_le_of_superharmonic M3 {vb} x ?_ ?_ ?_
      · intro a
        cases a with
        | inl u => exact reachProb_nonneg Pt T (.bar u.1)
        | inr c => cases c <;> norm_num
      · intro a ha
        rw [Set.mem_singleton_iff] at ha
        rw [ha]
      · intro a ha
        rw [Set.mem_singleton_iff] at ha
        cases a with
        | inr c =>
          cases c
          · rw [Fintype.sum_sum_type, Fintype.sum_bool]
            simp [M3, transProb_mkMarkovChainReal, f3, x]
          · exact (ha rfl).elim
        | inl u =>
          dsimp only [x]
          have hbar_not : GadgetVertex.bar u.1 ∉ T := by
            rintro ⟨w, hwB, hbar | hhat⟩
            · cases hbar; exact u.2 hwB
            · cases hhat
          have hbar_rec := reachProb_eq_sum_of_notMem Pt hbar_not
          rw [sum_gadgetVertex] at hbar_rec
          have hbar_zero : (∑ w : V, transProb Pt (.bar u.1) (.bar w) * reachProb Pt T (.bar w)) =
            0 :=
            Finset.sum_eq_zero fun w _ => by
              rw [transProb_gadgetMC_bar_nonhat G p α hα0 hα1 σ γ u.1 (fun _ h => by cases h),
                zero_mul]
          have hwin_z : transProb Pt (.bar u.1) .win * reachProb Pt T .win = 0 := by
            rw [transProb_gadgetMC_bar_nonhat G p α hα0 hα1 σ γ u.1 (fun _ h => by cases h),
              zero_mul]
          have hlose_z : transProb Pt (.bar u.1) .lose * reachProb Pt T .lose = 0 := by
            rw [transProb_gadgetMC_bar_nonhat G p α hα0 hα1 σ γ u.1 (fun _ h => by cases h),
              zero_mul]
          rw [hbar_zero, hwin_z, hlose_z, zero_add, add_zero, add_zero] at hbar_rec
          have hhat_lb : ∀ w : V,
              (if w ∈ B then 1 - α 0 else (1 - α 0) * reachProb Pt T (.bar w)) ≤
                reachProb Pt T (.hat w) := by
            intro w
            by_cases hwB : w ∈ B
            · simp only [hwB, ↓reduceIte]
              have hwT : GadgetVertex.hat w ∈ T := ⟨w, hwB, Or.inr rfl⟩
              rw [reachProb_eq_one_of_mem Pt hwT]
              linarith [hα0 0]
            · simp only [hwB, ↓reduceIte]
              have hhat_not : GadgetVertex.hat w ∉ T := by
                rintro ⟨z, hzB, hbar | hhat⟩
                · cases hbar
                · cases hhat; exact hwB hzB
              have hhat_rec := reachProb_eq_sum_of_notMem Pt hhat_not
              rw [sum_gadgetVertex] at hhat_rec
              have h1 : (∑ z : V, transProb Pt (.hat w) (.hat z) * reachProb Pt T (.hat z)) = 0 :=
                Finset.sum_eq_zero fun z _ => by rw [transProb_gadgetMC_hat_hat, zero_mul]
              have h2 : transProb Pt (.hat w) .win * reachProb Pt T .win = 0 := by
                rw [hwin_not_T .win (Or.inl rfl), mul_zero]
              have h3 : transProb Pt (.hat w) .lose * reachProb Pt T .lose = 0 := by
                rw [hwin_not_T .lose (Or.inr rfl), mul_zero]
              have h4 : ∑ z : V, transProb Pt (.hat w) (.bar z) * reachProb Pt T (.bar z) =
                  (1 - α (p w)) * reachProb Pt T (.bar w) := by
                dsimp only [Pt]
                simp_rw [transProb_gadgetMC_hat_bar]
                simp
              rw [h1, h2, h3, h4, add_zero, add_zero, add_zero] at hhat_rec
              rw [hhat_rec]
              have hαle : α (p w) ≤ α 0 := hα_anti (Nat.zero_le (p w))
              exact mul_le_mul_of_nonneg_right (by linarith) (reachProb_nonneg Pt T (.bar w))
          rw [Fintype.sum_sum_type, Fintype.sum_bool]
          simp only [M3, transProb_mkMarkovChainReal, f3, mul_one, mul_zero, add_zero]
          rw [transProbSet_eq_sum]
          have hsub_sum : (∑ w : VT_sub, transProb P u.1 w.1 * (1 - α 0) *
              reachProb Pt T (.bar w.1)) =
              ∑ w : V, if w ∉ B then transProb P u.1 w * (1 - α 0) * reachProb Pt T (.bar w)
                else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun w _ => w.1)
              (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [hsub_sum, Finset.sum_mul, ← Finset.sum_add_distrib, hbar_rec]
          refine Finset.sum_le_sum fun w _ => ?_
          rw [transProb_gadgetMC_bar_hat]
          have hlb := hhat_lb w
          by_cases hwB : w ∈ B
          · simp only [hwB, not_true_eq_false, ↓reduceIte, zero_add] at hlb ⊢
            exact mul_le_mul_of_nonneg_left hlb (transProb_nonneg P u.1 w)
          · simp only [hwB, not_false_eq_true, ↓reduceIte, zero_mul, add_zero] at hlb ⊢
            calc transProb P u.1 w * (1 - α 0) * reachProb Pt T (.bar w)
                = transProb P u.1 w * ((1 - α 0) * reachProb Pt T (.bar w)) := by ring
              _ ≤ transProb P u.1 w * reachProb Pt T (.hat w) :=
                  mul_le_mul_of_nonneg_left hlb (transProb_nonneg P u.1 w)
    -- Verify hypotheses of `dfv_reduce_frontier` on `M3`.
    have hM3_vb : transProb M3 vb vb = 1 := by simp [M3, vb, transProb_mkMarkovChainReal, f3]
    have hM3_vs : transProb M3 vs vs = 1 := by simp [M3, vs, transProb_mkMarkovChainReal, f3]
    have hM3_Tvs : ∀ a ∈ VT_fin, transProb M3 a vs = α 0 := by
      intro a ha
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      simp [M3, vs, transProb_mkMarkovChainReal, f3]
    have hM3_min : ∀ a ∈ VT_fin, ∀ b : W, b ∈ VT_fin ∨ b = vb →
        0 < transProb M3 a b → s₀ ≤ transProb M3 a b := by
      intro a ha b hb hpos
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      rcases hb with hbT | rfl
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hbT
        simp only [M3, transProb_mkMarkovChainReal, f3] at hpos ⊢
        have hpuw : 0 < transProb P u.1 w.1 :=
          pos_of_mul_pos_left hpos (sub_nonneg.mpr (le_of_lt (hα1 0)))
        have hsle := hs_le.trans (deltaMin_le_transProb G σ γ hpuw)
        exact mul_le_mul_of_nonneg_right hsle (sub_nonneg.mpr (le_of_lt (hα1 0)))
      · simp only [M3, vb, transProb_mkMarkovChainReal, f3] at hpos ⊢
        have hpB : 0 < transProbSet P u.1 B :=
          pos_of_mul_pos_left hpos (sub_nonneg.mpr (le_of_lt (hα1 0)))
        rw [transProbSet_eq_sum] at hpB ⊢
        have hex : ∃ w ∈ B, 0 < transProb P u.1 w := by
          by_contra hall
          push Not at hall
          have h0 : ∑ w : V, (if w ∈ B then transProb P u.1 w else 0) = 0 :=
            Finset.sum_eq_zero fun w _ => by
              by_cases hw : w ∈ B
              · simp [hw, le_antisymm (hall w hw) (transProb_nonneg P u.1 w)]
              · simp [hw]
          linarith
        obtain ⟨w, hwB, hpuw⟩ := hex
        have hsle : s ≤ ∑ z : V, if z ∈ B then transProb P u.1 z else 0 := by
          have h1 := hs_le.trans (deltaMin_le_transProb G σ γ hpuw)
          have h2 : (if w ∈ B then transProb P u.1 w else 0) ≤
              ∑ z : V, if z ∈ B then transProb P u.1 z else 0 :=
            Finset.single_le_sum (f := fun z : V => if z ∈ B then transProb P u.1 z else 0)
              (fun z _ => by split_ifs <;> [exact transProb_nonneg P u.1 z; exact le_rfl])
              (Finset.mem_univ w)
          simp only [hwB, ↓reduceIte] at h2
          exact h1.trans h2
        exact mul_le_mul_of_nonneg_right hsle (sub_nonneg.mpr (le_of_lt (hα1 0)))
    have hM3_reach : ∀ a ∈ VT_fin, 0 < reachProb M3 {vb} a := by
      intro a ha
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      -- Every `u ∈ V` reaches `B = bsccUnion P` in `P` (since `reachProb P B u = 1 > 0`).
      have hpreP : u.1 ∈ preStar P B :=
        (reachProb_pos_iff_mem_preStar P B u.1).mp (by rw [reachProb_bsccUnion]; exact zero_lt_one)
      obtain ⟨b, hbB, hreachP⟩ := (mem_preStar_iff P B u.1).mp hpreP
      obtain ⟨k, hk⟩ := (Kernel.reaches_def u.1 b).mp hreachP
      -- By induction on `k`, any path in `P` from `u ∉ B` to `B` yields a path in `M3` to `vb`.
      have hlift : ∀ (r : ℕ) (x : V) (hx : x ∉ B),
          (∃ y ∈ B, 0 < (mcKernel P ^ r) x {y}) → (mcKernel M3).Reaches (Sum.inl ⟨x, hx⟩) vb := by
        intro r
        induction r with
        | zero =>
          intro x hx ⟨y, hyB, hpos⟩
          rw [pow_zero, Kernel.one_def, Kernel.id_apply,
            Measure.dirac_apply' _ MeasurableSet.of_discrete] at hpos
          have hxy : x = y := by
            by_contra hne
            simp [Set.indicator_of_notMem (show x ∉ ({y} : Set V) by simpa using hne)] at hpos
          exact absurd (hxy ▸ hyB) hx
        | succ r ihr =>
          intro x hx ⟨y, hyB, hpos⟩
          have hstep_sum : (mcKernel P ^ (r + 1)) x {y} =
              ∑ z : V, P x z * (mcKernel P ^ r) z {y} := by
            rw [show r + 1 = 1 + r by omega, Kernel.pow_add_apply_singleton, tsum_fintype]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [pow_one, mcKernel_apply,
              PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
          rw [hstep_sum] at hpos
          have hexz : ∃ z : V, 0 < P x z * (mcKernel P ^ r) z {y} := by
            by_contra hall
            push Not at hall
            have h0 : ∑ z : V, P x z * (mcKernel P ^ r) z {y} = 0 :=
              Finset.sum_eq_zero fun z _ => le_antisymm (hall z) zero_le
            exact ne_of_gt hpos h0
          obtain ⟨z, hz⟩ := hexz
          have hp1 : 0 < transProb P x z :=
            (transProb_pos_iff P x z).mpr (fun h0 => by simp [h0] at hz)
          have hp2 : 0 < (mcKernel P ^ r) z {y} := by
            by_contra h0
            have heq0 : (mcKernel P ^ r) z {y} = 0 := le_antisymm (not_lt.mp h0) zero_le
            simp [heq0] at hz
          by_cases hzB : z ∈ B
          · have hM3pos : 0 < transProb M3 (Sum.inl ⟨x, hx⟩) vb := by
              simp only [M3, vb, transProb_mkMarkovChainReal, f3]
              refine mul_pos ?_ (sub_pos.mpr (hα1 0))
              rw [transProbSet_eq_sum]
              have hle : (if z ∈ B then transProb P x z else 0) ≤
                  ∑ w : V, if w ∈ B then transProb P x w else 0 :=
                Finset.single_le_sum (f := fun w : V => if w ∈ B then transProb P x w else 0)
                  (fun w _ => by split_ifs <;> [exact transProb_nonneg P x w; exact le_rfl])
                  (Finset.mem_univ z)
              simp only [hzB, ↓reduceIte] at hle
              exact lt_of_lt_of_le hp1 hle
            exact Kernel.reaches_of_pos ((transProb_pos_iff_kernel M3 _ _).mp hM3pos)
          · have hM3pos : 0 < transProb M3 (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨z, hzB⟩) := by
              simp only [M3, transProb_mkMarkovChainReal, f3]
              exact mul_pos hp1 (sub_pos.mpr (hα1 0))
            exact (Kernel.reaches_of_pos ((transProb_pos_iff_kernel M3 _ _).mp hM3pos)).trans
              (ihr z hzB ⟨y, hyB, hp2⟩)
      exact reachProb_pos_of_mem_preStar M3
        ((mem_preStar_iff M3 {vb} (Sum.inl u)).mpr ⟨vb, rfl, hlift k u.1 u.2 ⟨b, hbB, hk⟩⟩)
    -- Step 4a: Apply repaired Algorithm `DFV` (`dfv_reduce_frontier`) to `M3`.
    have hvbT : vb ∉ VT_fin := by simp [VT_fin, vb]
    have hvsT : vs ∉ VT_fin := by simp [VT_fin, vs]
    have hbs : vb ≠ vs := fun h => by have := Sum.inr.inj h; cases this
    have hpartW : ∀ w : W, w ∈ VT_fin ∨ w = vb ∨ w = vs := by
      rintro (u | (_ | _))
      · exact Or.inl (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    have hVT_ne : VT_fin.Nonempty :=
      ⟨Sum.inl ⟨v, hvB⟩, Finset.mem_image.mpr ⟨⟨v, hvB⟩, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨M3', v_f, hvf_T, hM3'_vb, hM3'_vs, hM3'_Tvs, hM3'_reach, hM3'_min, hM3'_nf,
        hM3'_fge, hM3'_le⟩ :=
      dfv_reduce_frontier VT_fin vb vs hvbT hvsT hbs hpartW hVT_ne M3
        hM3_vb hM3_vs hM3_Tvs hM3_reach hM3_min
    -- Step 4b: Final redirect on `v_f` so `M4(v_f, vb) = s₀` and `M4(v_f, VT_fin) = x₁`.
    have hbp : vb ≠ v_f := fun h => hvbT (h ▸ hvf_T)
    let c : ℝ := transProb M3' v_f vb - s₀
    have hc0 : 0 ≤ c := sub_nonneg.mpr hM3'_fge
    have hcle : c ≤ transProb M3' v_f vb := by dsimp only [c]; linarith
    let M4 := redirectEdgeMC M3' v_f vb v_f c hc0 hcle hbp
    let V_set : Finset W := VT_fin.erase v_f
    have hM4_le : reachProb M4 {vb} (Sum.inl ⟨v, hvB⟩) ≤ reachProb M3' {vb} (Sum.inl ⟨v, hvB⟩) :=
      non_increasing_reachability M3' v_f vb v_f c hc0 hcle hbp _
    -- Apply `lower_bound_sink_reachability` to `M4` on `V_set ⊎ {v_f, vs, vb}`.
    have hM4_vs : transProb M4 vs vs = 1 := by
      have hsf : vs ≠ v_f := fun h => hvsT (h ▸ hvf_T)
      rw [transProb_redirectEdgeMC]; simp [hsf, hM3'_vs]
    have hM4_Vvs : ∀ a ∈ V_set, transProb M4 a vs = α 0 := by
      intro a ha
      have hne : a ≠ v_f := (Finset.mem_erase.mp ha).1
      rw [transProb_redirectEdgeMC]; simp [hne, hM3'_Tvs a (Finset.mem_erase.mp ha).2]
    have hM4_Vvb : ∀ a ∈ V_set, transProb M4 a vb = 0 := by
      intro a ha
      have hne : a ≠ v_f := (Finset.mem_erase.mp ha).1
      rw [transProb_redirectEdgeMC]; simp [hne, hM3'_nf a (Finset.mem_erase.mp ha).2 hne]
    have hM4_Vreach : ∀ a ∈ V_set, 0 < reachProb M4 {vb} a := by
      intro a ha
      -- Same reachability in `M4` as in `M3'` because every edge `(u, w)` with `u ≠ v_f` or `w ≠
      -- vb`
      -- keeps positive probability, and `(v_f, vb)` still has probability `s₀ > 0`!
      have hre : ∀ u w : W, 0 < transProb M3' u w → 0 < transProb M4 u w := by
        intro u w huw
        rw [transProb_redirectEdgeMC]
        split_ifs with h1 h2 h3
        · dsimp only [c]; linarith
        · subst h1; subst h3; linarith
        · rw [← h1]; exact huw
        · exact huw
      have hre_path : ∀ u w : W, (mcKernel M3').Reaches u w → (mcKernel M4).Reaches u w := by
        intro u w hreach
        obtain ⟨k, hk⟩ := (Kernel.reaches_def u w).mp hreach
        clear hreach
        induction k generalizing u with
        | zero =>
          rw [pow_zero, Kernel.one_def, Kernel.id_apply,
            Measure.dirac_apply' _ MeasurableSet.of_discrete] at hk
          have huw : u = w := by
            by_contra hne
            simp [Set.indicator_of_notMem (show u ∉ ({w} : Set W) by simpa using hne)] at hk
          exact huw ▸ Kernel.Reaches.refl u
        | succ k ihk =>
          have hstep_sum : (mcKernel M3' ^ (k + 1)) u {w} =
              ∑ z : W, M3' u z * (mcKernel M3' ^ k) z {w} := by
            rw [show k + 1 = 1 + k by omega, Kernel.pow_add_apply_singleton, tsum_fintype]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [pow_one, mcKernel_apply,
              PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
          rw [hstep_sum] at hk
          have hexz : ∃ z : W, 0 < M3' u z * (mcKernel M3' ^ k) z {w} := by
            by_contra hall
            push Not at hall
            have h0 : ∑ z : W, M3' u z * (mcKernel M3' ^ k) z {w} = 0 :=
              Finset.sum_eq_zero fun z _ => le_antisymm (hall z) zero_le
            exact ne_of_gt hk h0
          obtain ⟨z, hz⟩ := hexz
          have hp1 : 0 < transProb M3' u z :=
            (transProb_pos_iff M3' u z).mpr (fun h0 => by simp [h0] at hz)
          have hp2 : 0 < (mcKernel M3' ^ k) z {w} := by
            by_contra h0
            have heq0 : (mcKernel M3' ^ k) z {w} = 0 := le_antisymm (not_lt.mp h0) zero_le
            simp [heq0] at hz
          exact (Kernel.reaches_of_pos ((transProb_pos_iff_kernel M4 u z).mp (hre u z hp1))).trans
            (ihk z hp2)
      have hpre := (reachProb_pos_iff_mem_preStar M3' {vb} a).mp
        (hM3'_reach a (Finset.mem_erase.mp ha).2)
      obtain ⟨t, ht, hr⟩ := (mem_preStar_iff M3' {vb} a).mp hpre
      exact reachProb_pos_of_mem_preStar M4 ((mem_preStar_iff M4 {vb} a).mpr ⟨t, ht,
        hre_path a t hr⟩)
    have hM4_Vmin : ∀ a ∈ V_set, ∀ b : W, b ∈ (V_set : Set W) ∪ {v_f} →
        0 < transProb M4 a b → s₀ ≤ transProb M4 a b := by
      intro a ha b hb hpos
      have hne : a ≠ v_f := (Finset.mem_erase.mp ha).1
      rw [transProb_redirectEdgeMC] at hpos ⊢
      simp only [hne, ↓reduceIte] at hpos ⊢
      have hbT : b ∈ VT_fin := by
        rcases hb with hbV | rfl
        · exact (Finset.mem_erase.mp hbV).2
        · exact hvf_T
      exact hM3'_min a (Finset.mem_erase.mp ha).2 b hbT hpos
    have hM4_vf_vb : transProb M4 v_f vb = s₀ := by
      rw [transProb_redirectEdgeMC]
      simp [c]
    have hM4_vf_vs : transProb M4 v_f vs = α 0 := by
      rw [transProb_redirectEdgeMC]
      have h1 : vs ≠ vb := hbs.symm
      have h2 : vs ≠ v_f := fun h => hvsT (h ▸ hvf_T)
      simp [h1, h2, hM3'_Tvs v_f hvf_T]
    have hM4_vf_stay : transProbSet M4 v_f ((V_set : Set W) ∪ {v_f}) = x₁ := by
      have hsum1 := sum_transProb_eq_one M4 v_f
      have hEq : transProbSet M4 v_f ((V_set : Set W) ∪ {v_f}) +
          transProb M4 v_f vb + transProb M4 v_f vs = ∑ w : W, transProb M4 v_f w := by
        rw [transProbSet_eq_sum]
        have hvb : transProb M4 v_f vb = ∑ w : W, if w = vb then transProb M4 v_f w else 0 := by
          simp
        have hvs : transProb M4 v_f vs = ∑ w : W, if w = vs then transProb M4 v_f w else 0 := by
          simp
        rw [hvb, hvs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rcases hpartW w with hwT | rfl | rfl
        · have hw1 : w ∈ (V_set : Set W) ∪ {v_f} := by
            by_cases h : w = v_f
            · exact Or.inr h
            · exact Or.inl (Finset.mem_erase.mpr ⟨h, hwT⟩)
          have hw2 : w ≠ vb := fun h => hvbT (h ▸ hwT)
          have hw3 : w ≠ vs := fun h => hvsT (h ▸ hwT)
          simp only [hw1, hw2, hw3, ↓reduceIte, add_zero]
        · have hw1 : vb ∉ (V_set : Set W) ∪ {v_f} := by
            rintro (h | h)
            · exact hvbT (Finset.mem_erase.mp h).2
            · exact hbp h
          simp only [hw1, hbs, ↓reduceIte, zero_add, add_zero]
        · have hw1 : vs ∉ (V_set : Set W) ∪ {v_f} := by
            rintro (h | h)
            · exact hvsT (Finset.mem_erase.mp h).2
            · exact hvsT (h ▸ hvf_T)
          simp only [hw1, hbs.symm, ↓reduceIte, zero_add]
      rw [hsum1, hM4_vf_vb, hM4_vf_vs] at hEq
      dsimp only [s₀, x₁] at hEq ⊢
      have hid : (1 - s) * (1 - α 0) + s * (1 - α 0) + α 0 = 1 := by ring
      linarith
    have hlb_M4 := lower_bound_sink_reachability M4 V_set v_f vs vb
      (Finset.notMem_erase v_f VT_fin)
      (fun h => hvsT (Finset.mem_erase.mp h).2)
      (fun h => hvbT (Finset.mem_erase.mp h).2)
      (fun h => hvsT (h ▸ hvf_T)) hbp.symm hbs.symm
      (fun w => by
        rcases hpartW w with hwT | rfl | rfl
        · by_cases h : w = v_f
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Finset.mem_erase.mpr ⟨h, hwT⟩)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl)))
      (le_of_lt (hα0 0)) hs₀0 hs₀1 hs₀0 hM4_vs hM4_Vvs hM4_Vvb hM4_Vreach hM4_Vmin
      hM4_vf_stay hM4_vf_vb (Sum.inl ⟨v, hvB⟩) (by
        by_cases h : Sum.inl ⟨v, hvB⟩ = v_f
        · exact Or.inr h
        · exact Or.inl (Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨⟨v, hvB⟩, Finset.mem_univ _,
          rfl⟩⟩))
    have hcard_le : V_set.card ≤ Fintype.card V - 1 := by
      have h1 : V_set.card = VT_fin.card - 1 := Finset.card_erase_of_mem hvf_T
      have h2 : VT_fin.card = Fintype.card VT_sub := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
      have h3 : Fintype.card VT_sub < Fintype.card V := by
        have : Nonempty V := ⟨v⟩
        obtain ⟨b₀, hb₀⟩ := bsccUnion_nonempty P
        have hlt : (Finset.univ.filter (fun u : V => u ∉ B)).card < (Finset.univ : Finset V).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
            fun h => by
            have := Finset.mem_filter.mp (h ▸ Finset.mem_univ b₀)
            exact this.2 hb₀⟩)
        simpa [VT_sub, Fintype.card_subtype] using hlt
      omega
    have hanti := sinkLowerBound_antitone_m hcard_le (le_of_lt (hα0 0)) hs₀0 hs₀1
      (k := x₁) hx₁1 (le_of_lt hs₀0)
    have hM3_v := hM3_le_Pt (Sum.inl ⟨v, hvB⟩)
    have h3'_v := hM3'_le (Sum.inl ⟨v, hvB⟩) (Finset.mem_image.mpr ⟨⟨v, hvB⟩, Finset.mem_univ _,
      rfl⟩)
    linarith

/-- **Lemma `lm:formal-crosspath` (main.tex:896–902)**:
For all pure memoryless strategies `(σ, γ)` and all `v ∈ V`,
`Pr̃^{v̄}_{σ,γ}(crossPath) ≥ ((1 - x_0) x_0^n) / ((1 - x_0) - (1 - x_0^n) x_1)`. -/
theorem formal_crosspath {V : Type*} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : StochasticArena V) (p : V → ℕ) (α : ℕ → ℝ)
    (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    (hδ1 : deltaMin G < 1) (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V) :
    crossPathBound (Fintype.card V) (deltaMin G) (α 0) ≤
      reachProb (gadgetMC G p α hα0 hα1 σ γ) (pBSCC (bsccUnion (inducedMC G σ γ))) (.bar v) :=
  formal_crosspath_of_le G p α hα0 hα1 hα_anti (deltaMin_pos G) hδ1 le_rfl σ γ v

end FormalCrossPath

end

end Papers.arxiv_2506_06223
