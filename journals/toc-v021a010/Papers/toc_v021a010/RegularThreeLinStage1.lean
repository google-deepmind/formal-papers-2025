module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.TowerTable.Family
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
public import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import CslibFrontier.Logics.Propositional.CSP.Occurrence

import Papers.toc_v021a010.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.PolyTime.CSP.Occurrence
import CslibFrontier.Computability.PolyTime.CSP.Vars
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring


/-!
# Section 3 (Part 1): Expander-Cycle Degree Reduction for 3-Lin

This module implements Stage 1 of the Theorem 3.1 reduction of Khot–Minzer–Safra (Theory of
Computing 2025, `toc-v021a010`): `eqGadget` (4-equation linear 3-Lin equality gadget) and
`expanderRegularize`, together with polynomial-time computability, size bounds, scope distinctness,
and the degree-`≤ 4` bound.

## Main definitions

* `Papers.«toc-v021a010».eqGadget`: 4-equation, 5-fresh-variable linear 3-Lin equality gadget.
* `Papers.«toc-v021a010».expanderRegularize`: degree-`≤ 4` expander-cycle regularization.

## Main results

* `Papers.«toc-v021a010».computableInPolyTime_expanderRegularize`.
* `Papers.«toc-v021a010».count_vars_expanderRegularize_le_four`.
* Auxiliary list/CSP helpers `Papers.«toc-v021a010».distinctVars_nodup` and
  `Papers.«toc-v021a010».mem_zipIdx_iff`.
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.Logic.PL Cslib.Complexity Cslib.RotationMap Turing.MultiTapeTM
open scoped BigOperators

/-! ### Stage 0: Four-equation linear 3-Lin equality gadget -/

/-- The 4-equation, 5-fresh-variable homogeneous 3-Lin equality gadget enforcing `x = y`:
`x + a₁ + a₂ = 0`, `y + b₁ + b₂ = 0`, `a₁ + b₁ + c = 0`, `a₂ + b₂ + c = 0`. -/
@[expose] def eqGadget (x y a₁ a₂ b₁ b₂ c : ℕ) : CSP Bool ℕ :=
  [⟨false, [x, a₁, a₂]⟩,
   ⟨false, [y, b₁, b₂]⟩,
   ⟨false, [a₁, b₁, c]⟩,
   ⟨false, [a₂, b₂, c]⟩]

/-- Explicit 4-equation list for `eqGadget`. -/
theorem eqGadget_eq (x y a₁ a₂ b₁ b₂ c : ℕ) :
    eqGadget x y a₁ a₂ b₁ b₂ c =
      [⟨false, [x, a₁, a₂]⟩, ⟨false, [y, b₁, b₂]⟩,
       ⟨false, [a₁, b₁, c]⟩, ⟨false, [a₂, b₂, c]⟩] :=
  rfl

@[simp]
theorem eqGadget_length (x y a₁ a₂ b₁ b₂ c : ℕ) :
    (eqGadget x y a₁ a₂ b₁ b₂ c).length = 4 := rfl

/-- When `σ x = σ y` and the five fresh variables are set to `(σ x, false, σ y, false, false)`,
all four equations of `eqGadget` are satisfied. -/
theorem eqGadget_countUnsat_eq_zero {x y a₁ a₂ b₁ b₂ c : ℕ} {σ : ℕ → Bool}
    (hxy : σ x = σ y) (ha₁ : σ a₁ = σ x) (ha₂ : σ a₂ = false)
    (hb₁ : σ b₁ = σ y) (hb₂ : σ b₂ = false) (hc : σ c = false) :
    (eqGadget x y a₁ a₂ b₁ b₂ c).countP (fun e => !Constraint.eval CSP.paritySem σ e) = 0 := by
  simp only [eqGadget, List.countP_cons, List.countP_nil, Constraint.eval, List.map_cons,
    List.map_nil, CSP.paritySem_three, ha₁, ha₂, hb₁, hb₂, hc, hxy]
  cases σ y <;> rfl

/-- Whenever `σ x ≠ σ y`, at least one of the four equations in `eqGadget` is unsatisfied. -/
theorem eqGadget_one_le_countUnsat_of_ne {x y a₁ a₂ b₁ b₂ c : ℕ} {σ : ℕ → Bool}
    (hne : σ x ≠ σ y) :
    1 ≤ (eqGadget x y a₁ a₂ b₁ b₂ c).countP (fun e => !Constraint.eval CSP.paritySem σ e) := by
  by_contra h0
  have hzero : (eqGadget x y a₁ a₂ b₁ b₂ c).countP
      (fun e => !Constraint.eval CSP.paritySem σ e) = 0 := by omega
  rw [List.countP_eq_zero] at hzero
  have e1 := hzero ⟨false, [x, a₁, a₂]⟩ (by simp [eqGadget])
  have e2 := hzero ⟨false, [y, b₁, b₂]⟩ (by simp [eqGadget])
  have e3 := hzero ⟨false, [a₁, b₁, c]⟩ (by simp [eqGadget])
  have e4 := hzero ⟨false, [a₂, b₂, c]⟩ (by simp [eqGadget])
  simp only [Bool.not_eq_true', Bool.not_eq_false, Constraint.eval, List.map_cons, List.map_nil,
    CSP.paritySem_three, beq_iff_eq] at e1 e2 e3 e4
  have hxor : ∀ vx vy va₁ va₂ vb₁ vb₂ vc : Bool,
      xor (xor vx va₁) va₂ = false → xor (xor vy vb₁) vb₂ = false →
      xor (xor va₁ vb₁) vc = false → xor (xor va₂ vb₂) vc = false → vx = vy := by
    decide
  exact hne (hxor _ _ _ _ _ _ _ e1 e2 e3 e4)

theorem eqGadget_vars (x y a₁ a₂ b₁ b₂ c : ℕ) :
    (eqGadget x y a₁ a₂ b₁ b₂ c).vars =
      [x, a₁, a₂, y, b₁, b₂, a₁, b₁, c, a₂, b₂, c] := by
  simp [eqGadget, CSP.vars]

theorem eqGadget_scopes {x y a₁ a₂ b₁ b₂ c : ℕ}
    (h1 : x ≠ a₁) (h2 : x ≠ a₂) (h3 : a₁ ≠ a₂)
    (h4 : y ≠ b₁) (h5 : y ≠ b₂) (h6 : b₁ ≠ b₂)
    (h7 : a₁ ≠ b₁) (h8 : a₁ ≠ c) (h9 : b₁ ≠ c)
    (h10 : a₂ ≠ b₂) (h11 : a₂ ≠ c) (h12 : b₂ ≠ c) :
    ∀ e ∈ eqGadget x y a₁ a₂ b₁ b₂ c, e.scope.length = 3 ∧ e.scope.Nodup := by
  intro e he
  simp only [eqGadget, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [*]

theorem eqGadget_inter_le_one {x y a₁ a₂ b₁ b₂ c : ℕ}
    (hxy : x ≠ y)
    (hx : x ≠ a₁ ∧ x ≠ a₂ ∧ x ≠ b₁ ∧ x ≠ b₂ ∧ x ≠ c)
    (hy : y ≠ a₁ ∧ y ≠ a₂ ∧ y ≠ b₁ ∧ y ≠ b₂ ∧ y ≠ c)
    (hf : [a₁, a₂, b₁, b₂, c].Nodup) :
    ∀ i j : Fin (eqGadget x y a₁ a₂ b₁ b₂ c).length, i ≠ j →
      (((eqGadget x y a₁ a₂ b₁ b₂ c).get i).scope.toFinset ∩
        ((eqGadget x y a₁ a₂ b₁ b₂ c).get j).scope.toFinset).card ≤ 1 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hf
  obtain ⟨⟨ha12, ha1b1, ha1b2, ha1c⟩, ⟨ha2b1, ha2b2, ha2c⟩, ⟨hb12, hb1c⟩, hb2c, -⟩ := hf
  obtain ⟨hxa1, hxa2, hxb1, hxb2, hxc⟩ := hx
  obtain ⟨hya1, hya2, hyb1, hyb2, hyc⟩ := hy
  intro i j hij
  have hsub (s t : Finset ℕ) (h : ∀ z ∈ s, z ∈ t → False) : (s ∩ t).card ≤ 1 := by
    have : s ∩ t = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun z hz =>
      h z (Finset.mem_inter.1 hz).1 (Finset.mem_inter.1 hz).2
    rw [this]; simp
  have hsub1 (s t : Finset ℕ) (w : ℕ) (h : ∀ z ∈ s, z ∈ t → z = w) : (s ∩ t).card ≤ 1 :=
    (Finset.card_le_card fun z hz => Finset.mem_singleton.2
      (h z (Finset.mem_inter.1 hz).1 (Finset.mem_inter.1 hz).2)).trans (by simp)
  have hscope (k : Fin (eqGadget x y a₁ a₂ b₁ b₂ c).length) :
      ((eqGadget x y a₁ a₂ b₁ b₂ c).get k).scope =
        match k.1 with
        | 0 => [x, a₁, a₂]
        | 1 => [y, b₁, b₂]
        | 2 => [a₁, b₁, c]
        | _ => [a₂, b₂, c] := by
    fin_cases k <;> rfl
  rw [hscope i, hscope j]
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  have hne : i ≠ j := fun h => hij (Fin.ext h)
  change i < 4 at hi; change j < 4 at hj
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hne
  | 0, 1 | 1, 0 =>
    apply hsub; intro z hz1 hz2
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;>
      first | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
  | 0, 2 | 2, 0 =>
    apply hsub1 _ _ a₁; intro z hz1 hz2
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;>
      first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
  | 0, 3 | 3, 0 =>
    apply hsub1 _ _ a₂; intro z hz1 hz2
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;>
      first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
  | 1, 2 | 2, 1 =>
    apply hsub1 _ _ b₁; intro z hz1 hz2
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;>
      first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
  | 1, 3 | 3, 1 =>
    apply hsub1 _ _ b₂; intro z hz1 hz2
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;>
      first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
  | 2, 3 | 3, 2 =>
    apply hsub1 _ _ c; intro z hz1 hz2
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;>
      first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
  | _ + 4, _ => exact absurd hi (Nat.not_lt.2 (Nat.le_add_left 4 _))
  | _, _ + 4 => exact absurd hj (Nat.not_lt.2 (Nat.le_add_left 4 _))

/-! ### Stage 1: Expander-cycle regularization (bounded degree `≤ 4`, intersection `≤ 1`) -/

/-- Edge-label type of `Cslib.RotationMap.arithmeticExpander`. -/
abbrev ExpLabel : Type := AffinePlaneFamilyLabel (ZMod 257) 257

/-- The constant degree `D = 2 * 257 ^ 12` of `arithmeticExpander`. -/
def expDegree : ℕ := 2 * 257 ^ 12

private def halfLabelEquiv :
    Fin (257 ^ 8) × ((ZMod 257 × ZMod 257) × (ZMod 257 × ZMod 257)) ≃ Fin (257 ^ 12) :=
  let eZ : ZMod 257 ≃ Fin 257 := (ZMod.finEquiv 257).toEquiv.symm
  let e2 : ZMod 257 × ZMod 257 ≃ Fin (257 * 257) := (eZ.prodCongr eZ).trans finProdFinEquiv
  let e4 : (ZMod 257 × ZMod 257) × (ZMod 257 × ZMod 257) ≃ Fin ((257 * 257) * (257 * 257)) :=
    (e2.prodCongr e2).trans finProdFinEquiv
  (((Equiv.refl _).prodCongr e4).trans finProdFinEquiv).trans
    (finCongr (show 257 ^ 8 * (257 * 257 * (257 * 257)) = 257 ^ 12 from by
      have h (q : ℕ) : q ^ 8 * (q * q * (q * q)) = q ^ 12 := by ring
      exact h 257))

/-- Explicit bijection `ExpLabel ≃ Fin expDegree` avoiding `Fintype` enumeration. -/
def expLabelEquiv : ExpLabel ≃ Fin expDegree :=
  ((halfLabelEquiv.sumCongr halfLabelEquiv).trans finSumFinEquiv).trans
    (finCongr (show 257 ^ 12 + 257 ^ 12 = expDegree from by
      unfold expDegree
      have h (m : ℕ) : m + m = 2 * m := by ring
      exact h (257 ^ 12)))

/-- Complete duplicate-free enumeration of the finite constant set `ExpLabel`. -/
def expLabels : List ExpLabel :=
  (List.finRange expDegree).map expLabelEquiv.symm

theorem expLabels_nodup : expLabels.Nodup := by
  rw [expLabels]
  exact (List.nodup_finRange _).map expLabelEquiv.symm.injective

theorem mem_expLabels (d : ExpLabel) : d ∈ expLabels := by
  rw [expLabels]
  exact List.mem_map.2 ⟨expLabelEquiv d, List.mem_finRange _, expLabelEquiv.symm_apply_apply d⟩

theorem expLabels_length : expLabels.length = expDegree := by
  rw [expLabels, List.length_map, List.length_finRange]

theorem card_expLabel_eq_expDegree : Fintype.card ExpLabel = expDegree := by
  rw [Fintype.card_congr expLabelEquiv, Fintype.card_fin]

theorem two_le_expDegree : 2 ≤ expDegree := by
  unfold expDegree
  have h1 : 1 ≤ 257 ^ 12 := Nat.one_le_pow 12 257 (by decide)
  omega

/-- Index of an expander label `d ∈ expLabels` in `0, ..., expDegree - 1`. -/
def expLabelIdx (d : ExpLabel) : ℕ :=
  (expLabelEquiv d).1

theorem expLabelIdx_lt (d : ExpLabel) : expLabelIdx d < expDegree :=
  (expLabelEquiv d).2

theorem expLabelIdx_injective : Function.Injective expLabelIdx := fun _ _ h =>
  expLabelEquiv.injective (Fin.ext h)

theorem expLabelIdx_symm (i : Fin expDegree) :
    expLabelIdx (expLabelEquiv.symm i) = i.1 := by
  simp [expLabelIdx]

/-- Variable encoding for Stage 1: occurrence-cycle vertex `(v, u, t)`. -/
@[expose] def occVar (v u t : ℕ) : ℕ :=
  Nat.pair 0 (Nat.pair v (Nat.pair u t))

/-- Encoding formula for `occVar`. -/
theorem occVar_eq (v u t : ℕ) : occVar v u t = Nat.pair 0 (Nat.pair v (Nat.pair u t)) := rfl

/-- Variable encoding for Stage 1: cycle equality-gadget fresh variable `(v, u, t, slot)`. -/
@[expose] def cycVar (v u t slot : ℕ) : ℕ :=
  Nat.pair 1 (Nat.pair v (Nat.pair u (Nat.pair t slot)))

/-- Encoding formula for `cycVar`. -/
theorem cycVar_eq (v u t slot : ℕ) :
    cycVar v u t slot = Nat.pair 1 (Nat.pair v (Nat.pair u (Nat.pair t slot))) := rfl

/-- Variable encoding for Stage 1: expander equality-gadget fresh variable `(v, u, t, slot)`. -/
@[expose] def expVar (v u t slot : ℕ) : ℕ :=
  Nat.pair 2 (Nat.pair v (Nat.pair u (Nat.pair t slot)))

/-- Encoding formula for `expVar`. -/
theorem expVar_eq (v u t slot : ℕ) :
    expVar v u t slot = Nat.pair 2 (Nat.pair v (Nat.pair u (Nat.pair t slot))) := rfl

theorem occVar_inj {v₁ u₁ t₁ v₂ u₂ t₂ : ℕ}
    (h : occVar v₁ u₁ t₁ = occVar v₂ u₂ t₂) : v₁ = v₂ ∧ u₁ = u₂ ∧ t₁ = t₂ := by
  have h1 := (Nat.pair_eq_pair.1 h).2
  have h2 := Nat.pair_eq_pair.1 h1
  have h3 := Nat.pair_eq_pair.1 h2.2
  exact ⟨h2.1, h3.1, h3.2⟩

theorem cycVar_inj {v₁ u₁ t₁ s₁ v₂ u₂ t₂ s₂ : ℕ}
    (h : cycVar v₁ u₁ t₁ s₁ = cycVar v₂ u₂ t₂ s₂) :
    v₁ = v₂ ∧ u₁ = u₂ ∧ t₁ = t₂ ∧ s₁ = s₂ := by
  have h1 := (Nat.pair_eq_pair.1 h).2
  have h2 := Nat.pair_eq_pair.1 h1
  have h3 := Nat.pair_eq_pair.1 h2.2
  have h4 := Nat.pair_eq_pair.1 h3.2
  exact ⟨h2.1, h3.1, h4.1, h4.2⟩

theorem expVar_inj {v₁ u₁ t₁ s₁ v₂ u₂ t₂ s₂ : ℕ}
    (h : expVar v₁ u₁ t₁ s₁ = expVar v₂ u₂ t₂ s₂) :
    v₁ = v₂ ∧ u₁ = u₂ ∧ t₁ = t₂ ∧ s₁ = s₂ := by
  have h1 := (Nat.pair_eq_pair.1 h).2
  have h2 := Nat.pair_eq_pair.1 h1
  have h3 := Nat.pair_eq_pair.1 h2.2
  have h4 := Nat.pair_eq_pair.1 h3.2
  exact ⟨h2.1, h3.1, h4.1, h4.2⟩

theorem occVar_ne_cycVar (v u t v' u' t' s : ℕ) :
    occVar v u t ≠ cycVar v' u' t' s := fun h => by
  have := (Nat.pair_eq_pair.1 h).1; omega

theorem occVar_ne_expVar (v u t v' u' t' s : ℕ) :
    occVar v u t ≠ expVar v' u' t' s := fun h => by
  have := (Nat.pair_eq_pair.1 h).1; omega

theorem cycVar_ne_expVar (v u t s v' u' t' s' : ℕ) :
    cycVar v u t s ≠ expVar v' u' t' s' := fun h => by
  have := (Nat.pair_eq_pair.1 h).1; omega

/-- Ordered occurrences of variable `v` in `F`. -/
@[expose] def varOccs (F : CSP Bool ℕ) (v : ℕ) : List (ℕ × ℕ × ℕ) :=
  F.occurrences.filter fun o => o.2.2 == v

/-- Index of occurrence `(i, j, v)` within `varOccs F v`. -/
@[expose] def occIndex (F : CSP Bool ℕ) (i j v : ℕ) : ℕ :=
  (varOccs F v).idxOf (i, j, v)

theorem varOccs_length (F : CSP Bool ℕ) (v : ℕ) :
    (varOccs F v).length = F.vars.count v := by
  rw [varOccs, ← CSP.map_occurrences F, List.count_eq_countP, List.countP_map,
    ← List.countP_eq_length_filter]
  rfl

theorem varOccs_nodup (F : CSP Bool ℕ) (v : ℕ) : (varOccs F v).Nodup :=
  (CSP.occurrences_nodup F).filter _

/-- Part A of Stage 1: relabeled original equations using `(v, occIndex, 0)`. -/
@[expose] def stage1Orig (F : CSP Bool ℕ) : CSP Bool ℕ :=
  F.zipIdx.map fun p =>
    ⟨p.1.rel, p.1.scope.zipIdx.map fun q => occVar q.1 (occIndex F p.2 q.2 q.1) 0⟩

/-- Explicit list-map formula for `stage1Orig`. -/
theorem stage1Orig_eq (F : CSP Bool ℕ) :
    stage1Orig F = F.zipIdx.map fun p =>
      ⟨p.1.rel, p.1.scope.zipIdx.map fun q => occVar q.1 (occIndex F p.2 q.2 q.1) 0⟩ := rfl

/-- Part B of Stage 1: `D`-cycle equality gadgets for every `(v, u)` occurrence. -/
@[expose] noncomputable def stage1Cycles (F : CSP Bool ℕ) : CSP Bool ℕ :=
  F.distinctVars.flatMap fun v =>
    (List.range (varOccs F v).length).flatMap fun u =>
      expLabels.flatMap fun d =>
        let t := expLabelIdx d
        let t' := (t + 1) % expDegree
        eqGadget (occVar v u t) (occVar v u t')
          (cycVar v u t 0) (cycVar v u t 1) (cycVar v u t 2)
          (cycVar v u t 3) (cycVar v u t 4)

/-- Explicit `flatMap` formula for `stage1Cycles`. -/
theorem stage1Cycles_eq (F : CSP Bool ℕ) :
    stage1Cycles F = F.distinctVars.flatMap fun v =>
      (List.range (varOccs F v).length).flatMap fun u =>
        expLabels.flatMap fun d =>
          let t := expLabelIdx d
          let t' := (t + 1) % expDegree
          eqGadget (occVar v u t) (occVar v u t')
            (cycVar v u t 0) (cycVar v u t 1) (cycVar v u t 2)
            (cycVar v u t 3) (cycVar v u t 4) := rfl

/-- Part C of Stage 1: `arithmeticExpander` dart equality gadgets (one per unordered non-loop
dart pair). -/
@[expose] noncomputable def stage1Expanders (F : CSP Bool ℕ) : CSP Bool ℕ :=
  F.distinctVars.flatMap fun v =>
    let dv := (varOccs F v).length
    (List.range dv).flatMap fun u =>
      expLabels.flatMap fun d =>
        let t := expLabelIdx d
        let res := arithmeticExpanderRotate (dv, u, d)
        let u' := res.1
        let t' := expLabelIdx res.2
        if decide (u < u' ∨ (u = u' ∧ t < t')) then
          eqGadget (occVar v u t) (occVar v u' t')
            (expVar v u t 0) (expVar v u t 1) (expVar v u t 2)
            (expVar v u t 3) (expVar v u t 4)
        else []

/-- Explicit `flatMap` formula for `stage1Expanders`. -/
theorem stage1Expanders_eq (F : CSP Bool ℕ) :
    stage1Expanders F = F.distinctVars.flatMap fun v =>
      let dv := (varOccs F v).length
      (List.range dv).flatMap fun u =>
        expLabels.flatMap fun d =>
          let t := expLabelIdx d
          let res := arithmeticExpanderRotate (dv, u, d)
          let u' := res.1
          let t' := expLabelIdx res.2
          if decide (u < u' ∨ (u = u' ∧ t < t')) then
            eqGadget (occVar v u t) (occVar v u' t')
              (expVar v u t 0) (expVar v u t 1) (expVar v u t 2)
              (expVar v u t 3) (expVar v u t 4)
          else [] := rfl

/-- Stage 1 composite reduction: original equations + `D`-cycles + expander gadgets. -/
@[expose] noncomputable def expanderRegularize (F : CSP Bool ℕ) : CSP Bool ℕ :=
  stage1Orig F ++ stage1Cycles F ++ stage1Expanders F

/-- Decomposition of `expanderRegularize` into its three parts. -/
theorem expanderRegularize_eq (F : CSP Bool ℕ) :
    expanderRegularize F = stage1Orig F ++ stage1Cycles F ++ stage1Expanders F := rfl

/-! #### Stage 1 polynomial-time computability -/

private theorem polytime_occVar :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => occVar p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encNat := by
  unfold occVar
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2)
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) :=
    ComputableInPolyTime.snd encNat (encPair encNat encNat)
  have hp1 := ComputableInPolyTime.binary_pair.comp
    (((ComputableInPolyTime.fst encNat encNat).comp h2).prod
      ((ComputableInPolyTime.snd encNat encNat).comp h2))
  have hp2 := ComputableInPolyTime.binary_pair.comp
    ((ComputableInPolyTime.fst encNat (encPair encNat encNat)).prod hp1)
  exact ComputableInPolyTime.binary_pair.comp ((ComputableInPolyTime.const 0).prod hp2)

private theorem polytime_cycVar (t slot : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => cycVar p.1 p.2 t slot)
      (encPair encNat encNat) encNat := by
  unfold cycVar
  have hts : ComputableInPolyTime (fun _ : ℕ × ℕ => Nat.pair t slot)
      (encPair encNat encNat) encNat := ComputableInPolyTime.const _
  have hu := ComputableInPolyTime.binary_pair.comp
    ((ComputableInPolyTime.snd encNat encNat).prod hts)
  have hv := ComputableInPolyTime.binary_pair.comp
    ((ComputableInPolyTime.fst encNat encNat).prod hu)
  exact ComputableInPolyTime.binary_pair.comp ((ComputableInPolyTime.const 1).prod hv)

private theorem polytime_expVar (t slot : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => expVar p.1 p.2 t slot)
      (encPair encNat encNat) encNat := by
  unfold expVar
  have hts : ComputableInPolyTime (fun _ : ℕ × ℕ => Nat.pair t slot)
      (encPair encNat encNat) encNat := ComputableInPolyTime.const _
  have hu := ComputableInPolyTime.binary_pair.comp
    ((ComputableInPolyTime.snd encNat encNat).prod hts)
  have hv := ComputableInPolyTime.binary_pair.comp
    ((ComputableInPolyTime.fst encNat encNat).prod hu)
  exact ComputableInPolyTime.binary_pair.comp ((ComputableInPolyTime.const 2).prod hv)

theorem polytime_mkConstraint {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → Bool} {x y z : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encBool)
    (hx : ComputableInPolyTime x encIn encNat)
    (hy : ComputableInPolyTime y encIn encNat)
    (hz : ComputableInPolyTime z encIn encNat) :
    ComputableInPolyTime (fun a => (⟨r a, [x a, y a, z a]⟩ : Constraint Bool ℕ))
      encIn (encConstraint encBool encNat) := by
  have hcons := ComputableInPolyTime.cons encNat
  have h3 : ComputableInPolyTime (fun a => [z a]) encIn (encList encNat) :=
    hcons.comp (hz.prod (ComputableInPolyTime.const []))
  have h2 : ComputableInPolyTime (fun a => [y a, z a]) encIn (encList encNat) :=
    hcons.comp (hy.prod h3)
  have h1 : ComputableInPolyTime (fun a => [x a, y a, z a]) encIn (encList encNat) :=
    hcons.comp (hx.prod h2)
  exact encConstraint_mk_polyTime hr h1

private theorem polytime_eqGadget {γ : Type} {encIn : γ ↪ List Bool}
    {x y a₁ a₂ b₁ b₂ c : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encNat)
    (hy : ComputableInPolyTime y encIn encNat)
    (ha₁ : ComputableInPolyTime a₁ encIn encNat)
    (ha₂ : ComputableInPolyTime a₂ encIn encNat)
    (hb₁ : ComputableInPolyTime b₁ encIn encNat)
    (hb₂ : ComputableInPolyTime b₂ encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun w => eqGadget (x w) (y w) (a₁ w) (a₂ w) (b₁ w) (b₂ w) (c w))
      encIn (encCSP encBool encNat) := by
  unfold eqGadget
  have h1 := polytime_mkConstraint (ComputableInPolyTime.const false) hx ha₁ ha₂
  have h2 := polytime_mkConstraint (ComputableInPolyTime.const false) hy hb₁ hb₂
  have h3 := polytime_mkConstraint (ComputableInPolyTime.const false) ha₁ hb₁ hc
  have h4 := polytime_mkConstraint (ComputableInPolyTime.const false) ha₂ hb₂ hc
  have hcons := ComputableInPolyTime.cons (encConstraint encBool encNat)
  exact hcons.comp (h1.prod (hcons.comp (h2.prod (hcons.comp (h3.prod
    (hcons.comp (h4.prod (ComputableInPolyTime.const []))))))))

private theorem polytime_varOccs :
    ComputableInPolyTime (fun p : CSP Bool ℕ × ℕ => varOccs p.1 p.2)
      (encPair (encCSP encBool encNat) encNat)
      (encList (CSP.encOccurrenceRecord encNat)) := by
  unfold varOccs
  have hoccs := (CSP.computableInPolyTime_occurrences encBool encNat).comp
    (ComputableInPolyTime.fst (encCSP encBool encNat) encNat)
  refine ComputableInPolyTime.filterWithInput hoccs ?_
  let encL := encPair (encCSP encBool encNat) encNat
  have h1 : ComputableInPolyTime
      (fun q : (CSP Bool ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.2)
      (encPair encL (CSP.encOccurrenceRecord encNat)) encNat := by
    unfold CSP.encOccurrenceRecord
    exact (ComputableInPolyTime.snd encUnary encNat).comp
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encNat)).comp
        (ComputableInPolyTime.snd encL (encPair encUnary (encPair encUnary encNat))))
  have h2 : ComputableInPolyTime
      (fun q : (CSP Bool ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.1.2)
      (encPair encL (CSP.encOccurrenceRecord encNat)) encNat :=
    (ComputableInPolyTime.snd (encCSP encBool encNat) encNat).comp
      (ComputableInPolyTime.fst encL (CSP.encOccurrenceRecord encNat))
  exact ComputableInPolyTime.beq h1 h2

private theorem polytime_stage1Orig_inner {γ : Type} {encIn : γ ↪ List Bool}
    {F : γ → CSP Bool ℕ} {i j v : γ → ℕ}
    (hF : ComputableInPolyTime F encIn (encCSP encBool encNat))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun r => occVar (v r) (occIndex (F r) (i r) (j r) (v r)) 0)
      encIn encNat := by
  have hvo : ComputableInPolyTime (fun r => varOccs (F r) (v r))
      encIn (encList (CSP.encOccurrenceRecord encNat)) :=
    (polytime_varOccs.comp (hF.prod hv)).of_enc_eq fun _ => congrArg _ rfl
  have hrec : ComputableInPolyTime (fun r => (i r, j r, v r))
      encIn (CSP.encOccurrenceRecord encNat) := by
    unfold CSP.encOccurrenceRecord; exact hi.prod (hj.prod hv)
  have hidxU : ComputableInPolyTime (fun r => (varOccs (F r) (v r)).idxOf (i r, j r, v r))
      encIn encUnary := ComputableInPolyTime.idxOfWithInput hvo hrec
  have hidx : ComputableInPolyTime (fun r => occIndex (F r) (i r) (j r) (v r)) encIn encNat :=
    (ComputableInPolyTime.unary_to_binary.comp hidxU).of_enc_eq fun _ => congrArg encNat rfl
  have h0 : ComputableInPolyTime (fun _ : γ => (0 : ℕ)) encIn encNat :=
    ComputableInPolyTime.const 0
  exact (polytime_occVar.comp (hv.prod (hidx.prod h0))).of_enc_eq fun _ => congrArg encNat rfl

private theorem polytime_stage1Orig :
    ComputableInPolyTime stage1Orig (encCSP encBool encNat) (encCSP encBool encNat) := by
  unfold stage1Orig
  have hzip : ComputableInPolyTime (fun F : CSP Bool ℕ => F.zipIdx)
      (encCSP encBool encNat) (encList (encPair (encConstraint encBool encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encConstraint encBool encNat)).comp ComputableInPolyTime.id'
  refine ComputableInPolyTime.mapWithInput hzip ?_
  let encP := encPair (encCSP encBool encNat) (encPair (encConstraint encBool encNat) encUnary)
  have hcon : ComputableInPolyTime
      (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) => p.2.1)
      encP (encConstraint encBool encNat) :=
    (ComputableInPolyTime.fst (encConstraint encBool encNat) encUnary).comp
      (ComputableInPolyTime.snd (encCSP encBool encNat)
        (encPair (encConstraint encBool encNat) encUnary))
  have hrel : ComputableInPolyTime
      (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) => p.2.1.rel)
      encP encBool := encConstraint_rel_polyTime hcon
  have hscopeZip : ComputableInPolyTime
      (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) => p.2.1.scope.zipIdx)
      encP (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp (encConstraint_scope_polyTime hcon)
  have hnewScope : ComputableInPolyTime
      (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) =>
        p.2.1.scope.zipIdx.map fun q => occVar q.1 (occIndex p.1 p.2.2 q.2 q.1) 0)
      encP (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hscopeZip ?_
    have h1 := ComputableInPolyTime.fst encP (encPair encNat encUnary)
    have h2 := ComputableInPolyTime.snd encP (encPair encNat encUnary)
    exact polytime_stage1Orig_inner
      ((ComputableInPolyTime.fst (encCSP encBool encNat)
        (encPair (encConstraint encBool encNat) encUnary)).comp h1)
      ((ComputableInPolyTime.snd (encConstraint encBool encNat) encUnary).comp
        ((ComputableInPolyTime.snd (encCSP encBool encNat)
          (encPair (encConstraint encBool encNat) encUnary)).comp h1))
      ((ComputableInPolyTime.snd encNat encUnary).comp h2)
      ((ComputableInPolyTime.fst encNat encUnary).comp h2)
  exact encConstraint_mk_polyTime hrel hnewScope

private theorem polytime_stage1Cycles_inner {γ : Type} {encIn : γ ↪ List Bool}
    {v u : γ → ℕ}
    (hv : ComputableInPolyTime v encIn encNat)
    (hu : ComputableInPolyTime u encIn encNat) (t t' : ℕ) :
    ComputableInPolyTime
      (fun q => eqGadget (occVar (v q) (u q) t) (occVar (v q) (u q) t')
        (cycVar (v q) (u q) t 0) (cycVar (v q) (u q) t 1) (cycVar (v q) (u q) t 2)
        (cycVar (v q) (u q) t 3) (cycVar (v q) (u q) t 4))
      encIn (encCSP encBool encNat) := by
  have ht : ComputableInPolyTime (fun _ : γ => t) encIn encNat := ComputableInPolyTime.const t
  have ht' : ComputableInPolyTime (fun _ : γ => t') encIn encNat := ComputableInPolyTime.const t'
  have h1 : ComputableInPolyTime (fun q => occVar (v q) (u q) t) encIn encNat :=
    (polytime_occVar.comp (hv.prod (hu.prod ht))).of_enc_eq fun _ => congrArg encNat rfl
  have h2 : ComputableInPolyTime (fun q => occVar (v q) (u q) t') encIn encNat :=
    (polytime_occVar.comp (hv.prod (hu.prod ht'))).of_enc_eq fun _ => congrArg encNat rfl
  have hc (s : ℕ) : ComputableInPolyTime (fun q => cycVar (v q) (u q) t s) encIn encNat :=
    ((polytime_cycVar t s).comp (hv.prod hu)).of_enc_eq fun _ => congrArg encNat rfl
  exact polytime_eqGadget h1 h2 (hc 0) (hc 1) (hc 2) (hc 3) (hc 4)

private theorem polytime_stage1Cycles :
    ComputableInPolyTime stage1Cycles (encCSP encBool encNat) (encCSP encBool encNat) := by
  unfold stage1Cycles
  refine ComputableInPolyTime.flatMapWithInput
    (CSP.computableInPolyTime_distinctVars encBool encNat) ?_
  have hrange : ComputableInPolyTime
      (fun p : CSP Bool ℕ × ℕ => List.range (varOccs p.1 p.2).length)
      (encPair (encCSP encBool encNat) encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list (CSP.encOccurrenceRecord encNat)).comp polytime_varOccs)
  refine ComputableInPolyTime.flatMapWithInput hrange ?_
  refine ComputableInPolyTime.flatMapConst expLabels fun d _ => ?_
  have hv : ComputableInPolyTime (fun q : (CSP Bool ℕ × ℕ) × ℕ => q.1.2)
      (encPair (encPair (encCSP encBool encNat) encNat) encUnary) encNat :=
    (ComputableInPolyTime.snd (encCSP encBool encNat) encNat).comp
      (ComputableInPolyTime.fst (encPair (encCSP encBool encNat) encNat) encUnary)
  have hu : ComputableInPolyTime (fun q : (CSP Bool ℕ × ℕ) × ℕ => q.2)
      (encPair (encPair (encCSP encBool encNat) encNat) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd (encPair (encCSP encBool encNat) encNat) encUnary)
  exact polytime_stage1Cycles_inner hv hu (expLabelIdx d) ((expLabelIdx d + 1) % expDegree)

private theorem polytime_stage1Expanders_inner {γ : Type} {encIn : γ ↪ List Bool}
    {dv v u : γ → ℕ}
    (hdv : ComputableInPolyTime dv encIn encUnary)
    (hv : ComputableInPolyTime v encIn encNat)
    (huU : ComputableInPolyTime u encIn encUnary) (d : ExpLabel) :
    ComputableInPolyTime
      (fun q =>
        let t := expLabelIdx d
        let res := arithmeticExpanderRotate (dv q, u q, d)
        let u' := res.1
        let t' := expLabelIdx res.2
        if decide (u q < u' ∨ (u q = u' ∧ t < t')) then
          eqGadget (occVar (v q) (u q) t) (occVar (v q) u' t')
            (expVar (v q) (u q) t 0) (expVar (v q) (u q) t 1) (expVar (v q) (u q) t 2)
            (expVar (v q) (u q) t 3) (expVar (v q) (u q) t 4)
        else [])
      encIn (encCSP encBool encNat) := by
  let encLab := encFinite ExpLabel
  have hu : ComputableInPolyTime u encIn encNat := ComputableInPolyTime.unary_to_binary.comp huU
  have hrot : ComputableInPolyTime (fun q => arithmeticExpanderRotate (dv q, u q, d))
      encIn (encPair encUnary encLab) :=
    (polytime_arithmeticExpanderRotate encLab).comp
      (hdv.prod (huU.prod (ComputableInPolyTime.const d)))
  have hu' : ComputableInPolyTime (fun q => (arithmeticExpanderRotate (dv q, u q, d)).1)
      encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.fst encUnary encLab).comp hrot)
  have ht' : ComputableInPolyTime
      (fun q => expLabelIdx (arithmeticExpanderRotate (dv q, u q, d)).2) encIn encNat :=
    (ComputableInPolyTime.of_finite (encIn := encLab) (encOut := encNat) expLabelIdx).comp
      ((ComputableInPolyTime.snd encUnary encLab).comp hrot)
  have ht : ComputableInPolyTime (fun _ : γ => expLabelIdx d) encIn encNat :=
    ComputableInPolyTime.const _
  have hcond : ComputableInPolyTime
      (fun q => decide (u q < (arithmeticExpanderRotate (dv q, u q, d)).1 ∨
        (u q = (arithmeticExpanderRotate (dv q, u q, d)).1 ∧
          expLabelIdx d < expLabelIdx (arithmeticExpanderRotate (dv q, u q, d)).2)))
      encIn encBool := by
    have hcomb := ComputableInPolyTime.bool_or.comp
      ((ComputableInPolyTime.binary_lt' hu hu').prod
        (ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.beq hu hu').prod (ComputableInPolyTime.binary_lt' ht ht'))))
    exact hcomb.of_enc_eq fun q => congrArg encBool <| Bool.eq_iff_iff.2 <| by
      simp only [Function.comp_apply, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq]
  have hgad := polytime_eqGadget
    (polytime_occVar.comp (hv.prod (hu.prod ht)))
    (polytime_occVar.comp (hv.prod (hu'.prod ht')))
    ((polytime_expVar (expLabelIdx d) 0).comp (hv.prod hu))
    ((polytime_expVar (expLabelIdx d) 1).comp (hv.prod hu))
    ((polytime_expVar (expLabelIdx d) 2).comp (hv.prod hu))
    ((polytime_expVar (expLabelIdx d) 3).comp (hv.prod hu))
    ((polytime_expVar (expLabelIdx d) 4).comp (hv.prod hu))
  exact ComputableInPolyTime.ite hcond hgad (ComputableInPolyTime.const [])

private theorem polytime_stage1Expanders :
    ComputableInPolyTime stage1Expanders (encCSP encBool encNat) (encCSP encBool encNat) := by
  unfold stage1Expanders
  refine ComputableInPolyTime.flatMapWithInput
    (CSP.computableInPolyTime_distinctVars encBool encNat) ?_
  have hlen : ComputableInPolyTime
      (fun p : CSP Bool ℕ × ℕ => (varOccs p.1 p.2).length)
      (encPair (encCSP encBool encNat) encNat) encUnary :=
    (ComputableInPolyTime.length_list (CSP.encOccurrenceRecord encNat)).comp polytime_varOccs
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hlen) ?_
  refine ComputableInPolyTime.flatMapConst expLabels fun d _ => ?_
  let encQ := encPair (encPair (encCSP encBool encNat) encNat) encUnary
  have hdv : ComputableInPolyTime
      (fun q : (CSP Bool ℕ × ℕ) × ℕ => (varOccs q.1.1 q.1.2).length) encQ encUnary :=
    hlen.comp (ComputableInPolyTime.fst _ _)
  have hv : ComputableInPolyTime (fun q : (CSP Bool ℕ × ℕ) × ℕ => q.1.2) encQ encNat :=
    (ComputableInPolyTime.snd (encCSP encBool encNat) encNat).comp
      (ComputableInPolyTime.fst (encPair (encCSP encBool encNat) encNat) encUnary)
  have huU : ComputableInPolyTime (fun q : (CSP Bool ℕ × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  exact polytime_stage1Expanders_inner hdv hv huU d

/-- `expanderRegularize` is computable in polynomial time. -/
theorem computableInPolyTime_expanderRegularize :
    ComputableInPolyTime expanderRegularize (encCSP encBool encNat) (encCSP encBool encNat) := by
  unfold expanderRegularize
  exact (ComputableInPolyTime.listAppend _).comp
    (((ComputableInPolyTime.listAppend _).comp
      (polytime_stage1Orig.prod polytime_stage1Cycles)).prod polytime_stage1Expanders)

/-! #### Stage 1 structural properties (length, scopes, degree `≤ 4`, intersection `≤ 1`) -/

theorem length_stage1Orig (F : CSP Bool ℕ) : (stage1Orig F).length = F.length := by
  simp [stage1Orig]

/-- `F.distinctVars` has no duplicate entries. -/
theorem distinctVars_nodup (F : CSP Bool ℕ) : F.distinctVars.Nodup :=
  F.distinctVars_varCNF ▸ F.varCNF.nodup_distinctVars

private theorem list_map_sum_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

/-- `l.zipIdx` has no duplicate entries. -/
theorem nodup_zipIdx {α : Type*} (l : List α) : l.zipIdx.Nodup := by
  have hge : ∀ (l : List α) (n : ℕ) (x : α) (i : ℕ), (x, i) ∈ l.zipIdx n → n ≤ i := by
    intro l; induction l with
    | nil => intro _ _ _ h; cases h
    | cons a t ih =>
      intro n x i h
      simp only [List.zipIdx_cons, List.mem_cons] at h
      rcases h with h | h
      · exact (Prod.mk.inj h).2 ▸ le_rfl
      · exact Nat.le_of_succ_le (ih (n + 1) x i h)
  have hnod : ∀ (l : List α) (n : ℕ), (l.zipIdx n).Nodup := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro n; simp only [List.zipIdx_cons, List.nodup_cons]
      exact ⟨fun hm => by have := hge t (n + 1) a n hm; omega, ih (n + 1)⟩
  exact hnod l 0

private theorem sum_varOccs_length (F : CSP Bool ℕ) :
    (F.distinctVars.map fun v => (varOccs F v).length).sum = F.vars.length := by
  have hnodup : F.distinctVars.Nodup := distinctVars_nodup F
  have h1 : (F.distinctVars.map fun v => (varOccs F v).length).sum =
      ∑ v ∈ F.distinctVars.toFinset, F.vars.count v := by
    rw [← List.sum_toFinset _ hnodup]
    refine Finset.sum_congr rfl fun v _ => varOccs_length F v
  rw [h1]
  have h2 : F.distinctVars.toFinset = F.vars.toFinset := by
    ext v; simp [CSP.mem_distinctVars]
  rw [h2]
  have h3 : ∀ l : List ℕ, ∑ v ∈ l.toFinset, l.count v = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a ∈ t
      · have hto : (a :: t).toFinset = t.toFinset := by
          ext x; simp [ha]
        rw [hto, List.length_cons]
        have hsum : ∑ v ∈ t.toFinset, (a :: t).count v =
            (∑ v ∈ t.toFinset, t.count v) + 1 := by
          rw [← Finset.sum_erase_add _ _ (List.mem_toFinset.2 ha),
            ← Finset.sum_erase_add _ _ (List.mem_toFinset.2 ha)]
          have hrest : ∑ v ∈ t.toFinset.erase a, (a :: t).count v =
              ∑ v ∈ t.toFinset.erase a, t.count v := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hne : v ≠ a := (Finset.mem_erase.1 hv).1
            simp [List.count_cons, beq_eq_false_iff_ne.2 hne.symm]
          rw [hrest, List.count_cons_self]
          omega
        omega
      · have hto : (a :: t).toFinset = insert a t.toFinset := by
          ext x; simp
        rw [hto, Finset.sum_insert (by simpa using ha), List.length_cons]
        have hrest : ∑ v ∈ t.toFinset, (a :: t).count v = ∑ v ∈ t.toFinset, t.count v := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hne : v ≠ a := fun h => ha (h ▸ List.mem_toFinset.1 hv)
          simp [List.count_cons, beq_eq_false_iff_ne.2 hne.symm]
        rw [hrest, List.count_cons_self, List.count_eq_zero.2 ha, ih]
        omega
  exact h3 F.vars

private theorem length_stage1Cycles (F : CSP Bool ℕ) :
    (stage1Cycles F).length = 4 * expDegree * F.vars.length := by
  simp only [stage1Cycles, List.length_flatMap, eqGadget_length, List.map_const',
    List.sum_replicate, smul_eq_mul, expLabels_length, List.length_range]
  have h1 : (F.distinctVars.map fun v => (varOccs F v).length * (expDegree * 4)).sum =
      (F.distinctVars.map fun v => (varOccs F v).length).sum * (expDegree * 4) := by
    induction F.distinctVars with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [h1, sum_varOccs_length]
  ring

private theorem length_stage1Expanders_le (F : CSP Bool ℕ) :
    (stage1Expanders F).length ≤ 4 * expDegree * F.vars.length := by
  have hstep : ∀ v : ℕ, ∀ u : ℕ,
      (expLabels.flatMap fun d =>
        let t := expLabelIdx d
        let res := arithmeticExpanderRotate ((varOccs F v).length, u, d)
        let u' := res.1
        let t' := expLabelIdx res.2
        if decide (u < u' ∨ (u = u' ∧ t < t')) then
          eqGadget (occVar v u t) (occVar v u' t')
            (expVar v u t 0) (expVar v u t 1) (expVar v u t 2)
            (expVar v u t 3) (expVar v u t 4)
        else []).length ≤ expDegree * 4 := by
    intro v u
    rw [List.length_flatMap]
    calc _ ≤ (expLabels.map fun _ => 4).sum :=
            list_map_sum_le expLabels _ _ fun d _ => by dsimp only; split_ifs <;> simp
      _ = expDegree * 4 := by simp [List.map_const', expLabels_length]
  have hv : ∀ v : ℕ,
      ((List.range (varOccs F v).length).flatMap fun u =>
        expLabels.flatMap fun d =>
          let t := expLabelIdx d
          let res := arithmeticExpanderRotate ((varOccs F v).length, u, d)
          let u' := res.1
          let t' := expLabelIdx res.2
          if decide (u < u' ∨ (u = u' ∧ t < t')) then
            eqGadget (occVar v u t) (occVar v u' t')
              (expVar v u t 0) (expVar v u t 1) (expVar v u t 2)
              (expVar v u t 3) (expVar v u t 4)
          else []).length ≤ (varOccs F v).length * (expDegree * 4) := by
    intro v
    rw [List.length_flatMap]
    calc _ ≤ ((List.range (varOccs F v).length).map fun _ => expDegree * 4).sum :=
            list_map_sum_le _ _ _ fun u _ => hstep v u
      _ = (varOccs F v).length * (expDegree * 4) := by simp [List.map_const']
  unfold stage1Expanders
  rw [List.length_flatMap]
  calc _ ≤ (F.distinctVars.map fun v => (varOccs F v).length * (expDegree * 4)).sum :=
          list_map_sum_le _ _ _ fun v _ => hv v
    _ = (F.distinctVars.map fun v => (varOccs F v).length).sum * (expDegree * 4) := by
          induction F.distinctVars with
          | nil => simp
          | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    _ = 4 * expDegree * F.vars.length := by rw [sum_varOccs_length]; ring

theorem vars_length_of_three {F : CSP Bool ℕ} (h3 : ∀ e ∈ F, e.scope.length = 3) :
    F.vars.length = 3 * F.length := by
  rw [CSP.vars_length_eq_occurrences, CSP.length_occurrences]
  induction F with
  | nil => simp
  | cons e t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have he := h3 e (List.mem_cons_self ..)
    have ht := ih fun c hc => h3 c (List.mem_cons_of_mem _ hc)
    omega

theorem length_expanderRegularize_bounds {F : CSP Bool ℕ}
    (h3 : ∀ e ∈ F, e.scope.length = 3) :
    F.length ≤ (expanderRegularize F).length ∧
      (expanderRegularize F).length ≤ (1 + 24 * expDegree) * F.length := by
  unfold expanderRegularize
  simp only [List.length_append, length_stage1Orig, length_stage1Cycles]
  have hv := vars_length_of_three h3
  have hexp := length_stage1Expanders_le F
  rw [hv] at hexp ⊢
  have hmul : 4 * expDegree * (3 * F.length) = 12 * expDegree * F.length := by ring
  have htot : (1 + 24 * expDegree) * F.length =
      F.length + 12 * expDegree * F.length + 12 * expDegree * F.length := by ring
  omega

theorem mem_zipIdx_iff {α : Type*} {l : List α} {x : α} {i : ℕ} :
    (x, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i]'h = x := by
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]

theorem scopes_expanderRegularize {F : CSP Bool ℕ}
    (hF : ∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup) :
    ∀ e ∈ expanderRegularize F, e.scope.length = 3 ∧ e.scope.Nodup := by
  intro e he
  simp only [expanderRegularize, List.mem_append] at he
  rcases he with (he | he) | he
  · simp only [stage1Orig, List.mem_map] at he
    obtain ⟨⟨c, i⟩, hci, rfl⟩ := he
    obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.1 hci
    have hc : F[i] ∈ F := List.getElem_mem hi
    obtain ⟨hlen, hnod⟩ := hF F[i] hc
    refine ⟨by simp [hlen], ?_⟩
    rw [List.nodup_map_iff_inj_on (nodup_zipIdx F[i].scope)]
    intro ⟨v₁, j₁⟩ h1 ⟨v₂, j₂⟩ h2 heq
    obtain ⟨hv, -, -⟩ := occVar_inj heq
    obtain ⟨hj1, hv1⟩ := mem_zipIdx_iff.1 h1
    obtain ⟨hj2, hv2⟩ := mem_zipIdx_iff.1 h2
    have hj_eq : j₁ = j₂ := (List.nodup_iff_injective_getElem.1 hnod)
      (a₁ := ⟨j₁, hj1⟩) (a₂ := ⟨j₂, hj2⟩) (hv1.trans (hv.trans hv2.symm)) |> congrArg Fin.val
    exact Prod.ext hv hj_eq
  · simp only [stage1Cycles, List.mem_flatMap] at he
    obtain ⟨v, _, u, _, d, _, he⟩ := he
    exact eqGadget_scopes
      (occVar_ne_cycVar _ _ _ _ _ _ _) (occVar_ne_cycVar _ _ _ _ _ _ _)
      (fun h => by have := (cycVar_inj h).2.2.2; omega)
      (occVar_ne_cycVar _ _ _ _ _ _ _) (occVar_ne_cycVar _ _ _ _ _ _ _)
      (fun h => by have := (cycVar_inj h).2.2.2; omega)
      (fun h => by have := (cycVar_inj h).2.2.2; omega)
      (fun h => by have := (cycVar_inj h).2.2.2; omega)
      (fun h => by have := (cycVar_inj h).2.2.2; omega)
      (fun h => by have := (cycVar_inj h).2.2.2; omega)
      (fun h => by have := (cycVar_inj h).2.2.2; omega)
      (fun h => by have := (cycVar_inj h).2.2.2; omega) e he
  · simp only [stage1Expanders, List.mem_flatMap] at he
    obtain ⟨v, _, u, _, d, _, he⟩ := he
    split_ifs at he with hcond
    · exact eqGadget_scopes
        (occVar_ne_expVar _ _ _ _ _ _ _) (occVar_ne_expVar _ _ _ _ _ _ _)
        (fun h => by have := (expVar_inj h).2.2.2; omega)
        (occVar_ne_expVar _ _ _ _ _ _ _) (occVar_ne_expVar _ _ _ _ _ _ _)
        (fun h => by have := (expVar_inj h).2.2.2; omega)
        (fun h => by have := (expVar_inj h).2.2.2; omega)
        (fun h => by have := (expVar_inj h).2.2.2; omega)
        (fun h => by have := (expVar_inj h).2.2.2; omega)
        (fun h => by have := (expVar_inj h).2.2.2; omega)
        (fun h => by have := (expVar_inj h).2.2.2; omega)
        (fun h => by have := (expVar_inj h).2.2.2; omega) e he
    · cases he

theorem occIndex_inj {F : CSP Bool ℕ} {i₁ j₁ i₂ j₂ v : ℕ}
    (h1 : (i₁, j₁, v) ∈ CSP.occurrences F) (h2 : (i₂, j₂, v) ∈ CSP.occurrences F)
    (heq : occIndex F i₁ j₁ v = occIndex F i₂ j₂ v) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hm1 : (i₁, j₁, v) ∈ varOccs F v := List.mem_filter.2 ⟨h1, by simp⟩
  have hm2 : (i₂, j₂, v) ∈ varOccs F v := List.mem_filter.2 ⟨h2, by simp⟩
  have hlt1 : occIndex F i₁ j₁ v < (varOccs F v).length := List.idxOf_lt_length_of_mem hm1
  have hlt2 : occIndex F i₂ j₂ v < (varOccs F v).length := List.idxOf_lt_length_of_mem hm2
  have hg1 : (varOccs F v)[occIndex F i₁ j₁ v]'hlt1 = (i₁, j₁, v) := List.getElem_idxOf hlt1
  have hg2 : (varOccs F v)[occIndex F i₂ j₂ v]'hlt2 = (i₂, j₂, v) := List.getElem_idxOf hlt2
  have hpair : (i₁, j₁, v) = (i₂, j₂, v) := by
    rw [← hg1, ← hg2]; congr 1
  exact ⟨congrArg Prod.fst hpair, congrArg (fun p => p.2.1) hpair⟩

private theorem count_vars_stage1Orig_le (F : CSP Bool ℕ) (w : ℕ) :
    (stage1Orig F).vars.count w ≤ 1 := by
  have hnod : (stage1Orig F).vars.Nodup := by
    have hvars : (stage1Orig F).vars = F.zipIdx.flatMap fun p =>
        p.1.scope.zipIdx.map fun q => occVar q.1 (occIndex F p.2 q.2 q.1) 0 := by
      simp [stage1Orig, CSP.vars, List.flatMap_map]
    rw [hvars, List.nodup_flatMap]
    refine ⟨fun ⟨c, i⟩ hci => ?_, ?_⟩
    · obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.1 hci
      rw [List.nodup_map_iff_inj_on (nodup_zipIdx _)]
      intro ⟨v₁, j₁⟩ h1 ⟨v₂, j₂⟩ h2 heq
      obtain ⟨rfl, hidx, -⟩ := occVar_inj heq
      obtain ⟨hj1, hv1⟩ := mem_zipIdx_iff.1 h1
      obtain ⟨hj2, hv2⟩ := mem_zipIdx_iff.1 h2
      have ho1 : (i, j₁, v₁) ∈ F.occurrences :=
        CSP.mem_occurrences.2 ⟨⟨⟨i, hi⟩, ⟨j₁, hj1⟩⟩, by simp [CSP.Occurrence.record,
          CSP.Occurrence.var, hv1]⟩
      have ho2 : (i, j₂, v₁) ∈ F.occurrences :=
        CSP.mem_occurrences.2 ⟨⟨⟨i, hi⟩, ⟨j₂, hj2⟩⟩, by simp [CSP.Occurrence.record,
          CSP.Occurrence.var, hv2]⟩
      exact Prod.ext rfl (occIndex_inj ho1 ho2 hidx).2
    · rw [List.pairwise_iff_getElem]
      intro i₁ i₂ h1 h2 hlt
      simp only [List.length_zipIdx] at h1 h2
      simp only [List.getElem_zipIdx, Nat.zero_add, List.disjoint_iff_ne]
      intro w₁ hw₁ w₂ hw₂ heq
      subst heq
      simp only [List.mem_map] at hw₁ hw₂
      obtain ⟨p₁, hj1m, rfl⟩ := hw₁
      obtain ⟨p₂, hj2m, heq⟩ := hw₂
      obtain ⟨hv_eq, hidx, -⟩ := occVar_inj heq
      obtain ⟨hj1, hv1⟩ := mem_zipIdx_iff.1 hj1m
      obtain ⟨hj2, hv2⟩ := mem_zipIdx_iff.1 hj2m
      rw [hv_eq] at hidx hv2
      have ho1 : (i₁, p₁.2, p₁.1) ∈ F.occurrences :=
        CSP.mem_occurrences.2 ⟨⟨⟨i₁, h1⟩, ⟨p₁.2, hj1⟩⟩, by simp [CSP.Occurrence.record,
          CSP.Occurrence.var, hv1]⟩
      have ho2 : (i₂, p₂.2, p₁.1) ∈ F.occurrences :=
        CSP.mem_occurrences.2 ⟨⟨⟨i₂, h2⟩, ⟨p₂.2, hj2⟩⟩, by simp [CSP.Occurrence.record,
          CSP.Occurrence.var, hv2]⟩
      have hi_eq := (occIndex_inj ho2 ho1 hidx).1
      omega
  exact List.nodup_iff_count_le_one.1 hnod w

theorem vars_flatMap {Rel V α : Type*} (l : List α) (f : α → List (Constraint Rel V)) :
    CSP.vars (l.flatMap f) = l.flatMap fun a => CSP.vars (f a) := by
  unfold CSP.vars
  rw [List.flatMap_assoc]

theorem count_flatMap {α β : Type*} [BEq β] (l : List α) (f : α → List β) (b : β) :
    (l.flatMap f).count b = (l.map fun a => (f a).count b).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.count_append, ih]

private theorem count_stage1Cycles_le (F : CSP Bool ℕ) (w : ℕ) :
    (stage1Cycles F).vars.count w ≤ 2 := by
  -- Helper: sum over a nodup list where at most `k` elements contribute, or explicit evaluation!
  have hsum_eq_single {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
      (g : α → ℕ) (a₀ : α) (hzero : ∀ a ∈ l, a ≠ a₀ → g a = 0) :
      (l.map g).sum ≤ g a₀ := by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.sum_cons]
      by_cases ha : a = a₀
      · subst ha
        have htail : (t.map g).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro n hn
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
          exact hzero b (List.mem_cons_of_mem _ hb) fun h => hl.1 (h ▸ hb)
        omega
      · rw [hzero a (List.mem_cons_self ..) ha, Nat.zero_add]
        exact ih hl.2 fun b hb => hzero b (List.mem_cons_of_mem _ hb)
  have hsum_two {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
      (g : α → ℕ) (a₁ a₂ : α) (hzero : ∀ a ∈ l, a ≠ a₁ → a ≠ a₂ → g a = 0) :
      (l.map g).sum ≤ g a₁ + g a₂ := by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.sum_cons]
      by_cases h1 : a = a₁
      · subst h1
        have := hsum_eq_single t hl.2 g a₂ fun b hb hne2 =>
          hzero b (List.mem_cons_of_mem _ hb) (fun h => hl.1 (h ▸ hb)) hne2
        omega
      · by_cases h2 : a = a₂
        · subst h2
          have := hsum_eq_single t hl.2 g a₁ fun b hb hne1 =>
            hzero b (List.mem_cons_of_mem _ hb) hne1 (fun h => hl.1 (h ▸ hb))
          omega
        · rw [hzero a (List.mem_cons_self ..) h1 h2, Nat.zero_add]
          exact ih hl.2 fun b hb => hzero b (List.mem_cons_of_mem _ hb)
  unfold stage1Cycles
  simp only [vars_flatMap, count_flatMap]
  -- Unpack `(Nat.unpair w)` to dispatch on tag `0` (`occVar`), `1` (`cycVar`), or other (`0`).
  rcases htag : (Nat.unpair w).1 with _ | _ | k
  · -- Tag 0: `w = occVar v₀ u₀ t₀`.
    set v₀ := (Nat.unpair (Nat.unpair w).2).1
    set u₀ := (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).1
    set t₀ := (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).2
    have hw_eq : w = occVar v₀ u₀ t₀ := by
      unfold occVar
      simp only [v₀, u₀, t₀, Nat.pair_unpair, ← htag]
    have hinner (v u : ℕ) (d : ExpLabel) :
        (eqGadget (occVar v u (expLabelIdx d)) (occVar v u ((expLabelIdx d + 1) % expDegree))
          (cycVar v u (expLabelIdx d) 0) (cycVar v u (expLabelIdx d) 1)
          (cycVar v u (expLabelIdx d) 2) (cycVar v u (expLabelIdx d) 3)
          (cycVar v u (expLabelIdx d) 4)).vars.count w ≤
          if v = v₀ ∧ u = u₀ ∧
            (expLabelIdx d = t₀ ∨ (expLabelIdx d + 1) % expDegree = t₀) then 1 else 0 := by
      rw [eqGadget_vars, hw_eq]
      have hne_c (s : ℕ) : (cycVar v u (expLabelIdx d) s == occVar v₀ u₀ t₀) = false :=
        beq_eq_false_iff_ne.2 (occVar_ne_cycVar _ _ _ _ _ _ _).symm
      have hne_self : expLabelIdx d ≠ (expLabelIdx d + 1) % expDegree := by
        have hlt := expLabelIdx_lt d
        have h2 := two_le_expDegree
        by_cases h : expLabelIdx d + 1 < expDegree
        · rw [Nat.mod_eq_of_lt h]; omega
        · have : expLabelIdx d + 1 = expDegree := by omega
          rw [this, Nat.mod_self]; omega
      simp only [List.count_cons, List.count_nil, hne_c, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, Nat.zero_add, beq_iff_eq]
      by_cases h1 : occVar v u (expLabelIdx d) = occVar v₀ u₀ t₀ <;>
        by_cases h2 : occVar v u ((expLabelIdx d + 1) % expDegree) = occVar v₀ u₀ t₀
      · obtain ⟨-, -, ht1⟩ := occVar_inj h1
        obtain ⟨-, -, ht2⟩ := occVar_inj h2
        exact absurd (ht1.trans ht2.symm) hne_self
      · simp only [h1, h2, ↓reduceIte]
        obtain ⟨rfl, rfl, ht1⟩ := occVar_inj h1
        simp [ht1]
      · simp only [h1, h2, ↓reduceIte]
        obtain ⟨rfl, rfl, ht2⟩ := occVar_inj h2
        simp [ht2]
      · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
    calc _ ≤ _ := hsum_eq_single F.distinctVars (distinctVars_nodup F) _ v₀ (by
            intro v _ hne
            rw [List.sum_eq_zero_iff]; intro n hn; obtain ⟨u, _, rfl⟩ := List.mem_map.1 hn
            rw [List.sum_eq_zero_iff]; intro m hm; obtain ⟨d, _, rfl⟩ := List.mem_map.1 hm
            have := hinner v u d; simp [hne] at this; omega)
      _ ≤ _ := hsum_eq_single (List.range (varOccs F v₀).length) List.nodup_range _ u₀ (by
            intro u _ hne
            rw [List.sum_eq_zero_iff]; intro m hm; obtain ⟨d, _, rfl⟩ := List.mem_map.1 hm
            have := hinner v₀ u d; simp [hne] at this; omega)
      _ ≤ 2 := by
            -- At most two labels `d ∈ expLabels` satisfy `expLabelIdx d = t₀` or `(idx + 1) % D =
            -- t₀`.
            let d₁ := expLabelEquiv.symm
              ⟨t₀ % expDegree, Nat.mod_lt _ (by have := two_le_expDegree; omega)⟩
            let d₂ := expLabelEquiv.symm
              ⟨(t₀ + expDegree - 1) % expDegree,
                Nat.mod_lt _ (by have := two_le_expDegree; omega)⟩
            have hle := hsum_two expLabels expLabels_nodup _ d₁ d₂ (by
              intro d _ hne1 hne2
              have hi := hinner v₀ u₀ d
              have hnot : ¬ (expLabelIdx d = t₀ ∨ (expLabelIdx d + 1) % expDegree = t₀) := by
                have hlt := expLabelIdx_lt d
                have h2 := two_le_expDegree
                rintro (heq | heq)
                · apply hne1; apply expLabelIdx_injective
                  have hidx1 : expLabelIdx d₁ = t₀ % expDegree := expLabelIdx_symm _
                  rw [hidx1, ← heq, Nat.mod_eq_of_lt hlt]
                · apply hne2; apply expLabelIdx_injective
                  have hidx2 : expLabelIdx d₂ = (t₀ + expDegree - 1) % expDegree :=
                    expLabelIdx_symm _
                  rw [hidx2]
                  have ht0 : t₀ < expDegree := by
                    rw [← heq]; exact Nat.mod_lt _ (by omega)
                  by_cases ht_zero : t₀ = 0
                  · rw [ht_zero] at heq ⊢
                    have : expLabelIdx d = expDegree - 1 := by
                      by_contra hne
                      have hlt' : expLabelIdx d + 1 < expDegree := by omega
                      rw [Nat.mod_eq_of_lt hlt'] at heq; omega
                    rw [this]; simp [Nat.mod_eq_of_lt (by omega : expDegree - 1 < expDegree)]
                  · have hmod : (t₀ + expDegree - 1) % expDegree = t₀ - 1 := by
                      have : t₀ + expDegree - 1 = (t₀ - 1) + expDegree := by omega
                      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    rw [hmod]
                    by_cases hwrap : expLabelIdx d + 1 < expDegree
                    · rw [Nat.mod_eq_of_lt hwrap] at heq; omega
                    · have : expLabelIdx d + 1 = expDegree := by omega
                      rw [this, Nat.mod_self] at heq; omega
              simp [hnot] at hi; omega)
            have hi1 := hinner v₀ u₀ d₁
            have hi2 := hinner v₀ u₀ d₂
            split_ifs at hi1 hi2 <;> omega
  · -- Tag 1: `w = cycVar v₀ u₀ t₀ s₀`.
    set v₀ := (Nat.unpair (Nat.unpair w).2).1
    set u₀ := (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).1
    set t₀ := (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).2).1
    set s₀ := (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).2).2
    have hw_eq : w = cycVar v₀ u₀ t₀ s₀ := by
      have htag1 : (Nat.unpair w).1 = 1 := htag
      unfold cycVar
      simp only [v₀, u₀, t₀, s₀, Nat.pair_unpair, ← htag1]
    have hinner (v u : ℕ) (d : ExpLabel) :
        (eqGadget (occVar v u (expLabelIdx d)) (occVar v u ((expLabelIdx d + 1) % expDegree))
          (cycVar v u (expLabelIdx d) 0) (cycVar v u (expLabelIdx d) 1)
          (cycVar v u (expLabelIdx d) 2) (cycVar v u (expLabelIdx d) 3)
          (cycVar v u (expLabelIdx d) 4)).vars.count w ≤
          if v = v₀ ∧ u = u₀ ∧ expLabelIdx d = t₀ then 2 else 0 := by
      rw [eqGadget_vars, hw_eq]
      have hne_o1 : (occVar v u (expLabelIdx d) == cycVar v₀ u₀ t₀ s₀) = false :=
        beq_eq_false_iff_ne.2 (occVar_ne_cycVar _ _ _ _ _ _ _)
      have hne_o2 : (occVar v u ((expLabelIdx d + 1) % expDegree) == cycVar v₀ u₀ t₀ s₀) = false :=
        beq_eq_false_iff_ne.2 (occVar_ne_cycVar _ _ _ _ _ _ _)
      simp only [List.count_cons, List.count_nil, hne_o1, hne_o2, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, Nat.zero_add, beq_iff_eq]
      by_cases hm : v = v₀ ∧ u = u₀ ∧ expLabelIdx d = t₀
      · obtain ⟨rfl, rfl, ht⟩ := hm
        simp only [ht, true_and, ↓reduceIte]
        have hEq (a : ℕ) : (cycVar v₀ u₀ t₀ a = cycVar v₀ u₀ t₀ s₀) ↔ a = s₀ :=
          ⟨fun h => (cycVar_inj h).2.2.2, fun h => by rw [h]⟩
        simp only [hEq]
        rcases s₀ with _ | _ | _ | _ | _ | s₀ <;> simp
      · simp only [hm, ↓reduceIte]
        have hne (a : ℕ) : cycVar v u (expLabelIdx d) a ≠ cycVar v₀ u₀ t₀ s₀ := fun h =>
          let ⟨h1, h2, h3, _⟩ := cycVar_inj h
          hm ⟨h1, h2, h3⟩
        simp [hne]
    calc _ ≤ _ := hsum_eq_single F.distinctVars (distinctVars_nodup F) _ v₀ (by
            intro v _ hne
            rw [List.sum_eq_zero_iff]; intro n hn; obtain ⟨u, _, rfl⟩ := List.mem_map.1 hn
            rw [List.sum_eq_zero_iff]; intro m hm; obtain ⟨d, _, rfl⟩ := List.mem_map.1 hm
            have := hinner v u d; simp [hne] at this; omega)
      _ ≤ _ := hsum_eq_single (List.range (varOccs F v₀).length) List.nodup_range _ u₀ (by
            intro u _ hne
            rw [List.sum_eq_zero_iff]; intro m hm; obtain ⟨d, _, rfl⟩ := List.mem_map.1 hm
            have := hinner v₀ u d; simp [hne] at this; omega)
      _ ≤ 2 := by
            let d₀ := expLabelEquiv.symm
              ⟨t₀ % expDegree, Nat.mod_lt _ (by have := two_le_expDegree; omega)⟩
            have hle := hsum_eq_single expLabels expLabels_nodup _ d₀ (by
              intro d _ hne
              have hi := hinner v₀ u₀ d
              have hnt : expLabelIdx d ≠ t₀ := by
                intro heq; apply hne; apply expLabelIdx_injective
                have hidx : expLabelIdx d₀ = t₀ % expDegree := expLabelIdx_symm _
                rw [hidx, ← heq, Nat.mod_eq_of_lt (expLabelIdx_lt d)]
              simp [hnt] at hi; omega)
            have hi := hinner v₀ u₀ d₀
            split_ifs at hi <;> omega
  · -- Tag ≥ 2: never appears in `stage1Cycles`.
    have hzero : ∀ v ∈ F.distinctVars, ∀ u ∈ List.range (varOccs F v).length, ∀ d ∈ expLabels,
        (eqGadget (occVar v u (expLabelIdx d)) (occVar v u ((expLabelIdx d + 1) % expDegree))
          (cycVar v u (expLabelIdx d) 0) (cycVar v u (expLabelIdx d) 1)
          (cycVar v u (expLabelIdx d) 2) (cycVar v u (expLabelIdx d) 3)
          (cycVar v u (expLabelIdx d) 4)).vars.count w = 0 := by
      intro v _ u _ d _
      rw [eqGadget_vars]
      have hneO (t : ℕ) : (occVar v u t == w) = false := beq_eq_false_iff_ne.2 fun h => by
        have := congrArg (fun x => (Nat.unpair x).1) h
        simp [occVar, htag] at this
      have hneC (s : ℕ) : (cycVar v u (expLabelIdx d) s == w) = false :=
        beq_eq_false_iff_ne.2 fun h => by
        have := congrArg (fun x => (Nat.unpair x).1) h
        simp [cycVar, htag] at this
      simp only [List.count_cons, List.count_nil, hneO, hneC, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]
    have h0 : (F.distinctVars.map fun v =>
        ((List.range (varOccs F v).length).map fun u =>
          (expLabels.map fun d =>
            (eqGadget (occVar v u (expLabelIdx d)) (occVar v u ((expLabelIdx d + 1) % expDegree))
              (cycVar v u (expLabelIdx d) 0) (cycVar v u (expLabelIdx d) 1)
              (cycVar v u (expLabelIdx d) 2) (cycVar v u (expLabelIdx d) 3)
              (cycVar v u (expLabelIdx d) 4)).vars.count w).sum).sum).sum = 0 := by
      rw [List.sum_eq_zero_iff]; intro n hn; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hn
      rw [List.sum_eq_zero_iff]; intro m hm; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
      rw [List.sum_eq_zero_iff]; intro r hr; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
      exact hzero v hv u hu d hd
    omega

private theorem count_stage1Expanders_le (F : CSP Bool ℕ) (w : ℕ) :
    (stage1Expanders F).vars.count w ≤ if (Nat.unpair w).1 = 0 then 1 else 2 := by
  have hsum_eq_single {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
      (g : α → ℕ) (a₀ : α) (hzero : ∀ a ∈ l, a ≠ a₀ → g a = 0) :
      (l.map g).sum ≤ g a₀ := by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.sum_cons]
      by_cases ha : a = a₀
      · subst ha
        have htail : (t.map g).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro n hn; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
          exact hzero b (List.mem_cons_of_mem _ hb) fun h => hl.1 (h ▸ hb)
        omega
      · rw [hzero a (List.mem_cons_self ..) ha, Nat.zero_add]
        exact ih hl.2 fun b hb => hzero b (List.mem_cons_of_mem _ hb)
  have hsum_zero {α : Type} (l : List α) (g : α → ℕ) (h : ∀ a ∈ l, g a = 0) :
      (l.map g).sum = 0 :=
    List.sum_eq_zero_iff.2 fun _ hm => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm; exact h a ha
  unfold stage1Expanders
  simp only [vars_flatMap, count_flatMap, decide_eq_true_eq]
  by_cases htag0 : (Nat.unpair w).1 = 0
  · -- Tag 0: `w = occVar v₀ u₀ t₀`. Appears at most once across all expander darts (involution!).
    simp only [htag0, ↓reduceIte]
    set v₀ := (Nat.unpair (Nat.unpair w).2).1
    set u₀ := (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).1
    set t₀ := (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).2
    have hw_eq : w = occVar v₀ u₀ t₀ := by
      unfold occVar; simp only [v₀, u₀, t₀, Nat.pair_unpair, ← htag0]
    -- Fix `v = v₀`; every dart `(u, d)` with `u < dv` can only match `w` if `(u, t) = (u₀, t₀)` or
    -- `rot(u, d) = (u₀, d₀)` (and because `rot` is an involution and we filter by `<`, at most
    -- ONE!).
    set dv := (varOccs F v₀).length
    refine (hsum_eq_single F.distinctVars (distinctVars_nodup F) _ v₀ (by
      intro v _ hne
      rw [List.sum_eq_zero_iff]; intro n hn; obtain ⟨u, _, rfl⟩ := List.mem_map.1 hn
      rw [List.sum_eq_zero_iff]; intro m hm; obtain ⟨d, _, rfl⟩ := List.mem_map.1 hm
      split_ifs
      · rw [eqGadget_vars, hw_eq]
        have hne1 : (occVar v u (expLabelIdx d) == occVar v₀ u₀ t₀) = false :=
          beq_eq_false_iff_ne.2 fun h => hne (occVar_inj h).1
        have hne2 : (occVar v (arithmeticExpanderRotate ((varOccs F v).length, u, d)).1
            (expLabelIdx (arithmeticExpanderRotate ((varOccs F v).length, u, d)).2) ==
            occVar v₀ u₀ t₀) = false :=
          beq_eq_false_iff_ne.2 fun h => hne (occVar_inj h).1
        have hneE (s : ℕ) : (expVar v u (expLabelIdx d) s == occVar v₀ u₀ t₀) = false :=
          beq_eq_false_iff_ne.2 (occVar_ne_expVar _ _ _ _ _ _ _).symm
        simp only [List.count_cons, List.count_nil, hne1, hne2, hneE, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero]
      · simp [CSP.vars])).trans ?_
    -- If `u₀ ≥ dv` or `t₀ ≥ expDegree`, nothing in `List.range dv × expLabels` can hit `(u₀, t₀)`!
    by_cases hvalid : u₀ < dv ∧ t₀ < expDegree
    · obtain ⟨hu₀, ht₀⟩ := hvalid
      let d₀ : ExpLabel := expLabelEquiv.symm ⟨t₀, ht₀⟩
      have hd₀_idx : expLabelIdx d₀ = t₀ := expLabelIdx_symm ⟨t₀, ht₀⟩
      let p₀ : Fin dv × ExpLabel := (⟨u₀, hu₀⟩, d₀)
      let p₁ : Fin dv × ExpLabel := (arithmeticExpander dv).rot p₀
      -- Compare `p₀` and `p₁` lexicographically!
      have hrot_eq (u : Fin dv) (d : ExpLabel) :
          arithmeticExpanderRotate (dv, u.1, d) =
            (((arithmeticExpander dv).rot (u, d)).1.1, ((arithmeticExpander dv).rot (u, d)).2) :=
        arithmeticExpanderRotate_eq dv u d
      -- For any `u < dv` and `d ∈ expLabels`, the gadget at `(u, d)` contributes at most 1,
      -- and ONLY if `(u, d) = p₀` (when `p₀ < p₁`) OR `(u, d) = p₁` (when `p₁ < p₀`)!
      let target : Fin dv × ExpLabel :=
        if u₀ < p₁.1.1 ∨ (u₀ = p₁.1.1 ∧ t₀ < expLabelIdx p₁.2) then p₀ else p₁
      have hterm_le (u : ℕ) (hu : u < dv) (d : ExpLabel) :
          (if u < (arithmeticExpanderRotate (dv, u, d)).1 ∨
            (u = (arithmeticExpanderRotate (dv, u, d)).1 ∧
              expLabelIdx d < expLabelIdx (arithmeticExpanderRotate (dv, u, d)).2) then
            eqGadget (occVar v₀ u (expLabelIdx d))
              (occVar v₀ (arithmeticExpanderRotate (dv, u, d)).1
                (expLabelIdx (arithmeticExpanderRotate (dv, u, d)).2))
              (expVar v₀ u (expLabelIdx d) 0) (expVar v₀ u (expLabelIdx d) 1)
              (expVar v₀ u (expLabelIdx d) 2) (expVar v₀ u (expLabelIdx d) 3)
              (expVar v₀ u (expLabelIdx d) 4)
          else []).vars.count w ≤
            if (⟨u, hu⟩, d) = target then 1 else 0 := by
        split_ifs with hcond htg
        · -- `hcond` true: `(u, t) < (u', t')`, so `occVar v₀ u t ≠ occVar v₀ u' t'`.
          rw [eqGadget_vars, hw_eq]
          have hneE (s : ℕ) : (expVar v₀ u (expLabelIdx d) s == occVar v₀ u₀ t₀) = false :=
            beq_eq_false_iff_ne.2 (occVar_ne_expVar _ _ _ _ _ _ _).symm
          have hne_pair : occVar v₀ u (expLabelIdx d) ≠
              occVar v₀ (arithmeticExpanderRotate (dv, u, d)).1
                (expLabelIdx (arithmeticExpanderRotate (dv, u, d)).2) := by
            intro h; obtain ⟨-, h1, h2⟩ := occVar_inj h; omega
          simp only [List.count_cons, List.count_nil, hneE, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero, Nat.zero_add, beq_iff_eq]
          split_ifs with h1 h2 <;> omega
        · -- `hcond` true AND `(⟨u, hu⟩, d) ≠ target`: show count is 0!
          rw [eqGadget_vars, hw_eq]
          have hneE (s : ℕ) : (expVar v₀ u (expLabelIdx d) s == occVar v₀ u₀ t₀) = false :=
            beq_eq_false_iff_ne.2 (occVar_ne_expVar _ _ _ _ _ _ _).symm
          have hne1 : occVar v₀ u (expLabelIdx d) ≠ occVar v₀ u₀ t₀ := by
            intro h
            obtain ⟨-, hu_eq, ht_eq⟩ := occVar_inj h
            have hd_eq : d = d₀ := expLabelIdx_injective (ht_eq.trans hd₀_idx.symm)
            have hp_eq : (⟨u, hu⟩, d) = p₀ := Prod.ext (Fin.ext hu_eq) hd_eq
            have hrot0 : arithmeticExpanderRotate (dv, u, d) = (p₁.1.1, p₁.2) := by
              have hr := hrot_eq ⟨u, hu⟩ d; rw [hp_eq] at hr; exact hr
            have hc0 : u₀ < p₁.1.1 ∨ (u₀ = p₁.1.1 ∧ t₀ < expLabelIdx p₁.2) := by
              rw [hrot0, hu_eq, ht_eq] at hcond; exact hcond
            have htg_eq : target = p₀ := ite_eq_left hc0
            exact htg (hp_eq.trans htg_eq.symm)
          have hne2 : occVar v₀ (arithmeticExpanderRotate (dv, u, d)).1
              (expLabelIdx (arithmeticExpanderRotate (dv, u, d)).2) ≠ occVar v₀ u₀ t₀ := by
            intro h
            obtain ⟨-, hu'_eq, ht'_eq⟩ := occVar_inj h
            have hrot0 := hrot_eq ⟨u, hu⟩ d
            have hrot1 : (arithmeticExpanderRotate (dv, u, d)).1 =
                ((arithmeticExpander dv).rot (⟨u, hu⟩, d)).1.1 := congrArg Prod.fst hrot0
            have hrot2 : (arithmeticExpanderRotate (dv, u, d)).2 =
                ((arithmeticExpander dv).rot (⟨u, hu⟩, d)).2 := congrArg Prod.snd hrot0
            have hrot_p0 : (arithmeticExpander dv).rot (⟨u, hu⟩, d) = p₀ := by
              apply Prod.ext
              · exact Fin.ext (hrot1.symm.trans hu'_eq)
              · exact expLabelIdx_injective (by rw [← hrot2, ht'_eq, hd₀_idx])
            have hp_eq : (⟨u, hu⟩, d) = p₁ := by
              rw [← (arithmeticExpander dv).rot_involutive (⟨u, hu⟩, d), hrot_p0]
            have hnot_c0 : ¬ (u₀ < p₁.1.1 ∨ (u₀ = p₁.1.1 ∧ t₀ < expLabelIdx p₁.2)) := by
              have hu1 : u = p₁.1.1 := congrArg (fun x => x.1.1) hp_eq
              have hd1 : d = p₁.2 := congrArg Prod.snd hp_eq
              have h1 : p₁.1.1 < u₀ ∨ (p₁.1.1 = u₀ ∧ expLabelIdx p₁.2 < t₀) := by
                rw [hu'_eq, ht'_eq, hu1, hd1] at hcond; exact hcond
              omega
            have htg_eq : target = p₁ := ite_eq_right hnot_c0
            exact htg (hp_eq.trans htg_eq.symm)
          simp only [List.count_cons, List.count_nil, hneE, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero, beq_iff_eq, hne1, hne2, Nat.le_refl]
        · simp [CSP.vars]
        · simp [CSP.vars]
      refine (hsum_eq_single (List.range dv) List.nodup_range _ target.1.1 (by
        intro u hu hne
        exact hsum_zero _ _ fun d _ => by
          have hle := hterm_le u (List.mem_range.1 hu) d
          have hneq : (⟨u, List.mem_range.1 hu⟩, d) ≠ target := fun h =>
            hne (congrArg (fun x => x.1.1) h)
          simp only [hneq, ↓reduceIte] at hle
          exact Nat.eq_zero_of_le_zero hle)).trans ?_
      refine (hsum_eq_single expLabels expLabels_nodup _ target.2 (by
        intro d _ hne
        have hle := hterm_le target.1.1 target.1.2 d
        have hneq : (target.1, d) ≠ target := fun h => hne (congrArg Prod.snd h)
        simp only [hneq, ↓reduceIte] at hle
        exact Nat.eq_zero_of_le_zero hle)).trans ?_
      have hle := hterm_le target.1.1 target.1.2 target.2
      simpa using hle
    · -- `u₀ ≥ dv` or `t₀ ≥ expDegree`: count is `0 ≤ 1`.
      rw [hsum_zero _ _ fun u hu => hsum_zero _ _ fun d _ => by
        have hu_lt : u < dv := List.mem_range.1 hu
        have hrot0 := arithmeticExpanderRotate_eq dv ⟨u, hu_lt⟩ d
        split_ifs
        · rw [eqGadget_vars, hw_eq]
          have hne1 : occVar v₀ u (expLabelIdx d) ≠ occVar v₀ u₀ t₀ := fun h => by
            obtain ⟨-, hu_eq, ht_eq⟩ := occVar_inj h
            exact hvalid ⟨hu_eq ▸ hu_lt, ht_eq ▸ expLabelIdx_lt d⟩
          have hne2 : occVar v₀ (arithmeticExpanderRotate ((varOccs F v₀).length, u, d)).1
              (expLabelIdx (arithmeticExpanderRotate ((varOccs F v₀).length, u, d)).2) ≠
              occVar v₀ u₀ t₀ := fun h => by
            obtain ⟨-, h1, h2⟩ := occVar_inj h
            have hlt1 : (arithmeticExpanderRotate (dv, u, d)).1 < dv := by
              rw [congrArg Prod.fst hrot0]
              exact ((arithmeticExpander dv).rot (⟨u, hu_lt⟩, d)).1.2
            exact hvalid ⟨h1 ▸ hlt1, h2 ▸ expLabelIdx_lt _⟩
          have hneE (s : ℕ) : (expVar v₀ u (expLabelIdx d) s == occVar v₀ u₀ t₀) = false :=
            beq_eq_false_iff_ne.2 (occVar_ne_expVar _ _ _ _ _ _ _).symm
          simp only [List.count_cons, List.count_nil, hneE, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero, beq_iff_eq, hne1, hne2]
        · simp [CSP.vars]]
      exact Nat.zero_le 1
  · simp only [htag0, ↓reduceIte]
    by_cases htag2 : (Nat.unpair w).1 = 2
    · -- Tag 2 (`expVar v₀ u₀ t₀ s₀`): appears at most twice (in its unique gadget).
      set v₀ := (Nat.unpair (Nat.unpair w).2).1
      set u₀ := (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).1
      set t₀ := (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).2).1
      set s₀ := (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).2).2
      have hw_eq : w = expVar v₀ u₀ t₀ s₀ := by
        unfold expVar; simp only [v₀, u₀, t₀, s₀, Nat.pair_unpair, ← htag2]
      have hinner (v u : ℕ) (d : ExpLabel) :
          (if u < (arithmeticExpanderRotate ((varOccs F v).length, u, d)).1 ∨
            (u = (arithmeticExpanderRotate ((varOccs F v).length, u, d)).1 ∧
              expLabelIdx d < expLabelIdx (arithmeticExpanderRotate ((varOccs F v).length, u,
                d)).2) then
            eqGadget (occVar v u (expLabelIdx d))
              (occVar v (arithmeticExpanderRotate ((varOccs F v).length, u, d)).1
                (expLabelIdx (arithmeticExpanderRotate ((varOccs F v).length, u, d)).2))
              (expVar v u (expLabelIdx d) 0) (expVar v u (expLabelIdx d) 1)
              (expVar v u (expLabelIdx d) 2) (expVar v u (expLabelIdx d) 3)
              (expVar v u (expLabelIdx d) 4)
          else []).vars.count w ≤ if v = v₀ ∧ u = u₀ ∧ expLabelIdx d = t₀ then 2 else 0 := by
        split_ifs with hcond hm
        · obtain ⟨rfl, rfl, ht⟩ := hm
          rw [eqGadget_vars, hw_eq]
          have hneO (a b c : ℕ) : (occVar a b c == expVar v₀ u₀ t₀ s₀) = false :=
            beq_eq_false_iff_ne.2 (occVar_ne_expVar _ _ _ _ _ _ _)
          simp only [List.count_cons, List.count_nil, hneO, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero, Nat.zero_add, beq_iff_eq]
          have hEq (a : ℕ) : (expVar v₀ u₀ (expLabelIdx d) a = expVar v₀ u₀ t₀ s₀) ↔ a = s₀ :=
            ⟨fun h => (expVar_inj h).2.2.2, fun h => by rw [h, ht]⟩
          simp only [hEq]
          rcases s₀ with _ | _ | _ | _ | _ | s₀ <;> simp
        · rw [eqGadget_vars, hw_eq]
          have hneO (a b c : ℕ) : (occVar a b c == expVar v₀ u₀ t₀ s₀) = false :=
            beq_eq_false_iff_ne.2 (occVar_ne_expVar _ _ _ _ _ _ _)
          have hneE (a : ℕ) : (expVar v u (expLabelIdx d) a == expVar v₀ u₀ t₀ s₀) = false :=
            beq_eq_false_iff_ne.2 fun h =>
              let ⟨h1, h2, h3, _⟩ := expVar_inj h
              hm ⟨h1, h2, h3⟩
          simp only [List.count_cons, List.count_nil, hneO, hneE, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero, Nat.le_refl]
        · simp [CSP.vars]
        · simp [CSP.vars]
      refine (hsum_eq_single F.distinctVars (distinctVars_nodup F) _ v₀ (by
        intro v _ hne
        exact hsum_zero _ _ fun u _ => hsum_zero _ _ fun d _ => by
          have hi := hinner v u d; simp only [hne, false_and, ↓reduceIte] at hi; omega)).trans ?_
      refine (hsum_eq_single (List.range (varOccs F v₀).length) List.nodup_range _ u₀ (by
        intro u _ hne
        exact hsum_zero _ _ fun d _ => by
          have hi := hinner v₀ u d
          simp only [hne, false_and, and_false, ↓reduceIte] at hi; omega)).trans ?_
      let d₀ := expLabelEquiv.symm
        ⟨t₀ % expDegree, Nat.mod_lt _ (by have := two_le_expDegree; omega)⟩
      refine (hsum_eq_single expLabels expLabels_nodup _ d₀ (by
        intro d _ hne
        have hi := hinner v₀ u₀ d
        have hnt : expLabelIdx d ≠ t₀ := by
          intro heq; apply hne; apply expLabelIdx_injective
          have hidx : expLabelIdx d₀ = t₀ % expDegree := expLabelIdx_symm _
          rw [hidx, ← heq, Nat.mod_eq_of_lt (expLabelIdx_lt d)]
        simp only [hnt, and_false, ↓reduceIte] at hi; omega)).trans ?_
      have hi := hinner v₀ u₀ d₀
      exact hi.trans (by split_ifs <;> omega)
    · -- Tags other than 0 and 2 (`cycVar` or tag ≥ 3): never appear in `stage1Expanders`.
      rw [hsum_zero _ _ fun v _ => hsum_zero _ _ fun u _ => hsum_zero _ _ fun d _ => by
        split_ifs
        · rw [eqGadget_vars]
          have hneO (a b c : ℕ) : (occVar a b c == w) = false := beq_eq_false_iff_ne.2 fun h => by
            have := congrArg (fun x => (Nat.unpair x).1) h
            simp [occVar] at this; exact htag0 this.symm
          have hneE (a b c s : ℕ) : (expVar a b c s == w) = false :=
            beq_eq_false_iff_ne.2 fun h => by
              have := congrArg (fun x => (Nat.unpair x).1) h
              simp [expVar] at this; exact htag2 this.symm
          simp only [List.count_cons, List.count_nil, hneO, hneE, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero]
        · simp [CSP.vars]]
      exact Nat.zero_le 2

/-- Every variable in `expanderRegularize F` occurs at most `4` times. -/
theorem count_vars_expanderRegularize_le_four (F : CSP Bool ℕ) (w : ℕ) :
    (expanderRegularize F).vars.count w ≤ 4 := by
  have hv : (expanderRegularize F).vars =
      (stage1Orig F).vars ++ (stage1Cycles F).vars ++ (stage1Expanders F).vars := by
    simp [expanderRegularize, CSP.vars, List.flatMap_append]
  rw [hv, List.count_append, List.count_append]
  have h1 := count_vars_stage1Orig_le F w
  have h2 := count_stage1Cycles_le F w
  have h3 := count_stage1Expanders_le F w
  by_cases htag : (Nat.unpair w).1 = 0
  · simp [htag] at h3; omega
  · have h1_zero : (stage1Orig F).vars.count w = 0 := by
      rw [List.count_eq_zero]
      intro hw
      simp only [stage1Orig, CSP.vars, List.mem_flatMap, List.mem_map] at hw
      obtain ⟨e, ⟨⟨c, i⟩, _, rfl⟩, hw'⟩ := hw
      simp only [List.mem_map] at hw'
      obtain ⟨⟨v, j⟩, _, hvw⟩ := hw'
      rw [← hvw] at htag
      simp [occVar] at htag
    simp [htag] at h3; omega

end Papers.toc_v021a010
