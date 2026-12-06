module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Chaplick, Grzegorz Gutowski, Tomasz
   Krawczyk, "A Note on the Complexity of Defensive Domination", arXiv:2504.14390,
   https://arxiv.org/abs/2504.14390, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.35. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14390.CliqueNodeDeletion
public import Papers.arxiv_2504_14390.MainReductionGadget

import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Choose.Basic

/-!
# `Σ₂ᵖ`-Completeness of Defensive Domination (Section 2, Theorem 1)

Formalizes **Theorem 1** (`defensive_domination.tex:193, 373`) and Section 2
(`defensive_domination.tex:195–212, 260–373`) of *A Note on the Complexity of Defensive Domination*
(`arXiv:2504.14390`), proving under standard Lean axioms on canonical `Cslib.Complexity` carriers
that both `DefensiveDominatingSet` and `DefensiveDominatingMultiset` are `Σ₂ᵖ`-complete. Also proves
a concrete witness on `(K₆, s = 1, t = 4)` recording the two-unit defense-budget adjustment between
`4(n + s) + n t - (t - 1)` (`defensive_domination.tex:281`) and `4(n + s) + n t - (t + 1)`
(`defensive_domination.tex:306, 348`).

## Main definitions

* `cndToDefensiveDom`: simultaneous polynomial-time many-one reduction from `CliqueNodeDeletion` to
  both `DefensiveDominatingSet` and `DefensiveDominatingMultiset`
  (`defensive_domination.tex:270–298`).
* `sec2GadgetWithBudget`, `completeSixGraph`: direct Section 2 gadget constructor with explicit
  defense budget `ℓ` (setting `|I₃| = k + ℓ`) and the six-vertex complete graph `K₆`.

## Main results

* `defensiveDominatingSet_mem_SigmaP`, `defensiveDominatingMultiset_mem_SigmaP`: `Σ₂ᵖ` membership
  of both problems (`defensive_domination.tex:195–212`).
* `cndToDefensiveDom_mem_set_iff`, `cndToDefensiveDom_mem_multiset_iff`,
  `computableInPolyTime_cndToDefensiveDom`: correctness and polynomial-time computability of the
  Section 2 reduction (`defensive_domination.tex:299–373`).
* `defensiveDominatingSet_sigmaPComplete`, `defensiveDominatingMultiset_sigmaPComplete`:
  **Theorem 1** (`defensive_domination.tex:193, 373`).
* `defensiveDominating_star_witness`: non-degenerate positive, negative, and separation witness on
  `K_{1, 3}` with attack size `k = 2`.
* `sec2Gadget_paperDefenseBudget_hypotheses_witness`,
  `sec2Gadget_paperDefenseBudget_counterexample`: verified witness on `(K₆, s = 1, t = 4)` showing
  that the negative instance `(K₆, 1, 4) ∉ cliqueNodeDeletion` satisfies all standing hypotheses of
  Section 2 and admits a `7`-defensive dominating set of size `49 = 4(6 + 1) + 6 · 4 - (4 - 1)` in
  `G'`, whereas no `7`-defensive dominating multiset of size `47 = 4(6 + 1) + 6 · 4 - (4 + 1)`
  exists.
-/

public section

namespace Papers.arxiv_2504_14390

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Polynomial-time combinator helpers -/

private theorem polyOfEq {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f eA eB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g eA eB := (funext h) ▸ hf

private theorem polyBoolIte {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {c : α → Bool} {t e : α → β} (hc : ComputableInPolyTime c eA encBool)
    (ht : ComputableInPolyTime t eA eB) (he : ComputableInPolyTime e eA eB) :
    ComputableInPolyTime (fun x => if c x = true then t x else e x) eA eB :=
  polyOfEq (ComputableInPolyTime.ite (c := fun x => c x = true)
    (polyOfEq hc fun x => by simp) ht he) fun x => by simp

private theorem polyRangeMap {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {n : α → ℕ} {f : α → ℕ → β} (hn : ComputableInPolyTime n eA encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encPair eA encUnary) eB) :
    ComputableInPolyTime (fun x => (List.range (n x)).map (f x)) eA (encList eB) :=
  mapWithInput (range.comp hn) hf

private theorem polyRangeFlatMap {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {n : α → ℕ} {f : α → ℕ → List β} (hn : ComputableInPolyTime n eA encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encPair eA encUnary) (encList eB)) :
    ComputableInPolyTime (fun x => (List.range (n x)).flatMap (f x)) eA (encList eB) :=
  flatMapWithInput (range.comp hn) hf

private theorem polyBinLe {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f eA encNat) (hg : ComputableInPolyTime g eA encNat) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) eA encBool :=
  polyOfEq (bool_not.comp (binary_lt' hg hf)) fun x => by
    by_cases h : g x < f x
    · have : ¬ f x ≤ g x := not_le.mpr h; simp [h, this]
    · have : f x ≤ g x := not_lt.mp h; simp [h, this]

private theorem polyBinEq {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f eA encNat) (hg : ComputableInPolyTime g eA encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) eA encBool :=
  polyOfEq ((polyBinLe hf hg).bool_and' (polyBinLe hg hf)) fun x =>
    Bool.eq_iff_iff.mpr (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => Nat.le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩)

private theorem polyUnaryNe {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f eA encUnary) (hg : ComputableInPolyTime g eA encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≠ g x)) eA encBool :=
  polyOfEq (bool_not.comp (decide_eq' hf hg)) fun x => by
    by_cases h : f x = g x <;> simp [h]

/-! ### 2. `Σ₂ᵖ` membership of `DefensiveDominatingSet` and `DefensiveDominatingMultiset` -/

private def selBits (vs : List ℕ) (w : List Bool) : List ℕ :=
  ((List.range vs.length).filter fun i => w.getD i false).map fun i => vs.getD i 0

private theorem mem_selBits {vs : List ℕ} {w : List Bool} {v : ℕ} :
    v ∈ selBits vs w ↔ ∃ (i : ℕ) (hi : i < vs.length), w.getD i false = true ∧ vs[i] = v := by
  simp only [selBits, List.mem_map, List.mem_filter, List.mem_range]
  refine ⟨fun ⟨i, ⟨hi, hw⟩, hv⟩ => ⟨i, hi, hw, by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hv⟩,
    fun ⟨i, hi, hw, hv⟩ => ⟨i, ⟨hi, hw⟩, by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hv⟩⟩

private theorem selBits_sub {G : Graph} (w : List Bool) :
    ∀ v ∈ selBits G.distinctVertices w, v ∈ G.vertices := fun v hv => by
  obtain ⟨i, hi, _, rfl⟩ := mem_selBits.mp hv
  exact G.mem_distinctVertices.mp (List.getElem_mem hi)

private theorem nodup_selBits {vs : List ℕ} (hnd : vs.Nodup) (w : List Bool) :
    (selBits vs w).Nodup := by
  refine (List.nodup_range.filter _).map_on fun i hi j hj heq => ?_
  have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
  have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem hj', Option.getD_some] at heq
  exact (List.Nodup.getElem_inj_iff hnd).mp heq

private theorem exists_selBits_finset (G : Graph) (S : Finset {v // v ∈ G.vertices}) :
    ∃ w : List Bool, w.length = G.distinctVertices.length ∧
      (selBits G.distinctVertices w).toFinset.subtype (· ∈ G.vertices) = S ∧
      (selBits G.distinctVertices w).length = S.card := by
  classical
  let vs := G.distinctVertices
  let Sm : Finset ℕ := S.map (.subtype _)
  let w : List Bool := (List.range vs.length).map fun i => decide (vs.getD i 0 ∈ Sm)
  have hw_len : w.length = vs.length := by simp [w]
  have hset : (selBits vs w).toFinset.subtype (· ∈ G.vertices) = S := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_subtype, List.mem_toFinset, mem_selBits]
    constructor
    · rintro ⟨i, hi, hwi, rfl⟩
      have hget : vs.getD i 0 = vs[i] := by simp [List.getD_eq_getElem?_getD, hi]
      have hw' : w[i]'(hw_len ▸ hi) = true := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hw_len ▸ hi)] using hwi
      simp only [w, List.getElem_map, List.getElem_range, hget, decide_eq_true_eq] at hw'
      obtain ⟨u', hu', he⟩ := Finset.mem_map.mp hw'
      have he' : u' = ⟨vs[i], G.mem_distinctVertices.mp (List.getElem_mem hi)⟩ := Subtype.ext he
      exact he' ▸ hu'
    · intro huS
      have hum : u ∈ vs := G.mem_distinctVertices.mpr hu
      have hi : vs.idxOf u < vs.length := List.idxOf_lt_length_of_mem hum
      refine ⟨vs.idxOf u, hi, ?_, List.getElem_idxOf hi⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hw_len ▸ hi), Option.getD_some]
      simp only [w, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_idxOf hi, decide_eq_true_eq]
      exact Finset.mem_map.mpr ⟨⟨u, hu⟩, huS, rfl⟩
  refine ⟨w, hw_len, hset, ?_⟩
  rw [← hset, card_subtype_toFinset_eq_length (nodup_selBits G.nodup_distinctVertices w)
    (selBits_sub w)]

private theorem polySelBits {α : Type} {eA : α ↪ List Bool} {vs : α → List ℕ} {w : α → List Bool}
    (hvs : ComputableInPolyTime vs eA (encList encNat))
    (hw : ComputableInPolyTime w eA encBits) :
    ComputableInPolyTime (fun a => selBits (vs a) (w a)) eA (encList encNat) :=
  mapWithInput (f := fun a i => (vs a).getD i 0)
    (filterWithInput (test := fun a i => (w a).getD i false)
      (range.comp ((length_list encNat).comp hvs))
      (bitsGetDWithInput (hw.comp (fst eA encUnary)) (snd eA encUnary) false))
    (listGetDWithInput (hvs.comp (fst eA encUnary)) (snd eA encUnary) 0)

private theorem polyInClosedNbrFilterLen {α : Type} {eA : α ↪ List Bool}
    {g : α → Graph} {D A : α → List ℕ}
    (hg : ComputableInPolyTime g eA encGraph)
    (hD : ComputableInPolyTime D eA (encList encNat))
    (hA : ComputableInPolyTime A eA (encList encNat)) :
    ComputableInPolyTime (fun x => ((D x).filter (inClosedNbrBool (g x) (A x))).length)
      eA encUnary :=
  (length_list encNat).comp (filterWithInput (test := fun x d => inClosedNbrBool (g x) (A x) d) hD
    (anyWithInput (test := fun (q : α × ℕ) a => decide (q.2 = a) || (g q.1).adjBool a q.2)
      (hA.comp (fst eA encNat))
      ((polyBinEq ((snd eA encNat).comp (fst (encPair eA encNat) encNat))
          (snd (encPair eA encNat) encNat)).bool_or'
        (Graph.computableInPolyTime_adjBool_comp
          (hg.comp ((fst eA encNat).comp (fst (encPair eA encNat) encNat)))
          (snd (encPair eA encNat) encNat)
          ((snd eA encNat).comp (fst (encPair eA encNat) encNat))))))

private def ddSetCheck (x : DefensiveDomInstance) (w₁ w₂ : List Bool) : Bool :=
  let vs := x.graph.distinctVertices
  let D := selBits vs w₁
  let A := selBits vs w₂
  decide (1 ≤ x.attackSize) && decide (1 ≤ x.defenseSize) && decide (D.length ≤ x.defenseSize) &&
    !(decide (A.length ≤ x.attackSize) &&
      decide ((D.filter (inClosedNbrBool x.graph A)).length < A.length))

/-- `DefensiveDominatingSet` belongs to `Σ₂ᵖ` (`defensive_domination.tex:195–212`). -/
theorem defensiveDominatingSet_mem_SigmaP :
    defensiveDominatingSet ∈ SigmaP 2 encDefensiveDom := by
  let eP := encPair encDefensiveDom encBits
  let N₁ : DefensiveDomInstance → ℕ := fun x => x.graph.distinctVertices.length
  let N₂ : DefensiveDomInstance × List Bool → ℕ := fun p => p.1.graph.distinctVertices.length
  have hN₁ : ComputableInPolyTime N₁ encDefensiveDom encUnary :=
    (length_list encNat).comp (by fun_prop)
  have hN₂ : ComputableInPolyTime N₂ eP encUnary := hN₁.comp (fst _ _)
  let L : Set (DefensiveDomInstance × List Bool) :=
    {q | ddSetCheck q.1 (q.2.take (N₁ q.1)) (q.2.drop (N₁ q.1)) = true}
  have hL_P : L ∈ P eP := by
    refine ⟨fun q => ddSetCheck q.1 (q.2.take (N₁ q.1)) (q.2.drop (N₁ q.1)), ?_, fun _ => Iff.rfl⟩
    have hb := ComputableInPolyTime.unary_to_binary
    have hx := fst encDefensiveDom encBits
    have hG := encDefensiveDom_graph_polyTime hx
    have hk := encDefensiveDom_attackSize_polyTime hx
    have hℓ := encDefensiveDom_defenseSize_polyTime hx
    have hvs : ComputableInPolyTime (fun q : DefensiveDomInstance × List Bool =>
        q.1.graph.distinctVertices) eP (encList encNat) := by fun_prop
    have hw₁ : ComputableInPolyTime (fun q : DefensiveDomInstance × List Bool =>
        q.2.take (N₁ q.1)) eP encBits := by dsimp only [N₁]; fun_prop
    have hw₂ : ComputableInPolyTime (fun q : DefensiveDomInstance × List Bool =>
        q.2.drop (N₁ q.1)) eP encBits := by dsimp only [N₁]; fun_prop
    have hD := polySelBits hvs hw₁
    have hA := polySelBits hvs hw₂
    have hAlen := hb.comp ((length_list encNat).comp hA)
    have hcnt := hb.comp (polyInClosedNbrFilterLen hG hD hA)
    exact ((((polyBinLe (const 1) hk).bool_and' (polyBinLe (const 1) hℓ)).bool_and'
      (polyBinLe (hb.comp ((length_list encNat).comp hD)) hℓ)).bool_and'
      (bool_not.comp ((polyBinLe hAlen hk).bool_and' (binary_lt' hcnt hAlen))))
  have hL_Pi1 : L ∈ PiP 1 eP := PiP_mono (Nat.zero_le 1) (by change L ∈ PiP 0 eP; rwa [PiP_zero])
  have hC_Sig2 : {p : DefensiveDomInstance × List Bool |
      ∀ u : List Bool, u.length = N₂ p → (p.1, p.2 ++ u) ∈ L} ∈ SigmaP 2 eP :=
    PiP_subset_SigmaP_succ 1 (mem_PiP_of_forall_append (le_refl 1) hN₂ hL_Pi1)
  convert mem_SigmaP_of_exists_length (N := N₁) (by omega : 1 ≤ 2) hN₁ hC_Sig2 using 1
  ext x
  simp only [mem_defensiveDominatingSet_iff, isDefensiveDominatingSet_iff_hall, L]
  constructor
  · rintro ⟨hk, hℓ, D, hDcard, hhall⟩
    obtain ⟨w₁, hw₁, hDeq, hDlen⟩ := exists_selBits_finset x.graph D
    refine ⟨w₁, hw₁, fun w₂ _ => ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [List.take_append_of_le_length hw₁.ge, List.take_of_length_le hw₁.le,
      List.drop_append_of_le_length hw₁.ge, List.drop_of_length_le hw₁.le, List.nil_append]
    simp only [ddSetCheck, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    rw [or_iff_not_imp_left, not_not]
    refine ⟨⟨⟨hk, hℓ⟩, hDlen.trans_le hDcard⟩, fun hAk => ?_⟩
    set Al := selBits x.graph.distinctVertices w₂
    have hAc : (Al.toFinset.subtype (· ∈ x.graph.vertices)).card = Al.length :=
      card_subtype_toFinset_eq_length (nodup_selBits x.graph.nodup_distinctVertices w₂)
        (selBits_sub w₂)
    rw [← setCount_closedNbr_eq_filter_length (nodup_selBits x.graph.nodup_distinctVertices w₁)
      (selBits_sub w₁) (selBits_sub w₂), hDeq, ← hAc]
    exact hhall _ (hAc.trans_le hAk)
  · rintro ⟨w₁, hw₁, hall⟩
    have h0 := hall (List.replicate (N₁ x) false) (List.length_replicate ..)
    simp only [Set.mem_ofPred_eq] at h0
    rw [List.take_append_of_le_length hw₁.ge, List.take_of_length_le hw₁.le] at h0
    simp only [ddSetCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
    set Dl := selBits x.graph.distinctVertices w₁
    refine ⟨h0.1.1.1, h0.1.1.2, Dl.toFinset.subtype (· ∈ x.graph.vertices),
      (card_subtype_toFinset_eq_length (nodup_selBits x.graph.nodup_distinctVertices w₁)
        (selBits_sub w₁)).trans_le h0.1.2, fun A hAk => ?_⟩
    obtain ⟨w₂, hw₂, hAeq, hAlen⟩ := exists_selBits_finset x.graph A
    have hA := hall w₂ hw₂
    change ddSetCheck _ _ _ = true at hA
    rw [List.take_append_of_le_length hw₁.ge, List.take_of_length_le hw₁.le,
      List.drop_append_of_le_length hw₁.ge, List.drop_of_length_le hw₁.le, List.nil_append] at hA
    simp only [ddSetCheck, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hA
    rw [or_iff_not_imp_left, not_not] at hA
    rw [← hAeq, setCount_closedNbr_eq_filter_length
      (nodup_selBits x.graph.nodup_distinctVertices w₁) (selBits_sub w₁) (selBits_sub w₂),
      hAeq, ← hAlen]
    exact hA.2 (hAlen.trans_le hAk)

private def repVerts (vs : List ℕ) : List ℕ :=
  (List.range vs.length).flatMap fun i => (List.range vs.length).map fun _ => vs.getD i 0

private theorem length_repVerts (vs : List ℕ) : (repVerts vs).length = vs.length * vs.length := by
  simp [repVerts, List.length_flatMap]

private theorem multisetCount_vertexMultisetOfList_eq_filter_length {G : Graph} {Dl Al : List ℕ}
    (hDV : ∀ d ∈ Dl, d ∈ G.vertices) (hAV : ∀ a ∈ Al, a ∈ G.vertices) :
    multisetCount (vertexMultisetOfList G Dl)
      (closedNbrFinset G.induced (Al.toFinset.subtype (· ∈ G.vertices))) =
      (Dl.filter (inClosedNbrBool G Al)).length := by
  classical
  let S := closedNbrFinset G.induced (Al.toFinset.subtype (· ∈ G.vertices))
  have hiff : ∀ (d : ℕ) (hd : d ∈ G.vertices),
      inClosedNbrBool G Al d = true ↔ (⟨d, hd⟩ : {v // v ∈ G.vertices}) ∈ S := fun d hd => by
    simp only [S, inClosedNbrBool_eq_true_iff, mem_closedNbrFinset, Finset.mem_subtype,
      List.mem_toFinset]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, hAV a ha⟩, ha, h.imp Subtype.ext id⟩,
      fun ⟨a, ha, h⟩ => ⟨a.1, ha, h.imp (congrArg Subtype.val) id⟩⟩
  rw [multisetCount_eq_sum]
  simp only [count_vertexMultisetOfList]
  induction Dl with
  | nil => simp
  | cons d ds ih =>
    have hd : d ∈ G.vertices := hDV d List.mem_cons_self
    have hds : ∀ u ∈ ds, u ∈ G.vertices := fun u hu => hDV u (List.mem_cons_of_mem d hu)
    have hstep : (∑ x ∈ S, (d :: ds).count x.1) =
        (∑ x ∈ S, ds.count x.1) + (if (⟨d, hd⟩ : {v // v ∈ G.vertices}) ∈ S then 1 else 0) := by
      simp only [List.count_cons, Finset.sum_add_distrib, beq_iff_eq]
      congr 1
      have heq : ∀ x : {v // v ∈ G.vertices}, (d = x.1) ↔ (⟨d, hd⟩ = x) :=
        fun x => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
      simp [heq]
    rw [hstep, ih hds, List.filter_cons]
    by_cases hb : inClosedNbrBool G Al d = true
    · simp [hb, (hiff d hd).mp hb, add_comm]
    · have hnot : (⟨d, hd⟩ : {v // v ∈ G.vertices}) ∉ S := fun h => hb ((hiff d hd).mpr h)
      simp [hb, hnot]

private def ddMsetCheck (x : DefensiveDomInstance) (w₁ w₂ : List Bool) : Bool :=
  let vs := x.graph.distinctVertices
  let D := selBits (repVerts vs) w₁
  let A := selBits vs w₂
  decide (1 ≤ x.attackSize) && decide (1 ≤ x.defenseSize) && decide (D.length ≤ x.defenseSize) &&
    !(decide (A.length ≤ x.attackSize) &&
      decide ((D.filter (inClosedNbrBool x.graph A)).length < A.length))

/-- `DefensiveDominatingMultiset` belongs to `Σ₂ᵖ` (`defensive_domination.tex:195–212`).
Because every attack has cardinality at most `|V(G)|`, capping each vertex's defender multiplicity
at `|V(G)|` preserves both the defense-size bound and defensive domination, yielding a
polynomial-length certificate. -/
theorem defensiveDominatingMultiset_mem_SigmaP :
    defensiveDominatingMultiset ∈ SigmaP 2 encDefensiveDom := by
  classical
  let eP := encPair encDefensiveDom encBits
  let N₁ : DefensiveDomInstance → ℕ := fun x =>
    x.graph.distinctVertices.length * x.graph.distinctVertices.length
  let N₂ : DefensiveDomInstance × List Bool → ℕ := fun p => p.1.graph.distinctVertices.length
  have hn₀ : ComputableInPolyTime (fun x : DefensiveDomInstance => x.graph.distinctVertices.length)
      encDefensiveDom encUnary := (length_list encNat).comp (by fun_prop)
  have hN₁ : ComputableInPolyTime N₁ encDefensiveDom encUnary := unary_mul.comp (hn₀.prod hn₀)
  have hN₂ : ComputableInPolyTime N₂ eP encUnary := hn₀.comp (fst _ _)
  let L : Set (DefensiveDomInstance × List Bool) :=
    {q | ddMsetCheck q.1 (q.2.take (N₁ q.1)) (q.2.drop (N₁ q.1)) = true}
  have hL_P : L ∈ P eP := by
    refine ⟨fun q => ddMsetCheck q.1 (q.2.take (N₁ q.1)) (q.2.drop (N₁ q.1)), ?_, fun _ => Iff.rfl⟩
    have hb := ComputableInPolyTime.unary_to_binary
    have hx := fst encDefensiveDom encBits
    have hG := encDefensiveDom_graph_polyTime hx
    have hk := encDefensiveDom_attackSize_polyTime hx
    have hℓ := encDefensiveDom_defenseSize_polyTime hx
    have hvs : ComputableInPolyTime (fun q : DefensiveDomInstance × List Bool =>
        q.1.graph.distinctVertices) eP (encList encNat) := by fun_prop
    have hnP := (length_list encNat).comp hvs
    have hrep : ComputableInPolyTime (fun q : DefensiveDomInstance × List Bool =>
        repVerts q.1.graph.distinctVertices) eP (encList encNat) :=
      polyRangeFlatMap hnP (polyRangeMap (hnP.comp (fst eP encUnary))
        (listGetDWithInput (hvs.comp ((fst eP encUnary).comp (fst _ encUnary)))
          ((snd eP encUnary).comp (fst _ encUnary)) 0))
    have hw₁ : ComputableInPolyTime (fun q : DefensiveDomInstance × List Bool =>
        q.2.take (N₁ q.1)) eP encBits := by dsimp only [N₁]; fun_prop
    have hw₂ : ComputableInPolyTime (fun q : DefensiveDomInstance × List Bool =>
        q.2.drop (N₁ q.1)) eP encBits := by dsimp only [N₁]; fun_prop
    have hD := polySelBits hrep hw₁
    have hA := polySelBits hvs hw₂
    have hAlen := hb.comp ((length_list encNat).comp hA)
    have hcnt := hb.comp (polyInClosedNbrFilterLen hG hD hA)
    exact ((((polyBinLe (const 1) hk).bool_and' (polyBinLe (const 1) hℓ)).bool_and'
      (polyBinLe (hb.comp ((length_list encNat).comp hD)) hℓ)).bool_and'
      (bool_not.comp ((polyBinLe hAlen hk).bool_and' (binary_lt' hcnt hAlen))))
  have hL_Pi1 : L ∈ PiP 1 eP := PiP_mono (Nat.zero_le 1) (by change L ∈ PiP 0 eP; rwa [PiP_zero])
  have hC_Sig2 : {p : DefensiveDomInstance × List Bool |
      ∀ u : List Bool, u.length = N₂ p → (p.1, p.2 ++ u) ∈ L} ∈ SigmaP 2 eP :=
    PiP_subset_SigmaP_succ 1 (mem_PiP_of_forall_append (le_refl 1) hN₂ hL_Pi1)
  convert mem_SigmaP_of_exists_length (N := N₁) (by omega : 1 ≤ 2) hN₁ hC_Sig2 using 1
  ext x
  simp only [mem_defensiveDominatingMultiset_iff, isDefensiveDominatingMultiset_iff_hall,
    L]
  let vs := x.graph.distinctVertices
  let n := vs.length
  have hrep_sub : ∀ w : List Bool, ∀ d ∈ selBits (repVerts vs) w, d ∈ x.graph.vertices :=
    fun w d hd => by
      obtain ⟨idx, hidx, _, rfl⟩ := mem_selBits.mp hd
      have hm : (repVerts vs)[idx] ∈ repVerts vs := List.getElem_mem hidx
      simp only [repVerts, List.mem_flatMap, List.mem_map, List.mem_range] at hm
      obtain ⟨i, hi, _, _, he⟩ := hm
      change _ = (repVerts vs)[idx] at he
      rw [← he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact x.graph.mem_distinctVertices.mp (List.getElem_mem hi)
  constructor
  · rintro ⟨hk, hℓ, D, hDcard, hhall⟩
    let cap : ℕ → ℕ := fun i =>
      if hi : i < n then min (D.count ⟨vs[i], x.graph.mem_distinctVertices.mp
        (List.getElem_mem hi)⟩) n else 0
    let w₁ : List Bool := (List.range n).flatMap fun i =>
      (List.range n).map fun r => decide (r < cap i)
    have hw₁ : w₁.length = N₁ x := by simp [w₁, N₁, n, vs, List.length_flatMap]
    -- Show selBits (repVerts vs) w₁ = (List.range n).flatMap fun i => List.replicate (cap i) vs[i]
    have hget_pair : ∀ i < n, ∀ r < n,
        (repVerts vs).getD (i * n + r) 0 = vs.getD i 0 ∧
        w₁.getD (i * n + r) false = decide (r < cap i) := fun i hi r hr => by
      have hflat : ∀ {β : Type} (d : β) (f : ℕ → ℕ → β),
          ((List.range n).flatMap fun a => (List.range n).map (f a)).getD (i * n + r) d =
          f i r := fun d f => by
        have hsplit : List.range n = List.range i ++ (i :: (List.range (n - (i + 1))).map
            (i + 1 + ·)) := by
          have hn_eq : n = (i + 1) + (n - (i + 1)) := by omega
          conv_lhs => rw [hn_eq, List.range_add, List.range_succ, List.append_assoc]
          rfl
        have hf_eq : ((List.range n).flatMap fun a => (List.range n).map (f a)) =
            ((List.range i).flatMap fun a => (List.range n).map (f a)) ++
              ((List.range n).map (f i) ++
                ((List.range (n - (i + 1))).map (i + 1 + ·)).flatMap
                  fun a => (List.range n).map (f a)) := by
          exact (congrArg (List.flatMap fun a => (List.range n).map (f a)) hsplit).trans
            (by rw [List.flatMap_append, List.flatMap_cons])
        rw [hf_eq]
        have hlen1 : ((List.range i).flatMap fun a => (List.range n).map (f a)).length = i * n := by
          simp [List.length_flatMap]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1,
          show i * n + r - i * n = r by omega,
          List.getElem?_append_left (by simp [hr]),
          List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
      exact ⟨hflat 0 fun a _ => vs.getD a 0, hflat false fun a b => decide (b < cap a)⟩
    set Dl := selBits (repVerts vs) w₁
    have hcount_Dl : ∀ (i : ℕ) (hi : i < n),
        (vertexMultisetOfList x.graph Dl).count
          ⟨vs[i], x.graph.mem_distinctVertices.mp (List.getElem_mem hi)⟩ = cap i := fun i hi => by
      rw [count_vertexMultisetOfList, List.count_eq_length_filter]
      have hfilt : (Dl.filter (· == vs[i])).length =
          (((List.range (n * n)).filter fun idx =>
            ((repVerts vs).getD idx 0 == vs[i]) && w₁.getD idx false)).length := by
        dsimp only [Dl, selBits]
        rw [List.filter_map, List.length_map, List.filter_filter, length_repVerts]
        rfl
      rw [hfilt]
      have hcap_le : cap i ≤ n := by simp only [cap, hi, ↓reduceDIte]; exact Nat.min_le_right _ _
      symm
      rw [← Fintype.card_fin (cap i), ← Finset.card_univ,
        ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      refine Finset.card_bij (fun (r : Fin (cap i)) _ => i * n + r.1)
        (fun r _ => by
          have hrn : r.1 < n := lt_of_lt_of_le r.2 hcap_le
          have hlt : i * n + r.1 < n * n := by
            calc i * n + r.1 < i * n + n := by omega
              _ = (i + 1) * n := by ring
              _ ≤ n * n := Nat.mul_le_mul_right n hi
          obtain ⟨h1, h2⟩ := hget_pair i hi r.1 hrn
          refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩)
          rw [h1, h2]; simp [r.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
        (fun r₁ _ r₂ _ he => Fin.ext (by omega))
        fun idx hidx => by
          obtain ⟨hlt, hcond⟩ := List.mem_filter.mp (List.mem_toFinset.mp hidx)
          rw [List.mem_range] at hlt
          have hn_pos : 0 < n := by omega
          let q := idx / n; let r := idx % n
          have hqr : q * n + r = idx := by rw [mul_comm]; exact Nat.div_add_mod idx n
          have hrn : r < n := Nat.mod_lt idx hn_pos
          have hqn : q < n := (Nat.div_lt_iff_lt_mul hn_pos).mpr hlt
          rw [← hqr] at hcond
          obtain ⟨h1, h2⟩ := hget_pair q hqn r hrn
          rw [h1, h2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqn, Option.getD_some] at hcond
          have hqi : q = i := (List.Nodup.getElem_inj_iff x.graph.nodup_distinctVertices).mp hcond.1
          subst hqi
          exact ⟨⟨r, hcond.2⟩, Finset.mem_univ _, hqr⟩
    have hD'_le : vertexMultisetOfList x.graph Dl ≤ D := by
      rw [Multiset.le_iff_count]
      intro ⟨v, hv⟩
      have hm := x.graph.mem_distinctVertices.mpr hv
      have hi : vs.idxOf v < n := List.idxOf_lt_length_of_mem hm
      have hveq : (⟨vs[vs.idxOf v], x.graph.mem_distinctVertices.mp (List.getElem_mem hi)⟩ :
          {v // v ∈ x.graph.vertices}) = ⟨v, hv⟩ := Subtype.ext (List.getElem_idxOf hi)
      rw [← hveq, hcount_Dl (vs.idxOf v) hi]
      simp only [cap, hi, ↓reduceDIte]; exact Nat.min_le_left _ _
    have hD'_count : ∀ u : {v // v ∈ x.graph.vertices},
        (vertexMultisetOfList x.graph Dl).count u = min (D.count u) n := fun ⟨v, hv⟩ => by
      have hm := x.graph.mem_distinctVertices.mpr hv
      have hi : vs.idxOf v < n := List.idxOf_lt_length_of_mem hm
      have hveq : (⟨vs[vs.idxOf v], x.graph.mem_distinctVertices.mp (List.getElem_mem hi)⟩ :
          {v // v ∈ x.graph.vertices}) = ⟨v, hv⟩ := Subtype.ext (List.getElem_idxOf hi)
      rw [← hveq, hcount_Dl (vs.idxOf v) hi]; simp only [cap, hi, ↓reduceDIte]
    have hDl_len : Dl.length ≤ x.defenseSize := by
      rw [← card_vertexMultisetOfList (hrep_sub w₁)]
      exact (Multiset.card_le_card hD'_le).trans hDcard
    refine ⟨w₁, hw₁, fun w₂ _ => ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [List.take_append_of_le_length hw₁.ge, List.take_of_length_le hw₁.le,
      List.drop_append_of_le_length hw₁.ge, List.drop_of_length_le hw₁.le, List.nil_append]
    simp only [ddMsetCheck, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    rw [or_iff_not_imp_left, not_not]
    refine ⟨⟨⟨hk, hℓ⟩, hDl_len⟩, fun hAk => ?_⟩
    set Al := selBits vs w₂
    let A := Al.toFinset.subtype (· ∈ x.graph.vertices)
    have hAc : A.card = Al.length :=
      card_subtype_toFinset_eq_length (nodup_selBits x.graph.nodup_distinctVertices w₂)
        (selBits_sub w₂)
    rw [← multisetCount_vertexMultisetOfList_eq_filter_length (hrep_sub w₁) (selBits_sub w₂), ← hAc]
    by_cases hbig : ∃ u ∈ closedNbrFinset x.graph.induced A, n ≤ D.count u
    · obtain ⟨u, huN, hun⟩ := hbig
      have hAn : A.card ≤ n := (Finset.card_le_univ A).trans (by
        rw [x.graph.card_vertexSubtype, ← x.graph.length_distinctVertices])
      calc A.card ≤ n := hAn
        _ = (vertexMultisetOfList x.graph Dl).count u := by
            rw [hD'_count u, Nat.min_eq_right hun]
        _ ≤ multisetCount (vertexMultisetOfList x.graph Dl)
            (closedNbrFinset x.graph.induced A) :=
            by
              rw [multisetCount_eq_sum]
              exact Finset.single_le_sum (f := fun v => (vertexMultisetOfList x.graph Dl).count v)
                (fun _ _ => Nat.zero_le _) huN
    · push Not at hbig
      have heq : multisetCount (vertexMultisetOfList x.graph Dl)
          (closedNbrFinset x.graph.induced A) =
          multisetCount D (closedNbrFinset x.graph.induced A) :=
        by
        simp only [multisetCount_eq_sum]
        exact Finset.sum_congr rfl fun u hu => by rw [hD'_count u, Nat.min_eq_left (hbig u hu).le]
      rw [heq]; exact hhall A (hAc.trans_le hAk)
  · rintro ⟨w₁, hw₁, hall⟩
    have h0 := hall (List.replicate n false) (List.length_replicate ..)
    simp only [Set.mem_ofPred_eq] at h0
    rw [List.take_append_of_le_length hw₁.ge, List.take_of_length_le hw₁.le] at h0
    simp only [ddMsetCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
    set Dl := selBits (repVerts vs) w₁
    refine ⟨h0.1.1.1, h0.1.1.2, vertexMultisetOfList x.graph Dl,
      (card_vertexMultisetOfList (hrep_sub w₁)).trans_le h0.1.2, fun A hAk => ?_⟩
    obtain ⟨w₂, hw₂, hAeq, hAlen⟩ := exists_selBits_finset x.graph A
    have hA := hall w₂ hw₂
    change ddMsetCheck _ _ _ = true at hA
    rw [List.take_append_of_le_length hw₁.ge, List.take_of_length_le hw₁.le,
      List.drop_append_of_le_length hw₁.ge, List.drop_of_length_le hw₁.le, List.nil_append] at hA
    simp only [ddMsetCheck, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hA
    rw [or_iff_not_imp_left, not_not] at hA
    rw [← hAeq, multisetCount_vertexMultisetOfList_eq_filter_length (hrep_sub w₁) (selBits_sub w₂),
      hAeq, ← hAlen]
    exact hA.2 (hAlen.trans_le hAk)

/-! ### 3. Transport of defensive domination and cliques across `Graph` isomorphisms -/

private theorem graphIso_defensiveDomSet {V W : Type} [Finite V] [Finite W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) (k ℓ : ℕ) :
    (∃ D : Finset V, D.card ≤ ℓ ∧ IsDefensiveDominatingSet G k D) ↔
      (∃ D : Finset W, D.card ≤ ℓ ∧ IsDefensiveDominatingSet H k D) := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype W
  have haux : ∀ {A B : Type} [Fintype A] [Fintype B] {GA : _root_.SimpleGraph A}
      {GB : _root_.SimpleGraph B} (f : GA ≃g GB) (D : Finset A),
      IsDefensiveDominatingSet GA k D →
        IsDefensiveDominatingSet GB k (D.map f.toEquiv.toEmbedding) := by
    intro A B _ _ GA GB f D hD
    rw [isDefensiveDominatingSet_iff_hall] at hD ⊢
    intro S hSk
    let S₀ := S.map f.symm.toEquiv.toEmbedding
    have h1 := hD S₀ (by rwa [Finset.card_map])
    rw [Finset.card_map, setCount_eq_card_inter] at h1
    rw [setCount_eq_card_inter]
    refine h1.trans (Finset.card_le_card_of_injOn f (fun u hu => ?_)
      fun _ _ _ _ h => f.injective h)
    obtain ⟨huD, huN⟩ := Finset.mem_inter.mp hu
    obtain ⟨a, haS, hadj⟩ := mem_closedNbrFinset.mp huN
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_map.mp haS
    refine Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ huD,
      mem_closedNbrFinset.mpr ⟨b, hbS, hadj.imp
        (fun he => by rw [he]; exact f.apply_symm_apply b)
        fun ha => by simpa using f.map_adj_iff.mpr ha⟩⟩
  exact ⟨fun ⟨D, hc, hD⟩ => ⟨D.map e.toEquiv.toEmbedding, by rwa [Finset.card_map], haux e D hD⟩,
    fun ⟨D, hc, hD⟩ => ⟨D.map e.symm.toEquiv.toEmbedding, by rwa [Finset.card_map],
      haux e.symm D hD⟩⟩

private theorem graphIso_defensiveDomMultiset {V W : Type} [Finite V] [Finite W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) (k ℓ : ℕ) :
    (∃ D : Multiset V, D.card ≤ ℓ ∧ IsDefensiveDominatingMultiset G k D) ↔
      (∃ D : Multiset W, D.card ≤ ℓ ∧ IsDefensiveDominatingMultiset H k D) := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype W
  have haux : ∀ {A B : Type} [Fintype A] [Fintype B] {GA : _root_.SimpleGraph A}
      {GB : _root_.SimpleGraph B} (f : GA ≃g GB) (D : Multiset A),
      IsDefensiveDominatingMultiset GA k D →
        IsDefensiveDominatingMultiset GB k (D.map f) := by
    intro A B _ _ GA GB f D hD
    rw [isDefensiveDominatingMultiset_iff_hall] at hD ⊢
    intro S hSk
    let S₀ := S.map f.symm.toEquiv.toEmbedding
    have h1 := hD S₀ (by rwa [Finset.card_map])
    rw [Finset.card_map] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [multisetCount_eq_sum]; refine Finset.sum_bij (fun u _ => f u) (fun u hu => ?_)
      (fun _ _ _ _ h => f.injective h) (fun w hw => ?_)
      fun u _ => (Multiset.count_map_eq_count' f D f.injective u).symm
    · obtain ⟨a, ha, hadj⟩ := mem_closedNbrFinset.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      exact mem_closedNbrFinset.mpr ⟨b, hb, hadj.imp
        (fun he => by rw [he]; exact f.apply_symm_apply b)
        fun ha' => by simpa using f.map_adj_iff.mpr ha'⟩
    · obtain ⟨b, hb, hadj⟩ := mem_closedNbrFinset.mp hw
      exact ⟨f.symm w, mem_closedNbrFinset.mpr ⟨f.symm b, Finset.mem_map_of_mem _ hb,
        hadj.imp (congrArg f.symm) (f.symm.map_adj_iff.mpr ·)⟩, f.apply_symm_apply w⟩
  exact ⟨fun ⟨D, hc, hD⟩ => ⟨D.map e, by rwa [Multiset.card_map], haux e D hD⟩,
    fun ⟨D, hc, hD⟩ => ⟨D.map e.symm, by rwa [Multiset.card_map], haux e.symm D hD⟩⟩

private def distinctVertsIso (G : Graph) :
    _root_.SimpleGraph.fromRel
      (fun i j : Fin G.distinctVertices.length =>
        G.toSimpleGraph.Adj G.distinctVertices[i.1] G.distinctVertices[j.1]) ≃g G.induced where
  toFun i := ⟨G.distinctVertices[i.1], G.mem_distinctVertices.mp (List.getElem_mem i.2)⟩
  invFun u := ⟨G.distinctVertices.idxOf u.1,
    List.idxOf_lt_length_of_mem (G.mem_distinctVertices.mpr u.2)⟩
  left_inv i := Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp
    (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem i.2))))
  right_inv u := Subtype.ext (List.getElem_idxOf _)
  map_rel_iff' := by
    intro i j
    simp only [Equiv.coe_fn_mk, Graph.induced_adj, SimpleGraph.fromRel_adj]
    exact ⟨fun h => ⟨fun e => G.toSimpleGraph.loopless.irrefl _ (e ▸ h), .inl h⟩,
      fun ⟨_, h⟩ => h.elim id SimpleGraph.Adj.symm⟩

private theorem graphIso_cnd {V : Type} [Finite V] {FG : _root_.SimpleGraph V} {G : Graph}
    (e : FG ≃g G.induced) (s t : ℕ) :
    (∃ X : Finset V, X.card ≤ s ∧ ∀ Q : Finset V, Disjoint Q X → ¬ FG.IsNClique t Q) ↔
      (∃ X : Finset {v // v ∈ G.vertices}, X.card ≤ s ∧
        ∀ Q : Finset {v // v ∈ G.vertices}, Disjoint Q X → ¬ G.induced.IsNClique t Q) := by
  cases nonempty_fintype V
  have haux : ∀ {A B : Type} [Fintype A] [Fintype B] {GA : _root_.SimpleGraph A}
      {GB : _root_.SimpleGraph B} (f : GA ≃g GB) (X : Finset A),
      (∀ Q : Finset A, Disjoint Q X → ¬ GA.IsNClique t Q) →
        ∀ Q : Finset B, Disjoint Q (X.map f.toEquiv.toEmbedding) → ¬ GB.IsNClique t Q := by
    intro A B _ _ GA GB f X hno Q hdj hQ
    refine hno (Q.map f.symm.toEquiv.toEmbedding)
      (Finset.disjoint_left.mpr fun a ha haX => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
        exact Finset.disjoint_left.mp hdj hb
          (Finset.mem_map.mpr ⟨f.symm b, haX, f.apply_symm_apply b⟩))
      ⟨fun a₁ h₁ a₂ h₂ hne => ?_, by rw [Finset.card_map, hQ.card_eq]⟩
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_map.mp h₂
    exact f.symm.map_adj_iff.mpr (hQ.isClique hb₁ hb₂ fun he => hne (by simp [he]))
  exact ⟨fun ⟨X, hc, h⟩ => ⟨X.map e.toEquiv.toEmbedding, by rwa [Finset.card_map], haux e X h⟩,
    fun ⟨X, hc, h⟩ => ⟨X.map e.symm.toEquiv.toEmbedding, by rwa [Finset.card_map], haux e.symm X h⟩⟩

/-- Direct Section 2 gadget constructor producing `(G', n + s, ℓ)` from `(G, s, t)` and explicit
defense budget `ℓ` (so `|I₃| = (n + s) + ℓ`, matching `defensive_domination.tex:280–298`). -/
@[nolint defsWithUnderscore]
def sec2GadgetWithBudget (G : Graph) (s t ℓ : ℕ) : DefensiveDomInstance :=
  let vs := G.distinctVertices
  let n := vs.length
  let es := sec2CanonEdges G vs
  ⟨Graph.ofAdj (sec2Verts n s t es.length ℓ) (sec2Adj es), n + s, ℓ⟩

/-- Equivalence of `sec2GadgetWithBudget G s t (sec2DefenseBudget n s t)` with `cliqueNodeDeletion`
for both sets and multisets under the Section 2 standing hypotheses `4 ≤ t`, `1 ≤ s < n`, and
`t.choose 2 < n + s` (`defensive_domination.tex:299–371`). -/
theorem sec2GadgetWithBudget_iff (G : Graph) {s t : ℕ}
    (ht : 4 ≤ t) (hs : 1 ≤ s) (hsn : s < G.distinctVertices.length)
    (hct : t.choose 2 < G.distinctVertices.length + s) :
    let n := G.distinctVertices.length
    let inst := sec2GadgetWithBudget G s t (sec2DefenseBudget n s t)
    ((⟨G, s, t⟩ : CliqueNodeDeletionInstance) ∈ cliqueNodeDeletion →
      inst ∈ defensiveDominatingSet) ∧
    (inst ∈ defensiveDominatingMultiset →
      (⟨G, s, t⟩ : CliqueNodeDeletionInstance) ∈ cliqueNodeDeletion) := by
  classical
  intro n inst
  let vs := G.distinctVertices
  let es := sec2CanonEdges G vs
  let ℓ := sec2DefenseBudget n s t
  let svs := sec2Verts n s t es.length ℓ
  have hE := isSec2EdgeList_sec2CanonEdges G vs
  have hsvs := isSec2VertList_sec2Verts n s t es.length ℓ
  have htk : t + 1 < n + s := lt_trans (add_one_lt_choose_two ht) hct
  have hk1 : 1 ≤ n + s := by omega
  have hℓ1 : 1 ≤ ℓ := by rw [show ℓ = _ from sec2DefenseBudget_eq n s t]; omega
  let isoS := ofAdjInducedIso svs (sec2Adj es) (sec2Adj_symm es)
  let isoG := distinctVertsIso G
  constructor
  · intro hmem
    obtain ⟨_, _, Xp, hXpc, hnop⟩ := mem_cliqueNodeDeletion_iff_disjoint.mp hmem
    obtain ⟨X₀, hX₀c, hno₀⟩ := (graphIso_cnd isoG s t).mpr ⟨Xp, hXpc, hnop⟩
    obtain ⟨X, hX₀X, hXcard⟩ :=
      Finset.exists_superset_card_eq hX₀c (by rw [Fintype.card_fin]; omega)
    have hno : ∀ Q : Finset (Fin n), Disjoint Q X → ¬ _ := fun Q hdj =>
      hno₀ Q (Finset.disjoint_of_subset_right hX₀X hdj)
    obtain ⟨D, hDc, hDdef⟩ := sec2_fwd ht hct hE hsvs (le_of_eq hXcard.symm) hno
    have hDle : D.card ≤ ℓ := by
      rw [hDc, hXcard, show ℓ = _ from sec2DefenseBudget_eq n s t]; dsimp only [n]; omega
    exact ⟨hk1, hℓ1, (graphIso_defensiveDomSet isoS (n + s) ℓ).mp ⟨D, hDle, hDdef⟩⟩
  · rintro ⟨_, _, Dp, hDpc, hDp⟩
    obtain ⟨D, hDc, hD⟩ := (graphIso_defensiveDomMultiset isoS (n + s) ℓ).mpr ⟨Dp, hDpc, hDp⟩
    obtain ⟨X, hXc, hno⟩ := sec2_bwd ht hs hct hE hsvs rfl ⟨D, hDc, hD⟩
    exact mem_cliqueNodeDeletion_iff_disjoint.mpr
      ⟨hs, le_trans (by decide : 1 ≤ 4) ht, (graphIso_cnd isoG s t).mp ⟨X, hXc, hno⟩⟩

/-! ### 4. Full polynomial-time reduction and Theorem 1 -/

/-- Fixed positive instance `(K₁, 1, 1) ∈ defensiveDominatingSet`. -/
private def ddYes : DefensiveDomInstance := ⟨⟨[0], []⟩, 1, 1⟩

/-- Fixed negative instance `(2 K₁, 1, 1) ∉ defensiveDominatingMultiset`. -/
private def ddNo : DefensiveDomInstance := ⟨⟨[0, 1], []⟩, 1, 1⟩

private theorem ddYes_mem_set : ddYes ∈ defensiveDominatingSet := by
  refine ⟨le_rfl, le_rfl, Finset.univ, by rw [Finset.card_univ, Graph.card_vertexSubtype]; decide,
    (isDefensiveDominatingSet_iff_hall _ 1 _).mpr fun A _ => ?_⟩
  rw [setCount_eq_card_inter, Finset.univ_inter]
  exact Finset.card_le_card (subset_closedNbrFinset _ A)

private theorem ddNo_not_mem_multiset : ddNo ∉ defensiveDominatingMultiset := by
  rintro ⟨_, _, D, hDcard, hD⟩
  have hhall := (isDefensiveDominatingMultiset_iff_hall _ 1 D).mp hD
  let u0 : {v // v ∈ ddNo.graph.vertices} := ⟨0, by decide⟩
  let u1 : {v // v ∈ ddNo.graph.vertices} := ⟨1, by decide⟩
  have hnbr0 : closedNbrFinset ddNo.graph.induced {u0} = {u0} := by
    ext ⟨w, hw⟩
    simp only [mem_closedNbrFinset, Finset.mem_singleton, Subtype.ext_iff, Graph.induced_adj]
    have hwc : w = 0 ∨ w = 1 := by simpa [ddNo] using hw
    rcases hwc with rfl | rfl <;> simp [u0, ddNo, Graph.toSimpleGraph_adj]
  have hnbr1 : closedNbrFinset ddNo.graph.induced {u1} = {u1} := by
    ext ⟨w, hw⟩
    simp only [mem_closedNbrFinset, Finset.mem_singleton, Subtype.ext_iff, Graph.induced_adj]
    have hwc : w = 0 ∨ w = 1 := by simpa [ddNo] using hw
    rcases hwc with rfl | rfl <;> simp [u1, ddNo, Graph.toSimpleGraph_adj]
  have h0 : 1 ≤ D.count u0 := by simpa [hnbr0, multisetCount_singleton] using hhall {u0} (by simp)
  have h1 : 1 ≤ D.count u1 := by simpa [hnbr1, multisetCount_singleton] using hhall {u1} (by simp)
  have hne : u0 ≠ u1 := by decide
  have h2 : 2 ≤ multisetCount D {u0, u1} := by
    rw [multisetCount_eq_sum, Finset.sum_pair hne]; omega
  have hle := h2.trans ((multisetCount_le_card D {u0, u1}).trans hDcard)
  change 2 ≤ 1 at hle; omega

private def paddedGraph (x : CliqueNodeDeletionInstance) : Graph :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  Graph.ofAdj (padVerts n (min n x.delBudget) (min n x.cliqueSize)) (padAdj x.graph vs)

private def isNontrivialCND (x : CliqueNodeDeletionInstance) : Bool :=
  let n := x.graph.distinctVertices.length
  decide (1 ≤ x.delBudget) && decide (2 ≤ x.cliqueSize) &&
    decide (x.delBudget < n) && decide (x.cliqueSize ≤ n)

private def isTrivialYesCND (x : CliqueNodeDeletionInstance) : Bool :=
  let n := x.graph.distinctVertices.length
  decide (1 ≤ x.delBudget) && decide (1 ≤ x.cliqueSize) &&
    (decide (n ≤ x.delBudget) || decide (n < x.cliqueSize))

/-- **Simultaneous polynomial-time reduction** from `CliqueNodeDeletion` to both
`DefensiveDominatingSet` and `DefensiveDominatingMultiset` (`defensive_domination.tex:270–298`). -/
@[nolint defsWithUnderscore]
def cndToDefensiveDom (x : CliqueNodeDeletionInstance) : DefensiveDomInstance :=
  if isTrivialYesCND x then ddYes
  else if !isNontrivialCND x then ddNo
  else
    let n0 := x.graph.distinctVertices.length
    let s1 := min n0 x.delBudget
    let t1 := max (min n0 x.cliqueSize) 4
    let PG := paddedGraph x
    let n1 := PG.distinctVertices.length
    sec2GadgetWithBudget PG s1 t1 (sec2DefenseBudget n1 s1 t1)

private theorem cndToDefensiveDom_sound (x : CliqueNodeDeletionInstance) :
    (x ∈ cliqueNodeDeletion → cndToDefensiveDom x ∈ defensiveDominatingSet) ∧
    (cndToDefensiveDom x ∈ defensiveDominatingMultiset → x ∈ cliqueNodeDeletion) := by
  classical
  have hcard : Fintype.card {v // v ∈ x.graph.vertices} = x.graph.distinctVertices.length := by
    rw [x.graph.card_vertexSubtype, ← x.graph.length_distinctVertices]
  dsimp only [cndToDefensiveDom]
  by_cases hty : isTrivialYesCND x = true
  · simp only [hty, ↓reduceIte]
    refine ⟨fun _ => ddYes_mem_set, fun _ => ?_⟩
    simp only [isTrivialYesCND, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hty
    obtain ⟨⟨hs, ht⟩, hns | hnt⟩ := hty
    · refine mem_cliqueNodeDeletion_iff_disjoint.mpr
        ⟨hs, ht, Finset.univ, by rw [Finset.card_univ, hcard]; exact hns, fun Q hdj hQ => ?_⟩
      have hQ0 : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
        Finset.disjoint_left.mp hdj hu (Finset.mem_univ u)
      have := hQ.card_eq; rw [hQ0, Finset.card_empty] at this; omega
    · refine mem_cliqueNodeDeletion_iff_disjoint.mpr
        ⟨hs, ht, ∅, Nat.zero_le _, fun Q _ hQ => ?_⟩
      have := (Finset.card_le_univ Q).trans (le_of_eq hcard)
      rw [hQ.card_eq] at this; omega
  · simp only [hty, Bool.false_eq_true, ↓reduceIte]
    by_cases hnt : (!isNontrivialCND x) = true
    · simp only [hnt, ↓reduceIte]
      refine ⟨fun hmem => ?_, fun hm => (ddNo_not_mem_multiset hm).elim⟩
      exfalso
      obtain ⟨hs, ht, X, hXc, hno⟩ := mem_cliqueNodeDeletion_iff_disjoint.mp hmem
      have hnt_f : isNontrivialCND x = false := by simpa using hnt
      have hty_f : isTrivialYesCND x = false := Bool.eq_false_iff.mpr hty
      simp only [isTrivialYesCND, isNontrivialCND, Bool.and_eq_false_imp, Bool.and_eq_true,
        Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at hty_f hnt_f
      obtain ⟨hns, hnt'⟩ := hty_f ⟨hs, ht⟩
      have ht1 : x.cliqueSize = 1 := by omega
      have hpos : 0 < (Finset.univ \ X).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hcard]; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact hno {u} (Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp hu).2)
        ⟨fun a ha b hb hne => (hne ((Finset.mem_singleton.mp ha).trans
          (Finset.mem_singleton.mp hb).symm)).elim, (Finset.card_singleton u).trans ht1.symm⟩
    · simp only [hnt, Bool.false_eq_true, ↓reduceIte]
      have hok : isNontrivialCND x = true := by
        cases h : isNontrivialCND x <;> simp_all
      simp only [isNontrivialCND, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hs, ht2⟩, hsn⟩, htn⟩ := hok
      have hms : min x.graph.distinctVertices.length x.delBudget = x.delBudget :=
        Nat.min_eq_right hsn.le
      have hmt : min x.graph.distinctVertices.length x.cliqueSize = x.cliqueSize :=
        Nat.min_eq_right htn
      have hPG : paddedGraph x = Graph.ofAdj
          (padVerts x.graph.distinctVertices.length x.delBudget x.cliqueSize)
          (padAdj x.graph x.graph.distinctVertices) := by
        simp only [paddedGraph, hms, hmt]
      have hn1_eq : (paddedGraph x).distinctVertices.length =
          (padVerts x.graph.distinctVertices.length x.delBudget x.cliqueSize).length := by
        rw [hPG, Graph.length_distinctVertices]
        exact (List.toFinset_card_of_nodup List.nodup_range).trans List.length_range
      obtain ⟨ht4, hs1_lt, hct_lt⟩ := length_padVerts_bounds (t := x.cliqueSize) hs hsn
      rw [← hn1_eq] at hs1_lt hct_lt
      simp only [hms, hmt]
      have hsec := sec2GadgetWithBudget_iff (paddedGraph x) ht4 hs hs1_lt hct_lt
      have hpad := padCND_iff x.graph hs (by omega : 1 ≤ x.cliqueSize)
      dsimp only at hpad; rw [← hPG] at hpad
      exact ⟨fun hx => hsec.1 (hpad.mp hx), fun hd => hpad.mpr (hsec.2 hd)⟩

/-- Exact soundness of `cndToDefensiveDom` for `DefensiveDominatingSet`
(`defensive_domination.tex:299–373`). -/
theorem cndToDefensiveDom_mem_set_iff (x : CliqueNodeDeletionInstance) :
    cndToDefensiveDom x ∈ defensiveDominatingSet ↔ x ∈ cliqueNodeDeletion :=
  ⟨fun h => (cndToDefensiveDom_sound x).2 (defensiveDominatingSet_subset_multiset h),
    (cndToDefensiveDom_sound x).1⟩

/-- Exact soundness of `cndToDefensiveDom` for `DefensiveDominatingMultiset`
(`defensive_domination.tex:299–373`). -/
theorem cndToDefensiveDom_mem_multiset_iff (x : CliqueNodeDeletionInstance) :
    cndToDefensiveDom x ∈ defensiveDominatingMultiset ↔ x ∈ cliqueNodeDeletion :=
  ⟨(cndToDefensiveDom_sound x).2,
    fun h => defensiveDominatingSet_subset_multiset ((cndToDefensiveDom_sound x).1 h)⟩

private theorem polyChoose2 {α : Type} {eA : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f eA encUnary) :
    ComputableInPolyTime (fun x => f x * (f x - 1) / 2) eA encUnary :=
  polyOfEq ((length_list encUnary).comp
    (polyRangeFlatMap (f := fun _ i => List.range i) hf (range.comp (snd eA encUnary)))) fun x => by
    dsimp only [Function.comp_apply]
    rw [← Nat.choose_two_right]
    generalize f x = k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih,
        List.flatMap_singleton, List.length_range, Nat.choose_succ_succ, Nat.choose_one_right,
        add_comm]

private theorem polyPaddedGraph :
    ComputableInPolyTime paddedGraph encCliqueNodeDeletion encGraph := by
  let eI := encCliqueNodeDeletion
  have hG := encCliqueNodeDeletion_graph_polyTime id'
  have hvs : ComputableInPolyTime (fun x : CliqueNodeDeletionInstance =>
      x.graph.distinctVertices) eI (encList encNat) := by fun_prop
  have hn := (length_list encNat).comp hvs
  have hsU := binary_min_unary' hn (encCliqueNodeDeletion_delBudget_polyTime id')
  have htU := binary_min_unary' hn (encCliqueNodeDeletion_cliqueSize_polyTime id')
  have ht'U := unary_max.comp (htU.prod (const 4))
  have hct2 := polyChoose2 ht'U
  have hmk : ∀ {α : Type} {eA : α ↪ List Bool} {f0 f1 f2 : α → ℕ},
      ComputableInPolyTime f0 eA encUnary → ComputableInPolyTime f1 eA encUnary →
      ComputableInPolyTime f2 eA encUnary →
      ComputableInPolyTime (fun a => ((f0 a, (f1 a, f2 a)) : S2Vert)) eA encS2Vert :=
    fun h0 h1 h2 => h0.prod (h1.prod h2)
  have hv0 := polyRangeMap (f := fun _ i => ((0, (i, 0)) : S2Vert)) hn
    (hmk (const 0) (snd eI encUnary) (const 0))
  have hv1 := polyRangeFlatMap (f := fun x a =>
      (List.range (min x.graph.distinctVertices.length x.delBudget + 1)).map
        fun b => ((1, (a, b)) : S2Vert))
    (unary_sub.comp ((const 4).prod htU))
    (polyRangeMap (f := fun p b => ((1, (p.2, b)) : S2Vert))
      ((unary_add.comp (hsU.prod (const 1))).comp (fst eI encUnary))
      (hmk (const 1) ((snd eI encUnary).comp (fst (encPair eI encUnary) encUnary))
        (snd (encPair eI encUnary) encUnary)))
  have hv2 := polyRangeMap (f := fun _ i => ((2, (i, 0)) : S2Vert))
    (unary_add.comp (hct2.prod (const 1))) (hmk (const 2) (snd eI encUnary) (const 0))
  have hpvs : ComputableInPolyTime (fun x : CliqueNodeDeletionInstance =>
      padVerts x.graph.distinctVertices.length
        (min x.graph.distinctVertices.length x.delBudget)
        (min x.graph.distinctVertices.length x.cliqueSize)) eI (encList encS2Vert) :=
    (hv0.listAppend' hv1).listAppend' hv2
  let eQ := encPair eI (encPair encS2Vert encS2Vert)
  have hxQ := fst eI (encPair encS2Vert encS2Vert)
  have huQ := (fst encS2Vert encS2Vert).comp (snd eI _)
  have hwQ := (snd encS2Vert encS2Vert).comp (snd eI _)
  have hu1 := (fst encUnary _).comp huQ
  have hu2 := (fst encUnary encUnary).comp ((snd encUnary _).comp huQ)
  have hw1 := (fst encUnary _).comp hwQ
  have hw2 := (fst encUnary encUnary).comp ((snd encUnary _).comp hwQ)
  have hpadAdj : ComputableInPolyTime (fun q : CliqueNodeDeletionInstance × (S2Vert × S2Vert) =>
      padAdj q.1.graph q.1.graph.distinctVertices q.2.1 q.2.2) eQ encBool :=
    ((((((decide_eq' hu1 (const 0)).bool_and' (decide_eq' hw1 (const 0))).bool_and'
      (Graph.computableInPolyTime_adjBool_comp (hG.comp hxQ)
        (listGetDWithInput (hvs.comp hxQ) hu2 0)
        (listGetDWithInput (hvs.comp hxQ) hw2 0))).bool_or'
      ((decide_eq' hu1 (const 1)).bool_and' (decide_eq' hw1 (const 0)))).bool_or'
      ((decide_eq' hu1 (const 0)).bool_and' (decide_eq' hw1 (const 1)))).bool_or'
      (((decide_eq' hu1 (const 1)).bool_and' (decide_eq' hw1 (const 1))).bool_and'
        (polyUnaryNe hu2 hw2)))
  exact Graph.computableInPolyTime_ofAdj
    (adj := fun x : CliqueNodeDeletionInstance => padAdj x.graph x.graph.distinctVertices)
    hpvs hpadAdj

private theorem polySec2CanonEdges :
    ComputableInPolyTime (fun G : Graph => sec2CanonEdges G G.distinctVertices)
      encGraph (encList (encPair encUnary encUnary)) := by
  have hvs := Graph.computableInPolyTime_distinctVertices
  have hn := (length_list encNat).comp hvs
  let e1 := encPair encGraph encUnary
  let e2 := encPair e1 encUnary
  have hi2 := (snd encGraph encUnary).comp (fst e1 encUnary)
  have hj2 := snd e1 encUnary
  have hG2 := (fst encGraph encUnary).comp (fst e1 encUnary)
  exact polyRangeFlatMap hn (mapWithInput
    (filterWithInput (test := fun (p : Graph × ℕ) j =>
        decide (p.2 < j) && p.1.adjBool (p.1.distinctVertices.getD p.2 0)
          (p.1.distinctVertices.getD j 0))
      (range.comp (hn.comp (fst encGraph encUnary)))
      ((unary_lt.comp (hi2.prod hj2)).bool_and'
        (Graph.computableInPolyTime_adjBool_comp hG2
          (listGetDWithInput (hvs.comp hG2) hi2 0)
          (listGetDWithInput (hvs.comp hG2) hj2 0))))
    (((snd encGraph encUnary).comp (fst e1 encUnary)).prod (snd e1 encUnary)))

private theorem polySec2Dir :
    ComputableInPolyTime (fun q : List (ℕ × ℕ) × (S2Vert × S2Vert) =>
      sec2Dir q.1 q.2.1 q.2.2)
      (encPair (encList (encPair encUnary encUnary)) (encPair encS2Vert encS2Vert)) encBool := by
  let eE := encList (encPair encUnary encUnary)
  have hes := fst eE (encPair encS2Vert encS2Vert)
  have hu := (fst encS2Vert encS2Vert).comp (snd eE _)
  have hw := (snd encS2Vert encS2Vert).comp (snd eE _)
  have hu1 := (fst encUnary _).comp hu
  have hu2 := (fst encUnary encUnary).comp ((snd encUnary _).comp hu)
  have hw1 := (fst encUnary _).comp hw
  have hw2 := (fst encUnary encUnary).comp ((snd encUnary _).comp hw)
  have hut := fun c : ℕ => decide_eq' hu1 (const c)
  have hwt := fun c : ℕ => decide_eq' hw1 (const c)
  have hep := listGetDWithInput hes hu2 (0, 0)
  exact (((((((((((hut 6).bool_and' (hwt 6)).bool_or'
    ((hut 7).bool_and' (hwt 7))).bool_or'
    ((hut 8).bool_and' (hwt 8))).bool_or'
    ((hut 2).bool_and' (hwt 6))).bool_or'
    ((hut 7).bool_and' ((((hwt 6).bool_or' (hwt 3)).bool_or' (hwt 1)).bool_or' (hwt 9)))).bool_or'
    ((hut 0).bool_and' ((hwt 8).bool_or' (hwt 4)))).bool_or'
    ((hut 8).bool_and' (hwt 5))).bool_or'
    (((hut 9).bool_and' (hwt 10)).bool_and' (decide_eq' hu2 hw2))).bool_or'
    (((hut 0).bool_and' (hwt 9)).bool_and' (decide_eq' hu2 hw2))).bool_or'
    (((hut 1).bool_and' (hwt 0)).bool_and'
      ((decide_eq' hw2 ((fst encUnary encUnary).comp hep)).bool_or'
        (decide_eq' hw2 ((snd encUnary encUnary).comp hep)))))

private theorem polySec2Adj :
    ComputableInPolyTime (fun q : List (ℕ × ℕ) × (S2Vert × S2Vert) =>
      sec2Adj q.1 q.2.1 q.2.2)
      (encPair (encList (encPair encUnary encUnary)) (encPair encS2Vert encS2Vert)) encBool := by
  let eE := encList (encPair encUnary encUnary)
  have hes := fst eE (encPair encS2Vert encS2Vert)
  have hu := (fst encS2Vert encS2Vert).comp (snd eE _)
  have hw := (snd encS2Vert encS2Vert).comp (snd eE _)
  have hne : ComputableInPolyTime (fun q : List (ℕ × ℕ) × (S2Vert × S2Vert) =>
      decide (q.2.1 ≠ q.2.2)) (encPair eE (encPair encS2Vert encS2Vert)) encBool :=
    polyOfEq (bool_not.comp (((decide_eq' ((fst encUnary _).comp hu)
      ((fst encUnary _).comp hw)).bool_and'
      (decide_eq' ((fst encUnary encUnary).comp ((snd encUnary _).comp hu))
        ((fst encUnary encUnary).comp ((snd encUnary _).comp hw)))).bool_and'
      (decide_eq' ((snd encUnary encUnary).comp ((snd encUnary _).comp hu))
        ((snd encUnary encUnary).comp ((snd encUnary _).comp hw))))) fun q => by
      rcases q with ⟨_, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
      by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;>
        simp [h0, h1, h2]
  exact hne.bool_and' (polySec2Dir.bool_or' (polySec2Dir.comp (hes.prod (hw.prod hu))))

private def sec2MainBranch (x : CliqueNodeDeletionInstance) : DefensiveDomInstance :=
  let n0 := x.graph.distinctVertices.length
  let s1 := min n0 x.delBudget
  let t1 := max (min n0 x.cliqueSize) 4
  let PG := paddedGraph x
  let n1 := PG.distinctVertices.length
  sec2GadgetWithBudget PG s1 t1 (sec2DefenseBudget n1 s1 t1)

private theorem polySec2Hm1 (T : ℕ) :
    ComputableInPolyTime (fun m : ℕ => (List.range m).map fun i => ((T, (i, 0)) : S2Vert))
      encUnary (encList encS2Vert) :=
  polyRangeMap (f := fun _ i => (T, (i, 0))) id'
    ((const (encOut := encUnary) T).prod
      ((snd encUnary encUnary).prod (const (encOut := encUnary) 0)))

private theorem polySec2Hm2 (T : ℕ) :
    ComputableInPolyTime (fun nm : ℕ × ℕ => (List.range nm.1).flatMap fun v =>
      (List.range nm.2).map fun i => ((T, (v, i)) : S2Vert))
      (encPair encUnary encUnary) (encList encS2Vert) :=
  let e1 := encPair (encPair encUnary encUnary) encUnary
  polyRangeFlatMap (f := fun nm v => (List.range nm.2).map fun i => (T, (v, i)))
    (fst encUnary encUnary)
    (polyRangeMap (f := fun q i => (T, (q.2, i)))
      ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary))
      ((const (encOut := encUnary) T).prod
        (((snd (encPair encUnary encUnary) encUnary).comp (fst e1 encUnary)).prod
          (snd e1 encUnary))))

private theorem polySec2VertsTuple :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => sec2Verts p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
      (encList encS2Vert) := by
  let e2 := encPair encUnary encUnary
  let e3 := encPair e2 encUnary
  let e4 := encPair e3 encUnary
  have hn := (fst encUnary encUnary).comp ((fst e2 encUnary).comp ((fst e3 encUnary).comp
    (fst e4 encUnary)))
  have hs := (snd encUnary encUnary).comp ((fst e2 encUnary).comp ((fst e3 encUnary).comp
    (fst e4 encUnary)))
  have ht := (snd e2 encUnary).comp ((fst e3 encUnary).comp (fst e4 encUnary))
  have he := (snd e3 encUnary).comp (fst e4 encUnary)
  have hl := snd e4 encUnary
  have hk := unary_add.comp (hn.prod hs)
  have hc := polyChoose2 ht
  have a0 := (((((polySec2Hm2 0).comp (hn.prod (const 2))).listAppend'
    ((polySec2Hm1 1).comp he)).listAppend' ((polySec2Hm1 2).comp hk)).listAppend'
    ((polySec2Hm1 3).comp (unary_sub.comp (hk.prod hc)))).listAppend'
    ((polySec2Hm1 4).comp (unary_add.comp (hk.prod hl)))
  exact (((((a0.listAppend' ((polySec2Hm1 5).comp hk)).listAppend'
    ((polySec2Hm1 6).comp hk)).listAppend'
    ((polySec2Hm1 7).comp
      (unary_sub.comp (hk.prod (unary_add.comp (ht.prod (const 1))))))).listAppend'
    ((polySec2Hm1 8).comp hk)).listAppend' ((polySec2Hm2 9).comp (hn.prod hc))).listAppend'
    ((polySec2Hm2 10).comp (hn.prod ht))

private theorem polySec2Budget :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => sec2DefenseBudget p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let e2 := encPair encUnary encUnary
  have hn := (fst encUnary encUnary).comp (fst e2 encUnary)
  have hs := (snd encUnary encUnary).comp (fst e2 encUnary)
  have ht := snd e2 encUnary
  have hk := unary_add.comp (hn.prod hs)
  exact unary_sub.comp ((unary_add.comp ((unary_mul.comp ((const 4).prod hk)).prod
    (unary_mul.comp (hn.prod ht)))).prod (unary_add.comp (ht.prod (const 1))))

private theorem polySec2GadgetGraph :
    ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ =>
      let n := q.1.1.distinctVertices.length
      let es := sec2CanonEdges q.1.1 q.1.1.distinctVertices
      Graph.ofAdj (sec2Verts n q.1.2 q.2 es.length (sec2DefenseBudget n q.1.2 q.2)) (sec2Adj es))
      (encPair (encPair encGraph encUnary) encUnary) encGraph := by
  let e2 := encPair encGraph encUnary
  let e3 := encPair e2 encUnary
  have hG := (fst encGraph encUnary).comp (fst e2 encUnary)
  have hs := (snd encGraph encUnary).comp (fst e2 encUnary)
  have ht := snd e2 encUnary
  have hn := (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hes := polySec2CanonEdges.comp hG
  have hesLen := (length_list (encPair encUnary encUnary)).comp hes
  have hℓ := polySec2Budget.comp ((hn.prod hs).prod ht)
  have hsvs := polySec2VertsTuple.comp ((((hn.prod hs).prod ht).prod hesLen).prod hℓ)
  exact Graph.computableInPolyTime_ofAdj
    (adj := fun q : (Graph × ℕ) × ℕ => sec2Adj (sec2CanonEdges q.1.1 q.1.1.distinctVertices)) hsvs
    (polySec2Adj.comp ((hes.comp (fst e3 (encPair encS2Vert encS2Vert))).prod
      (snd e3 (encPair encS2Vert encS2Vert))))

private theorem polySec2Gadget :
    ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ =>
      sec2GadgetWithBudget q.1.1 q.1.2 q.2
        (sec2DefenseBudget q.1.1.distinctVertices.length q.1.2 q.2))
      (encPair (encPair encGraph encUnary) encUnary) encDefensiveDom := by
  let e2 := encPair encGraph encUnary
  have hb := ComputableInPolyTime.unary_to_binary
  have hG := (fst encGraph encUnary).comp (fst e2 encUnary)
  have hs := (snd encGraph encUnary).comp (fst e2 encUnary)
  have ht := snd e2 encUnary
  have hn := (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  exact encDefensiveDom_mk_polyTime polySec2GadgetGraph
    (hb.comp (unary_add.comp (hn.prod hs)))
    (hb.comp (polySec2Budget.comp ((hn.prod hs).prod ht)))

private theorem polySec2MainBranch :
    ComputableInPolyTime sec2MainBranch encCliqueNodeDeletion encDefensiveDom := by
  have hn0 : ComputableInPolyTime (fun x : CliqueNodeDeletionInstance =>
      x.graph.distinctVertices.length) encCliqueNodeDeletion encUnary :=
    (length_list encNat).comp (by fun_prop)
  have hs1 := binary_min_unary' hn0 (encCliqueNodeDeletion_delBudget_polyTime id')
  have ht1 := unary_max.comp
    ((binary_min_unary' hn0 (encCliqueNodeDeletion_cliqueSize_polyTime id')).prod (const 4))
  exact polyOfEq (polySec2Gadget.comp ((polyPaddedGraph.prod hs1).prod ht1)) fun x => by
    dsimp only [Function.comp_apply, sec2MainBranch]

/-- `cndToDefensiveDom` is computable in polynomial time (`defensive_domination.tex:299`). -/
theorem computableInPolyTime_cndToDefensiveDom :
    ComputableInPolyTime cndToDefensiveDom encCliqueNodeDeletion encDefensiveDom := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hs := encCliqueNodeDeletion_delBudget_polyTime id'
  have ht := encCliqueNodeDeletion_cliqueSize_polyTime id'
  have hn := hb.comp ((length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp (encCliqueNodeDeletion_graph_polyTime id')))
  have hty : ComputableInPolyTime isTrivialYesCND encCliqueNodeDeletion encBool :=
    ((polyBinLe (const 1) hs).bool_and' (polyBinLe (const 1) ht)).bool_and'
      ((polyBinLe hn hs).bool_or' (binary_lt' hn ht))
  have hnt : ComputableInPolyTime isNontrivialCND encCliqueNodeDeletion encBool :=
    (((polyBinLe (const 1) hs).bool_and' (polyBinLe (const 2) ht)).bool_and'
      (binary_lt' hs hn)).bool_and' (polyBinLe ht hn)
  exact polyBoolIte hty (const ddYes)
    (polyBoolIte (bool_not.comp hnt) (const ddNo) polySec2MainBranch)

/-- `CliqueNodeDeletion` reduces in polynomial time to `DefensiveDominatingSet`. -/
theorem polyTimeReducible_cliqueNodeDeletion_defensiveDominatingSet :
    PolyTimeReducible encCliqueNodeDeletion encDefensiveDom
      cliqueNodeDeletion defensiveDominatingSet :=
  ⟨cndToDefensiveDom, computableInPolyTime_cndToDefensiveDom,
    fun x => (cndToDefensiveDom_mem_set_iff x).symm⟩

/-- `CliqueNodeDeletion` reduces in polynomial time to `DefensiveDominatingMultiset`. -/
theorem polyTimeReducible_cliqueNodeDeletion_defensiveDominatingMultiset :
    PolyTimeReducible encCliqueNodeDeletion encDefensiveDom
      cliqueNodeDeletion defensiveDominatingMultiset :=
  ⟨cndToDefensiveDom, computableInPolyTime_cndToDefensiveDom,
    fun x => (cndToDefensiveDom_mem_multiset_iff x).symm⟩

/-- `DefensiveDominatingSet` is `Σ₂ᵖ`-hard (`defensive_domination.tex:193, 373`). -/
theorem defensiveDominatingSet_sigmaPHard :
    SigmaPHard 2 encDefensiveDom defensiveDominatingSet :=
  cliqueNodeDeletion_sigmaPHard.trans polyTimeReducible_cliqueNodeDeletion_defensiveDominatingSet

/-- `DefensiveDominatingMultiset` is `Σ₂ᵖ`-hard (`defensive_domination.tex:193, 373`). -/
theorem defensiveDominatingMultiset_sigmaPHard :
    SigmaPHard 2 encDefensiveDom defensiveDominatingMultiset :=
  cliqueNodeDeletion_sigmaPHard.trans
    polyTimeReducible_cliqueNodeDeletion_defensiveDominatingMultiset

/-- **Theorem 1 (set variant)** (`defensive_domination.tex:193, 373`):
`DefensiveDominatingSet` is `Σ₂ᵖ`-complete. -/
theorem defensiveDominatingSet_sigmaPComplete :
    SigmaPComplete 2 encDefensiveDom defensiveDominatingSet :=
  ⟨defensiveDominatingSet_mem_SigmaP, defensiveDominatingSet_sigmaPHard⟩

/-- **Theorem 1 (multiset variant)** (`defensive_domination.tex:193, 373`):
`DefensiveDominatingMultiset` is `Σ₂ᵖ`-complete. -/
theorem defensiveDominatingMultiset_sigmaPComplete :
    SigmaPComplete 2 encDefensiveDom defensiveDominatingMultiset :=
  ⟨defensiveDominatingMultiset_mem_SigmaP, defensiveDominatingMultiset_sigmaPHard⟩

/-! ### 5. Non-degenerate witnesses and Section 2 defense-budget witness on `(K₆, 1, 4)` -/

/-- Non-degenerate positive, negative, and set-vs.-multiset separation witness on `K_{1, 3}` with
attack size `k = 2` (`defensive_domination.tex:190`): `2` defenders suffice for a multiset defense
(placing both at the center) but not for a set defense, while `3` defenders suffice for a set
defense and `1` defender does not suffice even for a multiset defense. -/
theorem defensiveDominating_star_witness :
    let K13 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩
    (⟨K13, 2, 2⟩ : DefensiveDomInstance) ∈ defensiveDominatingMultiset ∧
    (⟨K13, 2, 2⟩ : DefensiveDomInstance) ∉ defensiveDominatingSet ∧
    (⟨K13, 2, 3⟩ : DefensiveDomInstance) ∈ defensiveDominatingSet ∧
    (⟨K13, 2, 1⟩ : DefensiveDomInstance) ∉ defensiveDominatingMultiset := by
  intro K13
  let iso : starGraph 3 ≃g K13.induced :=
    { toFun := fun o => match o with
        | none => ⟨0, by decide⟩
        | some ⟨0, _⟩ => ⟨1, by decide⟩
        | some ⟨1, _⟩ => ⟨2, by decide⟩
        | some ⟨2, _⟩ => ⟨3, by decide⟩
      invFun := fun u =>
        if u.1 = 0 then none else if u.1 = 1 then some 0 else if u.1 = 2 then some 1 else some 2
      left_inv := fun o => by rcases o with _ | ⟨_ | _ | _ | _, h⟩ <;> first | rfl | omega
      right_inv := fun ⟨v, hv⟩ => by
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [K13] using hv
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      map_rel_iff' := by
        intro a b
        rcases a with _ | ⟨_ | _ | _ | _, ha⟩ <;>
          rcases b with _ | ⟨_ | _ | _ | _, hb⟩ <;> try omega
        all_goals
          simp only [Equiv.coe_fn_mk, Graph.induced_adj, starGraph_adj]
          simp [K13, Graph.toSimpleGraph_adj] }
  refine ⟨⟨by decide, by decide, (graphIso_defensiveDomMultiset iso 2 2).mp ?_⟩,
    fun ⟨_, _, D, hDc, hD⟩ => ?_,
    ⟨by decide, by decide, (graphIso_defensiveDomSet iso 2 3).mp ?_⟩,
    fun ⟨_, _, D, hDc, hD⟩ => ?_⟩
  · obtain ⟨D, hDc, hD⟩ := exists_isDefensiveDominatingMultiset_two_starGraph 3
    exact ⟨D, hDc.le, hD⟩
  · obtain ⟨D₀, hD₀c, hD₀⟩ := (graphIso_defensiveDomSet iso 2 2).mpr ⟨D, hDc, hD⟩
    have := le_card_of_isDefensiveDominatingSet_two_starGraph hD₀; omega
  · let D₀ : Finset (Option (Fin 3)) := {some 0, some 1, some 2}
    refine ⟨D₀, by decide, (isDefensiveDominatingSet_iff_hall _ 2 D₀).mpr fun A hA => ?_⟩
    rw [setCount_eq_card_inter]
    by_cases hnone : none ∈ A
    · have hsub : D₀ ⊆ D₀ ∩ closedNbrFinset (starGraph 3) A := fun x hx =>
        Finset.mem_inter.mpr ⟨hx, mem_closedNbrFinset.mpr ⟨none, hnone, .inr (starGraph_adj.mpr
          (.inl ⟨rfl, by
            simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> rfl⟩))⟩⟩
      exact (hA.trans (by decide : 2 ≤ D₀.card)).trans (Finset.card_le_card hsub)
    · refine Finset.card_le_card fun x hx => Finset.mem_inter.mpr ⟨?_,
        mem_closedNbrFinset.mpr ⟨x, hx, .inl rfl⟩⟩
      rcases x with _ | ⟨_ | _ | _ | _, h⟩
      · exact (hnone hx).elim
      · simp [D₀]
      · simp [D₀]
      · simp [D₀]
      · omega
  · have hhall := (isDefensiveDominatingMultiset_iff_hall _ 2 D).mp hD
    let A : Finset {v // v ∈ K13.vertices} := {⟨1, by decide⟩, ⟨2, by decide⟩}
    have hle := (hhall A (by decide)).trans ((multisetCount_le_card D _).trans hDc)
    have hAc : A.card = 2 := by decide
    rw [hAc] at hle; change 2 ≤ 1 at hle; omega

/-- The complete graph `K₆` on vertices `{0, 1, 2, 3, 4, 5}`. -/
@[nolint defsWithUnderscore]
def completeSixGraph : Graph where
  vertices := [0, 1, 2, 3, 4, 5]
  edges := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

/-- Non-vacuity check confirming that `(completeSixGraph, s = 1, t = 4)` has `n = 6` distinct
vertices and satisfies all Section 2 standing assumptions (`4 ≤ t`, `1 ≤ s < n`,
`t.choose 2 < n + s`), with `sec2PaperDefenseBudget 6 1 4 = 49` and
`sec2DefenseBudget 6 1 4 = 47`. -/
theorem sec2Gadget_paperDefenseBudget_hypotheses_witness :
    completeSixGraph.distinctVertices.length = 6 ∧
    (4 : ℕ) ≤ 4 ∧ (1 : ℕ) ≤ 1 ∧ (1 : ℕ) < completeSixGraph.distinctVertices.length ∧
    Nat.choose 4 2 < completeSixGraph.distinctVertices.length + 1 ∧
    sec2PaperDefenseBudget 6 1 4 = 49 ∧
    sec2DefenseBudget 6 1 4 = 47 := by
  refine ⟨?_, le_rfl, le_rfl, ?_, ?_, rfl, rfl⟩ <;> (rw [Graph.length_distinctVertices]; decide)

/-- Compiled witness for the two-unit defense-budget adjustment at `defensive_domination.tex:281`
(`arXiv:2504.14390`): `(K₆, s = 1, t = 4)` is a negative instance of `CliqueNodeDeletion` meeting
all standing assumptions of Section 2, yet its Section 2 gadget with the literal defense budget
`4(n + s) + n t - (t - 1) = 49` (and `k = n + s = 7`, `|I₃| = 56`) admits a `7`-defensive
dominating set (and multiset) of size `49`, whereas with the adjusted budget
`4(n + s) + n t - (t + 1) = 47` it is negative for both `DefensiveDominatingSet` and
`DefensiveDominatingMultiset`. -/
theorem sec2Gadget_paperDefenseBudget_counterexample :
    (⟨completeSixGraph, 1, 4⟩ : CliqueNodeDeletionInstance) ∉ cliqueNodeDeletion ∧
    sec2GadgetWithBudget completeSixGraph 1 4 (sec2PaperDefenseBudget 6 1 4) ∈
      defensiveDominatingSet ∧
    sec2GadgetWithBudget completeSixGraph 1 4 (sec2PaperDefenseBudget 6 1 4) ∈
      defensiveDominatingMultiset ∧
    sec2GadgetWithBudget completeSixGraph 1 4 (sec2DefenseBudget 6 1 4) ∉
      defensiveDominatingMultiset ∧
    sec2GadgetWithBudget completeSixGraph 1 4 (sec2DefenseBudget 6 1 4) ∉
      defensiveDominatingSet := by
  classical
  have hn : completeSixGraph.distinctVertices.length = 6 :=
    sec2Gadget_paperDefenseBudget_hypotheses_witness.1
  have hnot_cnd : (⟨completeSixGraph, 1, 4⟩ : CliqueNodeDeletionInstance) ∉ cliqueNodeDeletion := by
    rw [mem_cliqueNodeDeletion_iff_disjoint]
    rintro ⟨_, _, X, hXc, hno⟩
    have hcard : Fintype.card {v // v ∈ completeSixGraph.vertices} = 6 := by
      rw [completeSixGraph.card_vertexSubtype]; decide
    have h4 : 4 ≤ (Finset.univ \ X).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hcard]
      change X.card ≤ 1 at hXc; omega
    obtain ⟨Q, hQsub, hQc⟩ := Finset.exists_subset_card_eq h4
    refine hno Q (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hQsub hu)).2)
      ⟨fun u _ w _ hne => ?_, hQc⟩
    obtain ⟨u, hu6⟩ := u; obtain ⟨w, hw6⟩ := w
    have hne' : u ≠ w := fun e => hne (Subtype.ext e)
    rw [Graph.induced_adj, ← Graph.adjBool_eq_true_iff _ _ _]
    simp only [completeSixGraph, List.mem_cons, List.not_mem_nil, or_false] at hu6 hw6
    rcases hu6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hw6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hne' rfl).elim | rfl
  have hmem_paper : sec2GadgetWithBudget completeSixGraph 1 4 (sec2PaperDefenseBudget 6 1 4) ∈
      defensiveDominatingSet := by
    let vs := completeSixGraph.distinctVertices
    let es := sec2CanonEdges completeSixGraph vs
    let ℓ := sec2PaperDefenseBudget 6 1 4
    have hvs6 : vs.length = 6 := hn
    let svs := sec2Verts vs.length 1 4 es.length ℓ
    let X : Finset (Fin vs.length) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    have hXcard : X.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
    have hno : ∀ Q : Finset (Fin vs.length), Disjoint Q X →
        ¬ (_root_.SimpleGraph.fromRel fun i j : Fin vs.length =>
          completeSixGraph.toSimpleGraph.Adj vs[i.1] vs[j.1]).IsNClique 4 Q := fun Q hdj hQ => by
      have hle : Q.card ≤ (Finset.univ \ X).card := Finset.card_le_card fun u hu =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hdj hu⟩
      rw [hQ.card_eq, Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ,
        Fintype.card_fin] at hle
      omega
    obtain ⟨D, hDc, hD⟩ := sec2_fwd (s := 1) (t := 4) (ℓ := ℓ) le_rfl (by rw [hn]; decide)
      (isSec2EdgeList_sec2CanonEdges completeSixGraph vs)
      (isSec2VertList_sec2Verts vs.length 1 4 es.length ℓ) (by omega : 1 ≤ X.card) hno
    have hℓ49 : ℓ = 49 := rfl
    have hDeq : D.card ≤ ℓ := by omega
    let isoS := ofAdjInducedIso svs (sec2Adj es) (sec2Adj_symm es)
    exact ⟨Nat.le_add_left 1 vs.length, by decide,
      (graphIso_defensiveDomSet isoS (vs.length + 1) ℓ).mp ⟨D, hDeq, hD⟩⟩
  have hnot_adj : sec2GadgetWithBudget completeSixGraph 1 4 (sec2DefenseBudget 6 1 4) ∉
      defensiveDominatingMultiset := fun hm =>
    hnot_cnd ((sec2GadgetWithBudget_iff completeSixGraph (s := 1) (t := 4)
      le_rfl le_rfl (by omega) (by rw [hn]; decide)).2 (by simpa only [hn] using hm))
  exact ⟨hnot_cnd, hmem_paper, defensiveDominatingSet_subset_multiset hmem_paper, hnot_adj,
    fun hs => hnot_adj (defensiveDominatingSet_subset_multiset hs)⟩

end Papers.arxiv_2504_14390
