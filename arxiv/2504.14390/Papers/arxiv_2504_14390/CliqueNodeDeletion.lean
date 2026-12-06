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

public import Papers.arxiv_2504_14390.Defs

import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Papers.arxiv_2504_14390.RutenburgGadget

/-!
# `Σ₂ᵖ`-Completeness of `CliqueNodeDeletion` (Theorem 3 and Appendix A)

Formalizes **Theorem 3** (`defensive_domination.tex:267`, Rutenburg 1986)
and the complete reduction from `Existential-2-Level-3-CNF` presented in Appendix A
(`defensive_domination.tex:580–695`) of *A Note on the Complexity of Defensive Domination*
(`arXiv:2504.14390`), proved under standard Lean axioms on canonical `Cslib.Complexity` carriers.

## Main definitions

* `rutenburgReduction`: Rutenburg's polynomial-time many-one reduction mapping an instance of
  strict `Existential-2-Level-3-CNF` with `a` outer variables, `b` inner variables, and `c > 6`
  clauses to a `CliqueNodeDeletion` instance `(G, s, t)` with `s = a * c + 3 * c` and
  `t = max b 1 + c`.

## Main results

* `cliqueNodeDeletion_mem_SigmaP`: `CliqueNodeDeletion ∈ Σ₂ᵖ`.
* `rutenburgReduction_mem_iff`: correctness of Rutenburg's reduction
  (`defensive_domination.tex:635–694`).
* `computableInPolyTime_rutenburgReduction`: polynomial-time computability of
  `rutenburgReduction`.
* `cliqueNodeDeletion_sigmaPHard`: `CliqueNodeDeletion` is `Σ₂ᵖ`-hard.
* `cliqueNodeDeletion_sigmaPComplete`: **Theorem 3** (`defensive_domination.tex:267`) —
  `CliqueNodeDeletion` is `Σ₂ᵖ`-complete.
* `cliqueNodeDeletion_completeFour_witness`: non-degenerate positive and negative witnesses on
  `K₄`.
-/

public section

namespace Papers.arxiv_2504_14390

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### 1. Polynomial-time combinator helpers -/

private theorem polyBoolIte {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {c : α → Bool} {t e : α → β} (hc : ComputableInPolyTime c eA encBool)
    (ht : ComputableInPolyTime t eA eB) (he : ComputableInPolyTime e eA eB) :
    ComputableInPolyTime (fun x => if c x = true then t x else e x) eA eB :=
  have hcd : (fun x => decide (c x = true)) = c := funext fun _ => Bool.decide_eq_true
  ComputableInPolyTime.ite (c := fun x => c x = true) (hcd.symm ▸ hc) ht he

private theorem polyRangeMap {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {n : α → ℕ} {f : α → ℕ → β} (hn : ComputableInPolyTime n eA encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encPair eA encUnary) eB) :
    ComputableInPolyTime (fun x => (List.range (n x)).map (f x)) eA (encList eB) :=
  mapWithInput (f := f) (range.comp hn) hf

private theorem polyRangeFlatMap {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {n : α → ℕ} {f : α → ℕ → List β} (hn : ComputableInPolyTime n eA encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encPair eA encUnary) (encList eB)) :
    ComputableInPolyTime (fun x => (List.range (n x)).flatMap (f x)) eA (encList eB) :=
  flatMapWithInput (f := f) (range.comp hn) hf

private theorem polyBinLe {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f eA encNat) (hg : ComputableInPolyTime g eA encNat) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) eA encBool := by
  have heq : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) :=
    funext fun x => by by_cases h : f x ≤ g x <;> simp [h, show (g x < f x) ↔ ¬ f x ≤ g x by omega]
  rw [heq]; exact bool_not.comp (binary_lt' hg hf)

private theorem polyBinEq {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f eA encNat) (hg : ComputableInPolyTime g eA encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) eA encBool := by
  have heq : (fun x => decide (f x = g x)) =
      fun x => decide (f x ≤ g x) && decide (g x ≤ f x) :=
    funext fun x => by
      by_cases h : f x = g x
      · simp [h]
      · simp [h]; omega
  rw [heq]; exact (polyBinLe hf hg).bool_and' (polyBinLe hg hf)

private theorem polyOfEq {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f eA eB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g eA eB := (funext h) ▸ hf

private theorem polyBoolEq {α : Type} {eA : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f eA encBool) (hg : ComputableInPolyTime g eA encBool) :
    ComputableInPolyTime (fun x => decide (f x = g x)) eA encBool :=
  polyOfEq (polyBoolIte hf hg (bool_not.comp hg)) fun x => by
    dsimp only [Function.comp_apply]; cases f x <;> cases g x <;> simp

private theorem polyUnaryNe {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f eA encUnary) (hg : ComputableInPolyTime g eA encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≠ g x)) eA encBool := by
  have heq : (fun x => decide (f x ≠ g x)) = fun x => !(decide (f x = g x)) :=
    funext fun x => by by_cases h : f x = g x <;> simp [h]
  rw [heq]; exact bool_not.comp (decide_eq' hf hg)

/-! ### 2. Membership: `CliqueNodeDeletion ∈ Σ₂ᵖ` -/

/-- Selects vertices `vs[i]` whose bit `w[i]` is `true`. -/
private def selByBits (vs : List ℕ) (w : List Bool) : List ℕ :=
  ((List.range vs.length).filter fun i => w.getD i false).map fun i => vs.getD i 0

private theorem mem_selByBits {vs : List ℕ} {w : List Bool} {v : ℕ} :
    v ∈ selByBits vs w ↔ ∃ (i : ℕ) (hi : i < vs.length), w.getD i false = true ∧ vs[i] = v := by
  simp only [selByBits, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hw⟩, rfl⟩
    refine ⟨i, hi, hw, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · rintro ⟨i, hi, hw, rfl⟩
    refine ⟨i, ⟨hi, hw⟩, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem nodup_selByBits {vs : List ℕ} (hnd : vs.Nodup) (w : List Bool) :
    (selByBits vs w).Nodup := by
  refine (List.nodup_range.filter _).map_on fun i hi j hj heq => ?_
  have hil := List.mem_range.mp (List.mem_filter.mp hi).1
  have hjl := List.mem_range.mp (List.mem_filter.mp hj).1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil,
    List.getElem?_eq_getElem hjl, Option.getD_some] at heq
  exact (List.Nodup.getElem_inj_iff hnd).mp heq

private theorem selByBits_of_finset (G : Graph) (S : Finset {v // v ∈ G.vertices}) :
    let vs := G.distinctVertices
    let w := (List.range vs.length).map fun i => decide (vs.getD i 0 ∈ S.map (.subtype _))
    w.length = vs.length ∧ (selByBits vs w).toFinset.subtype (· ∈ G.vertices) = S ∧
      (selByBits vs w).length = S.card := by
  intro vs w
  have hw_len : w.length = vs.length := by rw [List.length_map, List.length_range]
  have hsub : ∀ v ∈ selByBits vs w, v ∈ G.vertices := fun v hv => by
    obtain ⟨i, hi, _, rfl⟩ := mem_selByBits.mp hv
    exact Graph.mem_distinctVertices.mp (List.getElem_mem hi)
  have hset : (selByBits vs w).toFinset.subtype (· ∈ G.vertices) = S := by
    ext u
    simp only [Finset.mem_subtype, List.mem_toFinset, mem_selByBits]
    constructor
    · rintro ⟨i, hi, hw, heq⟩
      have hwi : i < w.length := hw_len ▸ hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwi, Option.getD_some] at hw
      simp only [w, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some, heq, decide_eq_true_eq,
        Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists] at hw
      obtain ⟨y, hy, hS, hval⟩ := hw
      exact (show u = ⟨y, hy⟩ from Subtype.ext hval.symm) ▸ hS
    · intro huS
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr u.2)
      refine ⟨i, hi, ?_, heq⟩
      have hwi : i < w.length := hw_len ▸ hi
      have hget : vs.getD i 0 = u.1 := by
        change vs[i]?.getD 0 = u.1; rw [List.getElem?_eq_getElem hi, Option.getD_some, heq]
      change w[i]?.getD false = true
      rw [List.getElem?_eq_getElem hwi, Option.getD_some]
      simp only [w, List.getElem_map, List.getElem_range, hget, decide_eq_true_eq]
      exact Finset.mem_map.mpr ⟨u, huS, rfl⟩
  refine ⟨hw_len, hset, ?_⟩
  rw [← hset, card_subtype_toFinset_eq_length (nodup_selByBits G.nodup_distinctVertices w) hsub]

/-- Executable two-certificate verifier for `CliqueNodeDeletion`. -/
private def cndCheck (x : CliqueNodeDeletionInstance) (w₁ w₂ : List Bool) : Bool :=
  let vs := x.graph.distinctVertices
  let X := selByBits vs w₁
  let Q := selByBits vs w₂
  decide (1 ≤ x.delBudget) && decide (1 ≤ x.cliqueSize) && decide (X.length ≤ x.delBudget) &&
    !(decide (Q.length = x.cliqueSize) && Q.all (fun u => X.all fun z => decide (z ≠ u)) &&
      Q.all fun u => Q.all fun v => decide (u = v) || x.graph.adjBool u v)

private theorem computableInPolyTime_selByBits {α : Type} {eA : α ↪ List Bool}
    {vs : α → List ℕ} {w : α → List Bool}
    (hvs : ComputableInPolyTime vs eA (encList encNat))
    (hw : ComputableInPolyTime w eA encBits) :
    ComputableInPolyTime (fun a => selByBits (vs a) (w a)) eA (encList encNat) :=
  mapWithInput (f := fun a i => (vs a).getD i 0)
    (filterWithInput (test := fun a i => (w a).getD i false)
      (range.comp ((length_list encNat).comp hvs))
      (bitsGetDWithInput (hw.comp (fst eA encUnary)) (snd eA encUnary) false))
    (listGetDWithInput (hvs.comp (fst eA encUnary)) (snd eA encUnary) 0)

/-- `CliqueNodeDeletion` belongs to `Σ₂ᵖ` (`defensive_domination.tex:267, 635`). -/
theorem cliqueNodeDeletion_mem_SigmaP :
    cliqueNodeDeletion ∈ SigmaP 2 encCliqueNodeDeletion := by
  let eP := encPair encCliqueNodeDeletion encBits
  let N₁ : CliqueNodeDeletionInstance → ℕ := fun x => x.graph.distinctVertices.length
  let N₂ : CliqueNodeDeletionInstance × List Bool → ℕ := fun p => p.1.graph.distinctVertices.length
  have hN₁ : ComputableInPolyTime N₁ encCliqueNodeDeletion encUnary :=
    (length_list encNat).comp (by fun_prop)
  have hN₂ : ComputableInPolyTime N₂ eP encUnary := hN₁.comp (fst _ _)
  let D : Set (CliqueNodeDeletionInstance × List Bool) :=
    {q | cndCheck q.1 (q.2.take (N₁ q.1)) (q.2.drop (N₁ q.1)) = true}
  have hD_P : D ∈ P eP := by
    refine ⟨fun q => cndCheck q.1 (q.2.take (N₁ q.1)) (q.2.drop (N₁ q.1)), ?_, fun _ => Iff.rfl⟩
    have hb := ComputableInPolyTime.unary_to_binary
    have hx := fst encCliqueNodeDeletion encBits
    have hG := encCliqueNodeDeletion_graph_polyTime hx
    have hs := encCliqueNodeDeletion_delBudget_polyTime hx
    have ht := encCliqueNodeDeletion_cliqueSize_polyTime hx
    have hvs : ComputableInPolyTime (fun q : CliqueNodeDeletionInstance × List Bool =>
        q.1.graph.distinctVertices) eP (encList encNat) := by fun_prop
    have hw₁ : ComputableInPolyTime (fun q : CliqueNodeDeletionInstance × List Bool =>
        q.2.take (N₁ q.1)) eP encBits := by dsimp only [N₁]; fun_prop
    have hw₂ : ComputableInPolyTime (fun q : CliqueNodeDeletionInstance × List Bool =>
        q.2.drop (N₁ q.1)) eP encBits := by dsimp only [N₁]; fun_prop
    have hX := computableInPolyTime_selByBits hvs hw₁
    have hQ := computableInPolyTime_selByBits hvs hw₂
    have hdisj := allWithInput (test := fun (q : CliqueNodeDeletionInstance × List Bool) (u : ℕ) =>
        (selByBits q.1.graph.distinctVertices (q.2.take (N₁ q.1))).all fun z => decide (z ≠ u)) hQ
      (allWithInput (test := fun (r : (CliqueNodeDeletionInstance × List Bool) × ℕ) (z : ℕ) =>
          decide (z ≠ r.2)) (hX.comp (fst eP encNat))
        (bool_not.comp (polyBinEq (snd (encPair eP encNat) encNat)
          ((snd eP encNat).comp (fst (encPair eP encNat) encNat)))))
    have hclq := allWithInput (test := fun (q : CliqueNodeDeletionInstance × List Bool) (u : ℕ) =>
        (selByBits q.1.graph.distinctVertices (q.2.drop (N₁ q.1))).all fun v =>
          decide (u = v) || q.1.graph.adjBool u v) hQ
      (allWithInput (test := fun (r : (CliqueNodeDeletionInstance × List Bool) × ℕ) (v : ℕ) =>
          decide (r.2 = v) || r.1.1.graph.adjBool r.2 v)
        (hQ.comp (fst eP encNat))
        ((polyBinEq ((snd eP encNat).comp (fst (encPair eP encNat) encNat))
          (snd (encPair eP encNat) encNat)).bool_or'
          (Graph.computableInPolyTime_adjBool_comp
            (hG.comp ((fst eP encNat).comp (fst (encPair eP encNat) encNat)))
            ((snd eP encNat).comp (fst (encPair eP encNat) encNat))
            (snd (encPair eP encNat) encNat))))
    exact ((((polyBinLe (const 1) hs).bool_and' (polyBinLe (const 1) ht)).bool_and'
      (polyBinLe (hb.comp ((length_list encNat).comp hX)) hs)).bool_and'
      (bool_not.comp (((polyBinEq (hb.comp ((length_list encNat).comp hQ)) ht).bool_and'
        hdisj).bool_and' hclq)))
  have hD_Pi0 : D ∈ PiP 0 eP := by rw [PiP_zero]; exact hD_P
  have hD_Pi1 : D ∈ PiP 1 eP := PiP_mono (Nat.zero_le 1) hD_Pi0
  have hC_Sig2 : {p : CliqueNodeDeletionInstance × List Bool |
      ∀ u : List Bool, u.length = N₂ p → (p.1, p.2 ++ u) ∈ D} ∈ SigmaP 2 eP :=
    PiP_subset_SigmaP_succ 1 (mem_PiP_of_forall_append (le_refl 1) hN₂ hD_Pi1)
  have hex := mem_SigmaP_of_exists_length (N := N₁) (by omega : 1 ≤ 2) hN₁ hC_Sig2
  convert hex using 1
  ext x
  rw [mem_cliqueNodeDeletion_iff_disjoint]
  simp only [Set.mem_ofPred_eq, D]
  constructor
  · rintro ⟨hs, ht, X, hXcard, hno⟩
    obtain ⟨hw₁, hXeq, hXlen⟩ := selByBits_of_finset x.graph X
    refine ⟨_, hw₁, fun w₂ _ => ?_⟩
    rw [List.take_append_of_le_length hw₁.ge, List.take_of_length_le hw₁.le,
      List.drop_append_of_le_length hw₁.ge, List.drop_of_length_le hw₁.le, List.nil_append]
    simp only [cndCheck, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      decide_eq_true_eq]
    refine ⟨⟨⟨hs, ht⟩, hXlen.trans_le hXcard⟩, fun hbad => ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbad
    obtain ⟨⟨hQlen, hQdisj⟩, hQadj⟩ := hbad
    set Ql := selByBits x.graph.distinctVertices w₂
    have hQV : ∀ u ∈ Ql, u ∈ x.graph.vertices := fun u hu => by
      obtain ⟨i, hi, _, rfl⟩ := mem_selByBits.mp hu
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hi)
    let Q := Ql.toFinset.subtype (· ∈ x.graph.vertices)
    have hdisj : Disjoint Q X := Finset.disjoint_left.mpr fun u huQ huX => by
      have huX' : u ∈ (selByBits x.graph.distinctVertices _).toFinset.subtype
          (· ∈ x.graph.vertices) := hXeq.symm ▸ huX
      exact hQdisj u.1 (List.mem_toFinset.mp (Finset.mem_subtype.mp huQ))
        u.1 (List.mem_toFinset.mp (Finset.mem_subtype.mp huX')) rfl
    refine hno Q hdisj ⟨fun u hu v hv huv => ?_, ?_⟩
    · have hor := hQadj u.1 (List.mem_toFinset.mp (Finset.mem_subtype.mp hu))
        v.1 (List.mem_toFinset.mp (Finset.mem_subtype.mp hv))
      simp only [Bool.or_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hor
      exact hor.resolve_left fun e => huv (Subtype.ext e)
    · rw [card_subtype_toFinset_eq_length (nodup_selByBits x.graph.nodup_distinctVertices w₂) hQV]
      exact hQlen
  · rintro ⟨w₁, hw₁, hall⟩
    have h0 := hall (List.replicate (N₁ x) false) List.length_replicate
    rw [List.take_append_of_le_length hw₁.ge, List.take_of_length_le hw₁.le] at h0
    simp only [cndCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
    obtain ⟨⟨⟨hs, ht⟩, hXlen⟩, _⟩ := h0
    set Xl := selByBits x.graph.distinctVertices w₁
    have hXV : ∀ u ∈ Xl, u ∈ x.graph.vertices := fun u hu => by
      obtain ⟨i, hi, _, rfl⟩ := mem_selByBits.mp hu
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hi)
    let X := Xl.toFinset.subtype (· ∈ x.graph.vertices)
    refine ⟨hs, ht, X, (card_subtype_toFinset_eq_length
      (nodup_selByBits x.graph.nodup_distinctVertices w₁) hXV).trans_le hXlen,
      fun Q hdisj hQ => ?_⟩
    obtain ⟨hw₂, hQeq, hQlen⟩ := selByBits_of_finset x.graph Q
    have hchk := hall _ hw₂
    rw [List.take_append_of_le_length hw₁.ge, List.take_of_length_le hw₁.le,
      List.drop_append_of_le_length hw₁.ge, List.drop_of_length_le hw₁.le, List.nil_append] at hchk
    simp only [cndCheck, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine Bool.false_ne_true (hchk.2.symm.trans ?_)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Graph.adjBool_eq_true_iff]
    refine ⟨⟨hQlen.trans hQ.card_eq, fun u hu z hz heq => ?_⟩, fun u hu v hv => ?_⟩
    · have hzu : u ∈ Xl := heq ▸ hz
      have huQ : (⟨u, hXV u hzu⟩ : {v // v ∈ x.graph.vertices}) ∈ Q :=
        hQeq ▸ Finset.mem_subtype.mpr (List.mem_toFinset.mpr hu)
      exact Finset.disjoint_left.mp hdisj huQ (Finset.mem_subtype.mpr (List.mem_toFinset.mpr hzu))
    · by_cases huv : u = v
      · exact .inl huv
      · right
        have huV : u ∈ x.graph.vertices := by
          obtain ⟨i, hi, _, rfl⟩ := mem_selByBits.mp hu
          exact Graph.mem_distinctVertices.mp (List.getElem_mem hi)
        have hvV : v ∈ x.graph.vertices := by
          obtain ⟨i, hi, _, rfl⟩ := mem_selByBits.mp hv
          exact Graph.mem_distinctVertices.mp (List.getElem_mem hi)
        have huQ : (⟨u, huV⟩ : {y // y ∈ x.graph.vertices}) ∈ Q :=
          hQeq ▸ Finset.mem_subtype.mpr (List.mem_toFinset.mpr hu)
        have hvQ : (⟨v, hvV⟩ : {y // y ∈ x.graph.vertices}) ∈ Q :=
          hQeq ▸ Finset.mem_subtype.mpr (List.mem_toFinset.mpr hv)
        exact hQ.isClique huQ hvQ fun e => huv (congrArg Subtype.val e)

/-! ### 3. Rutenburg's gadget construction (Appendix A, `defensive_domination.tex:598–634`) -/

/-- Fixed negative instance `(2 K₁, s = 1, t = 1) ∉ cliqueNodeDeletion`. -/
private def cndNo : CliqueNodeDeletionInstance := ⟨⟨[0, 1], []⟩, 1, 1⟩

private theorem cndNo_not_mem : cndNo ∉ cliqueNodeDeletion := by
  rw [mem_cliqueNodeDeletion_iff_disjoint]
  rintro ⟨_, _, X, hXcard, hno⟩
  have hcard : Fintype.card {v // v ∈ cndNo.graph.vertices} = 2 := by
    rw [cndNo.graph.card_vertexSubtype]; decide
  have hpos : 0 < (Finset.univ \ X).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hcard]
    change X.card ≤ 1 at hXcard; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact hno {u} (Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp hu).2)
    ⟨fun a ha b hb hne => (hne ((Finset.mem_singleton.mp ha).trans
      (Finset.mem_singleton.mp hb).symm)).elim, Finset.card_singleton u⟩

/-- Executable test checking `x`'s strict 3-CNF format and variable bounds. -/
private def isValidStrictInput (x : Sigma2ThreeCNF) : Bool :=
  decide (6 < x.matrix.length) && decide (x.numExist ≤ 3 * x.matrix.length) &&
    decide (x.numInner ≤ 3 * x.matrix.length) && x.isStrictBool

/-- **Rutenburg's reduction** (`defensive_domination.tex:598–634`) mapping a strict
`Existential-2-Level-3-CNF` instance `x` to a `CliqueNodeDeletion` instance `(G, s, t)` with
`s = a * c + 3 * c` and `t = max b 1 + c`. -/
@[nolint defsWithUnderscore]
def rutenburgReduction (x : Sigma2ThreeCNF) : CliqueNodeDeletionInstance :=
  if !isValidStrictInput x then cndNo
  else
    let c := x.matrix.length
    let a := min (3 * c) x.numExist
    let b := max (min (3 * c) x.numInner) 1
    ⟨Graph.ofAdj (rutVerts x.matrix a b c) (rutAdj x.matrix a), a * c + 3 * c, b + c⟩


/-- Backward direction of Rutenburg's reduction: a valid outer witness `ν` for `x` produces a
deletion set `X` of size `a * c + 3 * c` leaving Rutenburg's graph `K_t`-free
(`defensive_domination.tex:660–668`). -/
private theorem fin_idxOf_eq_of_val {rvs : List RVert} (hnd : rvs.Nodup)
    {v : Fin rvs.length} {p : RVert} (hp : p ∈ rvs) (he : rvs[v.1] = p) :
    (⟨rvs.idxOf p, List.idxOf_lt_length_of_mem hp⟩ : Fin rvs.length) = v := by
  have hi : rvs.idxOf p < rvs.length := List.idxOf_lt_length_of_mem hp
  exact Fin.ext ((List.Nodup.getElem_inj_iff (h := hnd) (hi := hi) (hj := v.2)).mp
    ((List.getElem_idxOf hi).trans he.symm))

private theorem rutenburg_bwd_no34 {m : CNF ℕ} {a b c : ℕ} (ht : 3 ≤ b + c) {rvs : List RVert}
    (hrvs : IsRutVertList m a b c rvs) {Q : Finset (Fin rvs.length)} (hQc : Q.card = b + c)
    (hQadj : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
      rutDir m a rvs[u.1] rvs[v.1] = true ∨ rutDir m a rvs[v.1] rvs[u.1] = true)
    (okX : Fin a → ℕ) (hokX_lt : ∀ i, okX i < 2)
    (hnoA : ∀ v ∈ Q, rvs[v.1].1 = 0 → ∃ hi : rvs[v.1].2.2.1 < a, rvs[v.1].2.1 = okX ⟨_, hi⟩)
    (okC : Fin c → ℕ) (hokC_lt : ∀ k, okC k < 2)
    (hnoB : ∀ v ∈ Q, rvs[v.1].1 = 2 → ∃ hk : rvs[v.1].2.2.1 < c, rvs[v.1].2.1 = okC ⟨_, hk⟩) :
    (∀ u ∈ Q, rvs[u.1].1 ≠ 3) ∧ (∀ u ∈ Q, rvs[u.1].1 ≠ 4) := by
  classical
  let t := b + c
  refine ⟨fun u hu ht3 => ?_, fun u hu ht4 => ?_⟩
  · rcases (hrvs.2 _).mp (List.getElem_mem u.2) with
      ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
      ⟨i, hi, r₁, hr₁, r₂, hr₂, h0, hh0, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
    all_goals rw [e] at ht3; cases ht3
    let sgn := okX ⟨i, hi⟩
    have hp0 : ((0, (sgn, (i, (if sgn = 1 then r₁ else r₂, 0)))) : RVert) ∈ rvs :=
      (hrvs.2 _).mpr (.inl ⟨sgn, hokX_lt _, i, hi, _, by split <;> assumption, rfl⟩)
    have hp3 : ∀ h : Fin (t - 2), ((3, (i, (r₁, (r₂, h.1)))) : RVert) ∈ rvs := fun h =>
      (hrvs.2 _).mpr (.inr (.inr (.inr (.inl ⟨i, hi, r₁, hr₁, r₂, hr₂, h.1, h.2, rfl⟩))))
    let S : Finset (Fin rvs.length) :=
      insert ⟨rvs.idxOf _, List.idxOf_lt_length_of_mem hp0⟩
        ((Finset.univ : Finset (Fin (t - 2))).image fun h =>
          ⟨rvs.idxOf _, List.idxOf_lt_length_of_mem (hp3 h)⟩)
    have hsub : Q ⊆ S := fun v hv => by
      by_cases hvu : v = u
      · subst hvu
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨h0, hh0⟩, Finset.mem_univ _, fin_idxOf_eq_of_val hrvs.1 (hp3 ⟨h0, hh0⟩) e⟩)
      · have hor := hQadj u hu v hv (Ne.symm hvu); rw [e] at hor
        rcases rutDir_tag3_iff hor with ⟨hv3, hvi, hvr1, hvr2⟩ | ⟨hv0, hvi, hsr⟩
        · rcases (hrvs.2 _).mp (List.getElem_mem v.2) with
            ⟨_, _, _, _, _, _, ev⟩ | ⟨_, _, _, _, ev⟩ | ⟨_, _, _, _, _, _, ev⟩ |
            ⟨_, _, _, _, _, _, hv', hhv', ev⟩ | ⟨_, _, _, _, _, _, _, _, ev⟩ | ⟨_, _, _, _, ev⟩
          all_goals rw [ev] at hv3; cases hv3
          rw [ev] at hvi hvr1 hvr2; dsimp only at hvi hvr1 hvr2
          subst hvi; subst hvr1; subst hvr2
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨⟨hv', hhv'⟩, Finset.mem_univ _, fin_idxOf_eq_of_val hrvs.1 (hp3 ⟨hv', hhv'⟩) ev⟩)
        · obtain ⟨_, hvsgn⟩ := hnoA v hv hv0
          have hvz : rvs[v.1].2.2.2.2 = 0 := by
            rcases (hrvs.2 _).mp (List.getElem_mem v.2) with
              ⟨_, _, _, _, _, _, ev⟩ | ⟨_, _, _, _, ev⟩ | ⟨_, _, _, _, _, _, ev⟩ |
              ⟨_, _, _, _, _, _, _, _, ev⟩ | ⟨_, _, _, _, _, _, _, _, ev⟩ | ⟨_, _, _, _, ev⟩
            (all_goals simp only [ev] at hv0 ⊢); all_goals omega
          have hs_eq : rvs[v.1].2.1 = sgn := by subst hvi; exact hvsgn
          have hr_eq : rvs[v.1].2.2.2.1 = (if sgn = 1 then r₁ else r₂) := by
            rcases hsr with ⟨h1, hr⟩ | ⟨h0', hr⟩ <;> rw [hr, ← hs_eq]
            · simp [h1]
            · simp [h0']
          exact Finset.mem_insert.mpr (.inl (fin_idxOf_eq_of_val hrvs.1 hp0
            (Prod.ext hv0 (Prod.ext hs_eq (Prod.ext hvi (Prod.ext hr_eq hvz))))).symm)
    have hle : Q.card ≤ t - 1 := (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (by
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (t - 2))))
          (f := fun h => (⟨rvs.idxOf _, List.idxOf_lt_length_of_mem (hp3 h)⟩ : Fin rvs.length))
        simp only [Finset.card_univ, Fintype.card_fin] at this; omega))
    omega
  · rcases (hrvs.2 _).mp (List.getElem_mem u.2) with
      ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
      ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨k, hk, p, hp, q, hq, h0, hh0, e⟩ | ⟨_, _, _, _, e⟩
    all_goals rw [e] at ht4; cases ht4
    let kd := okC ⟨k, hk⟩
    have hp2 : ((2, (kd, (k, (if kd = 0 then p else q, 0)))) : RVert) ∈ rvs :=
      (hrvs.2 _).mpr (.inr (.inr (.inl ⟨kd, hokC_lt _, k, hk, _, by split <;> assumption, rfl⟩)))
    have hp4 : ∀ h : Fin (t - 2), ((4, (k, (p, (q, h.1)))) : RVert) ∈ rvs := fun h =>
      (hrvs.2 _).mpr (.inr (.inr (.inr (.inr (.inl ⟨k, hk, p, hp, q, hq, h.1, h.2, rfl⟩)))))
    let S : Finset (Fin rvs.length) :=
      insert ⟨rvs.idxOf _, List.idxOf_lt_length_of_mem hp2⟩
        ((Finset.univ : Finset (Fin (t - 2))).image fun h =>
          ⟨rvs.idxOf _, List.idxOf_lt_length_of_mem (hp4 h)⟩)
    have hsub : Q ⊆ S := fun v hv => by
      by_cases hvu : v = u
      · subst hvu
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨h0, hh0⟩, Finset.mem_univ _, fin_idxOf_eq_of_val hrvs.1 (hp4 ⟨h0, hh0⟩) e⟩)
      · have hor := hQadj u hu v hv (Ne.symm hvu); rw [e] at hor
        rcases rutDir_tag4_iff hor with ⟨hv4, hvk, hvp, hvq⟩ | ⟨hv2, hvk, hsr⟩
        · rcases (hrvs.2 _).mp (List.getElem_mem v.2) with
            ⟨_, _, _, _, _, _, ev⟩ | ⟨_, _, _, _, ev⟩ | ⟨_, _, _, _, _, _, ev⟩ |
            ⟨_, _, _, _, _, _, _, _, ev⟩ | ⟨_, _, _, _, _, _, hv', hhv', ev⟩ | ⟨_, _, _, _, ev⟩
          all_goals rw [ev] at hv4; cases hv4
          rw [ev] at hvk hvp hvq; dsimp only at hvk hvp hvq
          subst hvk; subst hvp; subst hvq
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨⟨hv', hhv'⟩, Finset.mem_univ _, fin_idxOf_eq_of_val hrvs.1 (hp4 ⟨hv', hhv'⟩) ev⟩)
        · obtain ⟨_, hvkd⟩ := hnoB v hv hv2
          have hvz : rvs[v.1].2.2.2.2 = 0 := by
            rcases (hrvs.2 _).mp (List.getElem_mem v.2) with
              ⟨_, _, _, _, _, _, ev⟩ | ⟨_, _, _, _, ev⟩ | ⟨_, _, _, _, _, _, ev⟩ |
              ⟨_, _, _, _, _, _, _, _, ev⟩ | ⟨_, _, _, _, _, _, _, _, ev⟩ | ⟨_, _, _, _, ev⟩
            (all_goals simp only [ev] at hv2 ⊢); all_goals omega
          have hkd_eq : rvs[v.1].2.1 = kd := by subst hvk; exact hvkd
          have hr_eq : rvs[v.1].2.2.2.1 = (if kd = 0 then p else q) := by
            rcases hsr with ⟨h0', hr⟩ | ⟨h1, hr⟩ <;> rw [hr, ← hkd_eq]
            · simp [h0']
            · simp [h1]
          exact Finset.mem_insert.mpr (.inl (fin_idxOf_eq_of_val hrvs.1 hp2
            (Prod.ext hv2 (Prod.ext hkd_eq (Prod.ext hvk (Prod.ext hr_eq hvz))))).symm)
    have hle : Q.card ≤ t - 1 := (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (by
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (t - 2))))
          (f := fun h => (⟨rvs.idxOf _, List.idxOf_lt_length_of_mem (hp4 h)⟩ : Fin rvs.length))
        simp only [Finset.card_univ, Fintype.card_fin] at this; omega))
    omega


private theorem rutenburg_bwd_noXg {x : Sigma2ThreeCNF} (hc : 6 < x.matrix.length)
    (hst : x.IsStrictThreeCNF) {b : ℕ} (hb : 1 ≤ b) {rvs : List RVert}
    (hrvs : IsRutVertList x.matrix x.numExist b x.matrix.length rvs)
    (ν : Fin x.numExist → Bool) (xSat : Fin x.matrix.length → Prop) [DecidablePred xSat]
    (hxSat : ∀ (k : Fin x.matrix.length) (p : Fin 3)
      (hi : (litAt x.matrix k.1 p.1).1 < x.numExist),
      ν ⟨(litAt x.matrix k.1 p.1).1, hi⟩ = (litAt x.matrix k.1 p.1).2 → xSat k)
    {Q : Finset (Fin rvs.length)} (hQc : Q.card = b + x.matrix.length)
    (hQadj : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
      rutDir x.matrix x.numExist rvs[u.1] rvs[v.1] = true ∨
        rutDir x.matrix x.numExist rvs[v.1] rvs[u.1] = true)
    (hnoA : ∀ u ∈ Q, rvs[u.1].1 = 0 →
      ∃ hi : rvs[u.1].2.2.1 < x.numExist, rvs[u.1].2.1 = b2n (ν ⟨rvs[u.1].2.2.1, hi⟩))
    (hnoB : ∀ u ∈ Q, rvs[u.1].1 = 2 →
      ∃ hk : rvs[u.1].2.2.1 < x.matrix.length,
        rvs[u.1].2.1 = (if xSat ⟨rvs[u.1].2.2.1, hk⟩ then 1 else 0))
    (hno4 : ∀ u ∈ Q, rvs[u.1].1 ≠ 4) :
    ∀ u ∈ Q, ¬ (rvs[u.1].1 = 2 ∧ rvs[u.1].2.1 = 0 ∧
      isXGood x.matrix x.numExist rvs[u.1].2.2.1 rvs[u.1].2.2.2.1 = true) :=
  fun u hu ⟨ht2, hkd, hxg⟩ => by
    classical
    obtain ⟨hk, hkd_eq⟩ := hnoB u hu ht2
    have hnot_xsat : ¬ xSat ⟨rvs[u.1].2.2.1, hk⟩ := fun hxs => by
      simp only [hxs, ↓reduceIte] at hkd_eq; omega
    let k : Fin x.matrix.length := ⟨rvs[u.1].2.2.1, hk⟩
    obtain ⟨hQunion, hQa_card, hXg_card, _, _, _⟩ := card_inQClique hst hc hb hrvs k
    let Qa : Finset (Fin rvs.length) := Finset.univ.filter fun v =>
      rvs[v.1].1 = 5 ∧ rvs[v.1].2.1 = k.1
    let Xg : Finset (Fin rvs.length) := Finset.univ.filter fun v =>
      rvs[v.1].1 = 2 ∧ rvs[v.1].2.1 = 0 ∧ rvs[v.1].2.2.1 = k.1 ∧
        isXGood x.matrix x.numExist k.1 rvs[v.1].2.2.2.1 = true
    have hQsub : Q ⊆ Qa ∪ Xg := fun v hv => by
      have hvQk : v ∈ (Finset.univ : Finset (Fin rvs.length)).filter
          (fun w => inQClique x.matrix x.numExist k.1 rvs[w.1] = true) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        by_cases hvu : v = u
        · subst hvu; exact inQClique_tag2_xgood ht2 hkd hxg
        · rcases rutDir_of_xgood ht2 hkd hxg (hQadj u hu v hv (Ne.symm hvu)) with
            ⟨hv2, hne0, hvk⟩ | hvq | hv4
          · obtain ⟨hk', heq'⟩ := hnoB v hv hv2
            have he : (⟨rvs[v.1].2.2.1, hk'⟩ : Fin x.matrix.length) = k := Fin.ext hvk
            rw [he] at heq'; simp only [k, hnot_xsat, ↓reduceIte] at heq'; exact (hne0 heq').elim
          · exact hvq
          · exact (hno4 v hv hv4).elim
      rw [hQunion] at hvQk
      refine (Finset.mem_union.mp hvQk).elim id fun hxv => ?_
      obtain ⟨hv0, _, hhas⟩ := (Finset.mem_filter.mp hxv).2
      obtain ⟨p, hpeq⟩ := (clauseHasLit_iff _ _ _ _).mp hhas
      obtain ⟨hi, hvsgn⟩ := hnoA v hv hv0
      have hi' : (litAt x.matrix k.1 p.1).1 < x.numExist := by rw [hpeq]; exact hi
      have hds : decide (rvs[v.1].2.1 = 1) = ν ⟨rvs[v.1].2.2.1, hi⟩ := by
        rw [hvsgn]; cases ν ⟨rvs[v.1].2.2.1, hi⟩ <;> rfl
      have h1 : (⟨(litAt x.matrix k.1 p.1).1, hi'⟩ : Fin x.numExist) = ⟨rvs[v.1].2.2.1, hi⟩ :=
        Fin.ext (congrArg Prod.fst hpeq)
      exact (hnot_xsat (hxSat k p hi' (by rw [h1, congrArg Prod.snd hpeq, hds]))).elim
    have h1 : Qa.card + Xg.card = b + x.matrix.length - 1 := by
      have h3 := xGoodCount_le_three x.matrix x.numExist k.1
      change Qa.card = _ at hQa_card; change Xg.card = _ at hXg_card; omega
    have hle := (Finset.card_le_card hQsub).trans ((Finset.card_union_le Qa Xg).trans_eq h1)
    omega

private theorem rutenburg_bwd_no50 {x : Sigma2ThreeCNF} (hc : 6 < x.matrix.length)
    (hst : x.IsStrictThreeCNF) {b : ℕ} (hb : 1 ≤ b) {rvs : List RVert}
    (hrvs : IsRutVertList x.matrix x.numExist b x.matrix.length rvs)
    (ν : Fin x.numExist → Bool) {Q : Finset (Fin rvs.length)} (hQc : Q.card = b + x.matrix.length)
    (hQadj : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
      rutDir x.matrix x.numExist rvs[u.1] rvs[v.1] = true ∨
        rutDir x.matrix x.numExist rvs[v.1] rvs[u.1] = true)
    (hnoA : ∀ u ∈ Q, rvs[u.1].1 = 0 →
      ∃ hi : rvs[u.1].2.2.1 < x.numExist, rvs[u.1].2.1 = b2n (ν ⟨rvs[u.1].2.2.1, hi⟩))
    (hno3 : ∀ u ∈ Q, rvs[u.1].1 ≠ 3) (hno4 : ∀ u ∈ Q, rvs[u.1].1 ≠ 4)
    (hnoXg : ∀ u ∈ Q, ¬ (rvs[u.1].1 = 2 ∧ rvs[u.1].2.1 = 0 ∧
      isXGood x.matrix x.numExist rvs[u.1].2.2.1 rvs[u.1].2.2.2.1 = true)) :
    ∀ u ∈ Q, rvs[u.1].1 = 1 ∨ rvs[u.1].1 = 2 := by
  classical
  have hno5 : ∀ u ∈ Q, rvs[u.1].1 ≠ 5 := fun u hu ht5 => by
    rcases (hrvs.2 _).mp (List.getElem_mem u.2) with
      ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
      ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨k, hk, h0, _, e⟩
    all_goals rw [e] at ht5; cases ht5
    obtain ⟨_, _, _, _, _, hsd_card⟩ := card_inQClique hst hc hb hrvs ⟨k, hk⟩
    have hQsub : Q ⊆ (Finset.univ.filter fun v => inQClique x.matrix x.numExist k rvs[v.1] = true) \
        (Finset.univ.filter fun v => rvs[v.1].1 = 2 ∧ rvs[v.1].2.1 = 0 ∧ rvs[v.1].2.2.1 = k ∧
          isXGood x.matrix x.numExist k rvs[v.1].2.2.2.1 = true) := fun v hv => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩, fun hxg => by
        obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hxg).2
        exact hnoXg v hv ⟨h1, h2, h3 ▸ h4⟩⟩
      by_cases hvu : v = u
      · subst hvu; rw [e]; exact inQClique_tag5 _ _ _ _
      · exact rutDir_of_tag5 (e ▸ hQadj u hu v hv (Ne.symm hvu))
    have hle := (Finset.card_le_card hQsub).trans_eq hsd_card; omega
  have hno0 : ∀ u ∈ Q, rvs[u.1].1 ≠ 0 := fun u hu ht0 => by
    rcases (hrvs.2 _).mp (List.getElem_mem u.2) with
      ⟨sgn, _, i, _, r, hr, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
      ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
    all_goals rw [e] at ht0; cases ht0
    obtain ⟨_, _, _, _, _, hsd_card⟩ := card_inQClique hst hc hb hrvs ⟨r, hr⟩
    obtain ⟨v₀, hv₀, hv₀u⟩ := Finset.exists_mem_ne (by omega : 1 < Q.card) u
    have hsame0 : ∀ v ∈ Q, rvs[v.1].1 = 0 → rvs[v.1].2.2.1 = i → rvs[v.1].2.1 = sgn :=
      fun v hv hv0 hvi => by
        obtain ⟨hi_v, hsv⟩ := hnoA v hv hv0
        obtain ⟨hi_u, hsu⟩ := hnoA u hu (by rw [e])
        have hi_eq : (⟨rvs[v.1].2.2.1, hi_v⟩ : Fin x.numExist) = ⟨rvs[u.1].2.2.1, hi_u⟩ :=
          Fin.ext (by simp [e, hvi])
        rw [hsv, hi_eq, ← hsu, e]
    have hq_adj : ∀ v ∈ Q, v ≠ u →
        inQClique x.matrix x.numExist r (0, (sgn, (i, (r, 0)))) = true ∧
          inQClique x.matrix x.numExist r rvs[v.1] = true := fun v hv hvu => by
      rcases rutDir_of_tag0 (e ▸ hQadj u hu v hv (Ne.symm hvu)) with
        ⟨hv0, hnes, hvi⟩ | hv3 | hq
      · exact (hnes (hsame0 v hv hv0 hvi)).elim
      · exact (hno3 v hv hv3).elim
      · exact hq
    have hQsub : Q ⊆ (Finset.univ.filter fun v => inQClique x.matrix x.numExist r rvs[v.1] = true) \
        (Finset.univ.filter fun v => rvs[v.1].1 = 2 ∧ rvs[v.1].2.1 = 0 ∧ rvs[v.1].2.2.1 = r ∧
          isXGood x.matrix x.numExist r rvs[v.1].2.2.2.1 = true) := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        if hvu : v = u then by subst hvu; rw [e]; exact (hq_adj v₀ hv₀ hv₀u).1
        else (hq_adj v hv hvu).2⟩, fun hxg => by
          obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hxg).2
          exact hnoXg v hv ⟨h1, h2, h3 ▸ h4⟩⟩
    have hle := (Finset.card_le_card hQsub).trans_eq hsd_card; omega
  intro u hu
  have h0 := hno0 u hu; have h3 := hno3 u hu; have h4 := hno4 u hu; have h5 := hno5 u hu
  rcases (hrvs.2 _).mp (List.getElem_mem u.2) with
    ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
    ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;>
    rw [e] at h0 h3 h4 h5 ⊢ <;> omega

private theorem rutenburg_bwd_surj12 {m : CNF ℕ} {a b c : ℕ} {rvs : List RVert}
    (hrvs : IsRutVertList m a b c rvs) {Q : Finset (Fin rvs.length)} (hQc : Q.card = b + c)
    (hQadj : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
      rutDir m a rvs[u.1] rvs[v.1] = true ∨ rutDir m a rvs[v.1] rvs[u.1] = true)
    (okC : Fin c → ℕ)
    (hnoB : ∀ u ∈ Q, rvs[u.1].1 = 2 → ∃ hk : rvs[u.1].2.2.1 < c, rvs[u.1].2.1 = okC ⟨_, hk⟩)
    (hnoXg : ∀ u ∈ Q, ¬ (rvs[u.1].1 = 2 ∧ rvs[u.1].2.1 = 0 ∧
      isXGood m a rvs[u.1].2.2.1 rvs[u.1].2.2.2.1 = true))
    (htag12 : ∀ u ∈ Q, rvs[u.1].1 = 1 ∨ rvs[u.1].1 = 2) :
    (∀ j : Fin b, ∃ u ∈ Q.filter (fun u => rvs[u.1].1 = 1), rvs[u.1].2.2.1 = j.1) ∧
    (∀ k : Fin c, ∃ v ∈ Q.filter (fun u => rvs[u.1].1 = 2), rvs[v.1].2.2.1 = k.1) := by
  classical
  have hQ1_inj : ∀ u ∈ Q, ∀ v ∈ Q, rvs[u.1].1 = 1 → rvs[v.1].1 = 1 →
      rvs[u.1].2.2.1 = rvs[v.1].2.2.1 → u = v := fun u hu v hv hu1 hv1 hjv => by
    by_contra hne; exact not_rutDir_same_tag1 hu1 hv1 hjv (hQadj u hu v hv hne)
  have hQ2_inj : ∀ u ∈ Q, ∀ v ∈ Q, rvs[u.1].1 = 2 → rvs[v.1].1 = 2 →
      rvs[u.1].2.2.1 = rvs[v.1].2.2.1 → u = v := fun u hu v hv hu2 hv2 hkv => by
    by_contra hne
    obtain ⟨hku, hkdu⟩ := hnoB u hu hu2; obtain ⟨hkv', hkdv⟩ := hnoB v hv hv2
    have hkdeq : rvs[u.1].2.1 = rvs[v.1].2.1 := by
      rw [hkdu, hkdv, show (⟨rvs[u.1].2.2.1, hku⟩ : Fin c) = ⟨rvs[v.1].2.2.1, hkv'⟩ from
        Fin.ext hkv]
    exact not_rutDir_same_tag2 hu2 hv2 hkdeq hkv
      (fun ⟨h0, hx⟩ => hnoXg u hu ⟨hu2, h0, hx⟩)
      (fun ⟨h0, hx⟩ => hnoXg v hv ⟨hv2, h0, hx⟩) (hQadj u hu v hv hne)
  let Q1 := Q.filter fun u => rvs[u.1].1 = 1
  let Q2 := Q.filter fun u => rvs[u.1].1 = 2
  have h1sub : Q1.image (fun u => rvs[u.1].2.2.1) ⊆ Finset.range b := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    have ht1 := (Finset.mem_filter.mp hu).2
    rcases (hrvs.2 _).mp (List.getElem_mem u.2) with
      ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, j, hj, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
      ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
    all_goals rw [e] at ht1; cases ht1
    rw [e]; exact Finset.mem_range.mpr hj
  have h2sub : Q2.image (fun u => rvs[u.1].2.2.1) ⊆ Finset.range c := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    have ht2 := (Finset.mem_filter.mp hu).2
    rcases (hrvs.2 _).mp (List.getElem_mem u.2) with
      ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, k, hk, _, _, e⟩ |
      ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
    all_goals rw [e] at ht2; cases ht2
    rw [e]; exact Finset.mem_range.mpr hk
  have hc1 : (Q1.image fun u => rvs[u.1].2.2.1).card = Q1.card := Finset.card_image_of_injOn
    fun u₁ h₁ u₂ h₂ he => hQ1_inj u₁ (Finset.mem_filter.mp h₁).1 u₂ (Finset.mem_filter.mp h₂).1
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 he
  have hc2 : (Q2.image fun u => rvs[u.1].2.2.1).card = Q2.card := Finset.card_image_of_injOn
    fun u₁ h₁ u₂ h₂ he => hQ2_inj u₁ (Finset.mem_filter.mp h₁).1 u₂ (Finset.mem_filter.mp h₂).1
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 he
  have h1le : Q1.card ≤ b := hc1 ▸ (Finset.card_le_card h1sub).trans_eq (Finset.card_range b)
  have h2le : Q2.card ≤ c := hc2 ▸ (Finset.card_le_card h2sub).trans_eq (Finset.card_range c)
  have hsum : Q1.card + Q2.card = b + c := by
    have hun : Q = Q1 ∪ Q2 := by
      ext u; simp only [Q1, Q2, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hu => (htag12 u hu).elim (fun h => .inl ⟨hu, h⟩) fun h => .inr ⟨hu, h⟩,
        fun h => h.elim And.left And.left⟩
    have hd : Disjoint Q1 Q2 := Finset.disjoint_left.mpr fun u h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [← Finset.card_union_of_disjoint hd, ← hun, hQc]
  have he1 : Q1.image (fun u => rvs[u.1].2.2.1) = Finset.range b :=
    Finset.eq_of_subset_of_card_le h1sub (by rw [hc1, Finset.card_range]; omega)
  have he2 : Q2.image (fun u => rvs[u.1].2.2.1) = Finset.range c :=
    Finset.eq_of_subset_of_card_le h2sub (by rw [hc2, Finset.card_range]; omega)
  exact ⟨fun j => Finset.mem_image.mp (he1 ▸ Finset.mem_range.mpr j.2),
    fun k => Finset.mem_image.mp (he2 ▸ Finset.mem_range.mpr k.2)⟩

private theorem rutenburg_bwd {x : Sigma2ThreeCNF} (hc : 6 < x.matrix.length)
    (hst : x.IsStrictThreeCNF) {b : ℕ} (hb : 1 ≤ b) (hbi : x.numInner ≤ b)
    {rvs : List RVert} (hrvs : IsRutVertList x.matrix x.numExist b x.matrix.length rvs) :
    let a := x.numExist; let c := x.matrix.length; let t := b + c
    let RG : _root_.SimpleGraph (Fin rvs.length) :=
      _root_.SimpleGraph.fromRel fun u v => rutAdj x.matrix a rvs[u.1] rvs[v.1] = true
    (∃ ν : Fin a → Bool, ¬ ∃ μ : Fin b → Bool, x.matrix.eval (sigma2Assign ν μ) = true) →
    ∃ X : Finset (Fin rvs.length), X.card ≤ a * c + 3 * c ∧
      ∀ Q : Finset (Fin rvs.length), Disjoint Q X → ¬ RG.IsNClique t Q := by
  classical
  rintro a c t RG ⟨ν, hno_μ⟩
  have hnd := hrvs.1
  have hmem_iff := hrvs.2
  have hadj : ∀ u v : Fin rvs.length, RG.Adj u v ↔ rutAdj x.matrix a rvs[u.1] rvs[v.1] = true :=
    fun u v => by
      simp only [RG, SimpleGraph.fromRel_adj]
      rw [rutAdj_symm x.matrix a rvs[v.1] rvs[u.1], or_self]
      exact ⟨And.right, fun h => ⟨fun e => Bool.false_ne_true (by rwa [e, rutAdj_irrefl] at h), h⟩⟩
  let xSat : Fin c → Prop := fun k =>
    ∃ (p : Fin 3) (hi : (litAt x.matrix k.1 p.1).1 < a),
      ν ⟨(litAt x.matrix k.1 p.1).1, hi⟩ = (litAt x.matrix k.1 p.1).2
  let Xx : Finset (Fin rvs.length) := Finset.univ.filter fun u =>
    rvs[u.1].1 = 0 ∧ ∃ hi : rvs[u.1].2.2.1 < a, rvs[u.1].2.1 = b2n (!ν ⟨rvs[u.1].2.2.1, hi⟩)
  let Xc : Finset (Fin rvs.length) := Finset.univ.filter fun u =>
    rvs[u.1].1 = 2 ∧ ∃ hk : rvs[u.1].2.2.1 < c,
      rvs[u.1].2.1 = (if xSat ⟨rvs[u.1].2.2.1, hk⟩ then 0 else 1)
  let X := Xx ∪ Xc
  let posOf : ∀ p, p ∈ rvs → Fin rvs.length := fun p hp =>
    ⟨rvs.idxOf p, List.idxOf_lt_length_of_mem hp⟩
  have hpos_val : ∀ p (hp : p ∈ rvs), rvs[(posOf p hp).1] = p := fun p hp =>
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hp)
  have hXx_card : Xx.card ≤ a * c := by
    have hsub : Xx ⊆ (Finset.univ : Finset (Fin a × Fin c)).image fun ir =>
        posOf (0, (b2n (!ν ir.1), (ir.1.1, (ir.2.1, 0))))
          ((hmem_iff _).mpr (.inl ⟨_, b2n_lt_two _,
            ir.1.1, ir.1.2, ir.2.1, ir.2.2, rfl⟩)) := fun u hu => by
      obtain ⟨ht0, hi, hsgn⟩ := (Finset.mem_filter.mp hu).2
      rcases (hmem_iff _).mp (List.getElem_mem u.2) with
        ⟨sgn, _, i, hi', r, hr', e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
        ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
      all_goals rw [e] at ht0; dsimp only at ht0; try omega
      have hsg : sgn = b2n (!ν ⟨i, hi'⟩) := by
        have h1 : (⟨rvs[u.1].2.2.1, hi⟩ : Fin a) = ⟨i, hi'⟩ := Fin.ext (by simp [e])
        rw [← h1, ← hsgn, e]
      let hs_lt : b2n (!ν ⟨i, hi'⟩) < 2 := b2n_lt_two _
      let hm_u := (hmem_iff _).mpr (.inl ⟨b2n (!ν ⟨i, hi'⟩), hs_lt, i, hi', r, hr', rfl⟩)
      have hveq : rvs[(posOf _ hm_u).1] = rvs[u.1] := by rw [hpos_val _ hm_u, e, hsg]
      exact Finset.mem_image.mpr ⟨(⟨i, hi'⟩, ⟨r, hr'⟩), Finset.mem_univ _,
        Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hveq)⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hXc_card : Xc.card ≤ 3 * c := by
    have hsub : Xc ⊆ (Finset.univ : Finset (Fin c × Fin 3)).image fun kp =>
        posOf (2, (if xSat kp.1 then 0 else 1, (kp.1.1, (kp.2.1, 0))))
          ((hmem_iff _).mpr (.inr (.inr (.inl ⟨_, by split <;> omega,
            kp.1.1, kp.1.2, kp.2.1, kp.2.2, rfl⟩)))) := fun u hu => by
      obtain ⟨ht2, hk, hkd⟩ := (Finset.mem_filter.mp hu).2
      rcases (hmem_iff _).mp (List.getElem_mem u.2) with
        ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨kd, _, k₀, hk', p, hp', e⟩ |
        ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
      all_goals rw [e] at ht2; dsimp only at ht2; try omega
      have hke : kd = (if xSat ⟨k₀, hk'⟩ then 0 else 1) := by
        have h1 : (⟨rvs[u.1].2.2.1, hk⟩ : Fin c) = ⟨k₀, hk'⟩ := Fin.ext (by simp [e])
        rw [← h1, ← hkd, e]
      let hkd_lt : (if xSat ⟨k₀, hk'⟩ then 0 else 1) < 2 := by split <;> omega
      let hm_u := (hmem_iff _).mpr (.inr (.inr (.inl ⟨_, hkd_lt, k₀, hk', p, hp', rfl⟩)))
      have hveq : rvs[(posOf _ hm_u).1] = rvs[u.1] := by rw [hpos_val _ hm_u, e, hke]
      exact Finset.mem_image.mpr ⟨(⟨k₀, hk'⟩, ⟨p, hp'⟩), Finset.mem_univ _,
        Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hveq)⟩
    have hfc : (Finset.univ : Finset (Fin c × Fin 3)).card = c * 3 := by simp
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by omega))
  refine ⟨X, (Finset.card_union_le Xx Xc).trans (Nat.add_le_add hXx_card hXc_card),
    fun Q hQdisj hQ => ?_⟩
  have hnotX : ∀ u ∈ Q, u ∉ X := fun u hu => Finset.disjoint_left.mp hQdisj hu
  have hQadj : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
      rutDir x.matrix a rvs[u.1] rvs[v.1] = true ∨ rutDir x.matrix a rvs[v.1] rvs[u.1] = true :=
    fun u hu v hv hne => Bool.or_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ((hadj u v).mp (hQ.isClique hu hv hne))).2
  have hnoA : ∀ u ∈ Q, rvs[u.1].1 = 0 →
      ∃ hi : rvs[u.1].2.2.1 < a, rvs[u.1].2.1 = b2n (ν ⟨rvs[u.1].2.2.1, hi⟩) := fun u hu ht0 => by
    rcases (hmem_iff _).mp (List.getElem_mem u.2) with
      ⟨sgn, hsgn, i, hi, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
      ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
    all_goals rw [e] at ht0; cases ht0
    have hi' : rvs[u.1].2.2.1 < a := by simpa [e] using hi
    refine ⟨hi', ?_⟩
    have hn : rvs[u.1].2.1 ≠ b2n (!ν ⟨rvs[u.1].2.2.1, hi'⟩) := fun hs =>
      hnotX u hu (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, by rw [e], hi', hs⟩))
    have hsgn' : rvs[u.1].2.1 < 2 := by simpa [e] using hsgn
    exact b2n_ne_not _ hsgn' hn
  have hnoB : ∀ u ∈ Q, rvs[u.1].1 = 2 →
      ∃ hk : rvs[u.1].2.2.1 < c,
        rvs[u.1].2.1 = (if xSat ⟨rvs[u.1].2.2.1, hk⟩ then 1 else 0) := fun u hu ht2 => by
    rcases (hmem_iff _).mp (List.getElem_mem u.2) with
      ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨kd, hkd, k, hk, _, _, e⟩ |
      ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
    all_goals rw [e] at ht2; cases ht2
    have hk' : rvs[u.1].2.2.1 < c := by simpa [e] using hk
    refine ⟨hk', ?_⟩
    have hn : rvs[u.1].2.1 ≠ (if xSat ⟨rvs[u.1].2.2.1, hk'⟩ then 0 else 1) := fun hs =>
      hnotX u hu (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, by rw [e], hk', hs⟩))
    have hkd' : rvs[u.1].2.1 < 2 := by simpa [e] using hkd
    by_cases hxs : xSat ⟨rvs[u.1].2.2.1, hk'⟩ <;> simp [hxs] at hn ⊢ <;> omega
  obtain ⟨hno3, hno4⟩ := rutenburg_bwd_no34 (by omega) hrvs hQ.card_eq hQadj
    (fun i => b2n (ν i)) (fun i => b2n_lt_two _) hnoA
    (fun k => if xSat k then 1 else 0) (fun k => by split <;> omega) hnoB
  have hnoXg := rutenburg_bwd_noXg hc hst hb hrvs ν xSat
    (fun k p hi h => ⟨p, hi, h⟩) hQ.card_eq hQadj hnoA hnoB hno4
  have htag12 := rutenburg_bwd_no50 hc hst hb hrvs ν hQ.card_eq hQadj hnoA hno3 hno4 hnoXg
  obtain ⟨hQ1_surj, hQ2_surj⟩ := rutenburg_bwd_surj12 hrvs hQ.card_eq hQadj
    (fun k => if xSat k then 1 else 0) hnoB hnoXg htag12
  let μ : Fin b → Bool := fun j => decide (rvs[(Classical.choose (hQ1_surj j)).1].2.1 = 1)
  refine hno_μ ⟨μ, (strict_eval_eq_true_iff hst (sigma2Assign ν μ)).mpr fun k => ?_⟩
  obtain ⟨v, hv2, hvk⟩ := hQ2_surj k
  obtain ⟨hvQ, hvt2⟩ := Finset.mem_filter.mp hv2
  obtain ⟨hk', hvkd⟩ := hnoB v hvQ hvt2
  have hkeq : (⟨rvs[v.1].2.2.1, hk'⟩ : Fin c) = k := Fin.ext hvk
  rw [hkeq] at hvkd
  by_cases hxs : xSat k
  · obtain ⟨p, hi, hsat⟩ := hxs
    exact ⟨p, (sigma2Assign_of_lt ν μ ⟨_, hi⟩).trans hsat⟩
  · simp only [hxs, ↓reduceIte] at hvkd
    have hvp3 : rvs[v.1].2.2.2.1 < 3 := by
      rcases (hmem_iff _).mp (List.getElem_mem v.2) with
        ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, p, hp, e⟩ |
        ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
      all_goals rw [e] at hvt2; cases hvt2
      simpa [e] using hp
    let p : Fin 3 := ⟨rvs[v.1].2.2.2.1, hvp3⟩
    have hnxg : ¬ (litAt x.matrix k.1 p.1).1 < x.numExist := fun hlt =>
      hnoXg v hvQ ⟨hvt2, hvkd, decide_eq_true (by rwa [hvk])⟩
    have hlt_ab : (litAt x.matrix k.1 p.1).1 < x.numExist + b := by
      have hcl := List.getElem_mem k.2
      have hp : p.1 < x.matrix[k.1].length := by rw [(hst _ hcl).1]; exact p.2
      have hle : litAt x.matrix k.1 p.1 = x.matrix[k.1][p.1] := litAt_eq_getElem k.2 hp
      have hbd := (hst _ hcl).2.2 _ (List.getElem_mem hp)
      rw [← hle] at hbd; omega
    refine ⟨p, ?_⟩
    have hsub : (litAt x.matrix k.1 p.1).1 - x.numExist < b := by omega
    let j : Fin b := ⟨(litAt x.matrix k.1 p.1).1 - x.numExist, hsub⟩
    have hadd : (litAt x.matrix k.1 p.1).1 = x.numExist + j.1 :=
      (Nat.add_sub_of_le (not_lt.mp hnxg)).symm
    change sigma2Assign ν μ (litAt x.matrix k.1 p.1).1 = (litAt x.matrix k.1 p.1).2
    rw [hadd, sigma2Assign_add ν μ j]
    obtain ⟨hu1, huj⟩ := Classical.choose_spec (hQ1_surj j)
    obtain ⟨huQ, hut1⟩ := Finset.mem_filter.mp hu1
    exact rutDir_ygood_tag1 hvt2 hvkd hut1 hvk hnxg huj
      (hQadj v hvQ _ huQ fun e => by rw [e, hut1] at hvt2; cases hvt2)

/-- Correctness of Rutenburg's reduction (`defensive_domination.tex:635–694`). -/
theorem rutenburgReduction_mem_iff (x : Sigma2ThreeCNF) :
    rutenburgReduction x ∈ cliqueNodeDeletion ↔ x ∈ strictSigma2ThreeCNF := by
  unfold rutenburgReduction
  by_cases hv : isValidStrictInput x = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hv' := hv
    simp only [isValidStrictInput, Bool.and_eq_true, decide_eq_true_eq,
      Sigma2ThreeCNF.isStrictBool_eq_true_iff] at hv'
    obtain ⟨⟨⟨hc, ha_le⟩, hb_le⟩, hst⟩ := hv'
    rw [Nat.min_eq_right ha_le, Nat.min_eq_right hb_le]
    set a := x.numExist; set c := x.matrix.length; set b := max x.numInner 1
    have hb1 : 1 ≤ b := le_max_right _ _
    have hbi : x.numInner ≤ b := le_max_left _ _
    rw [show (x ∈ strictSigma2ThreeCNF) ↔ x.Holds from by
      exact ⟨fun h => h.2.2.2.2, fun h => ⟨hc, ha_le, hb_le, hst, h⟩⟩, holds_iff_padded hst]
    rw [mem_cliqueNodeDeletion_iff_disjoint]
    simp only [show 1 ≤ a * c + 3 * c by omega, show 1 ≤ b + c by omega, true_and]
    set rvs := rutVerts x.matrix a b c
    have hiso := ofAdjInducedIso rvs (rutAdj x.matrix a) (rutAdj_symm x.matrix a)
    let RG : _root_.SimpleGraph (Fin rvs.length) :=
      _root_.SimpleGraph.fromRel fun u v => rutAdj x.matrix a rvs[u.1] rvs[v.1] = true
    have htr : (∃ X : Finset {v // v ∈ (Graph.ofAdj rvs (rutAdj x.matrix a)).vertices},
        X.card ≤ a * c + 3 * c ∧ ∀ Q, Disjoint Q X →
          ¬ (Graph.ofAdj rvs (rutAdj x.matrix a)).induced.IsNClique (b + c) Q) ↔
        (∃ X : Finset (Fin rvs.length), X.card ≤ a * c + 3 * c ∧
          ∀ Q, Disjoint Q X → ¬ RG.IsNClique (b + c) Q) := by
      constructor
      · rintro ⟨X, hXc, hno⟩
        refine ⟨X.map hiso.symm.toEquiv.toEmbedding, (Finset.card_map _).trans_le hXc,
          fun Q hQd hQ => hno (Q.map hiso.toEquiv.toEmbedding)
            (Finset.disjoint_left.mpr fun w hwQ hwX => by
              obtain ⟨u, huQ, rfl⟩ := Finset.mem_map.mp hwQ
              exact Finset.disjoint_left.mp hQd huQ
                (Finset.mem_map.mpr ⟨hiso u, hwX, hiso.symm_apply_apply u⟩))
            ⟨fun w₁ h₁ w₂ h₂ hne => by
              obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp h₁
              obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp h₂
              exact hiso.map_adj_iff.mpr (hQ.isClique hu₁ hu₂ fun e => hne (congrArg hiso e)),
             (Finset.card_map _).trans hQ.card_eq⟩⟩
      · rintro ⟨X, hXc, hno⟩
        refine ⟨X.map hiso.toEquiv.toEmbedding, (Finset.card_map _).trans_le hXc,
          fun Q hQd hQ => hno (Q.map hiso.symm.toEquiv.toEmbedding)
            (Finset.disjoint_left.mpr fun u huQ huX => by
              obtain ⟨w, hwQ, rfl⟩ := Finset.mem_map.mp huQ
              exact Finset.disjoint_left.mp hQd hwQ
                (Finset.mem_map.mpr ⟨hiso.symm w, huX, hiso.apply_symm_apply w⟩))
            ⟨fun u₁ h₁ u₂ h₂ hne => by
              obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_map.mp h₁
              obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_map.mp h₂
              exact hiso.symm.map_adj_iff.mpr
                (hQ.isClique hw₁ hw₂ fun e => hne (congrArg hiso.symm e)),
             (Finset.card_map _).trans hQ.card_eq⟩⟩
    rw [htr]
    have hrvs := isRutVertList_rutVerts x.matrix a b c
    exact ⟨rutenburg_fwd hc hst hb1 hbi hrvs, rutenburg_bwd hc hst hb1 hbi hrvs⟩
  · have hvf : isValidStrictInput x = false := Bool.eq_false_iff.mpr hv
    simp only [hvf, Bool.not_false, ↓reduceIte, cndNo_not_mem, false_iff]
    rintro ⟨hc, ha, hb, hst, _⟩
    refine hv ?_
    simp only [isValidStrictInput, Bool.and_eq_true, decide_eq_true_eq,
      Sigma2ThreeCNF.isStrictBool_eq_true_iff]
    exact ⟨⟨⟨hc, ha⟩, hb⟩, hst⟩

/-! ### 5. Polynomial-time computability and Theorem 3 -/

private theorem polyLitAt {α : Type} {eA : α ↪ List Bool}
    {m : α → CNF ℕ} {k p : α → ℕ}
    (hm : ComputableInPolyTime m eA encCNF)
    (hk : ComputableInPolyTime k eA encUnary)
    (hp : ComputableInPolyTime p eA encUnary) :
    ComputableInPolyTime (fun x => litAt (m x) (k x) (p x)) eA (encPair encNat encBool) :=
  listGetDWithInput (listGetDWithInput hm hk []) hp (0, false)

private theorem polyIsXGood {α : Type} {eA : α ↪ List Bool}
    {m : α → CNF ℕ} {a k p : α → ℕ}
    (hm : ComputableInPolyTime m eA encCNF)
    (ha : ComputableInPolyTime a eA encNat)
    (hk : ComputableInPolyTime k eA encUnary)
    (hp : ComputableInPolyTime p eA encUnary) :
    ComputableInPolyTime (fun x => isXGood (m x) (a x) (k x) (p x)) eA encBool :=
  binary_lt' ((fst encNat encBool).comp (polyLitAt hm hk hp)) ha

private theorem polyInQClique {α : Type} {eA : α ↪ List Bool}
    {m : α → CNF ℕ} {a : α → ℕ} {k : α → ℕ} {u : α → RVert}
    (hm : ComputableInPolyTime m eA encCNF)
    (ha : ComputableInPolyTime a eA encNat)
    (hk : ComputableInPolyTime k eA encUnary)
    (hu : ComputableInPolyTime u eA encRVert) :
    ComputableInPolyTime (fun x => inQClique (m x) (a x) (k x) (u x)) eA encBool := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hu0 := (fst encUnary _).comp hu
  have hr1 := (snd encUnary _).comp hu
  have hu1 := (fst encUnary _).comp hr1
  have hr2 := (snd encUnary _).comp hr1
  have hu2 := (fst encUnary _).comp hr2
  have hr3 := (snd encUnary _).comp hr2
  have hu3 := (fst encUnary _).comp hr3
  have hlitEq : ∀ p : ℕ, ComputableInPolyTime
      (fun x => decide (litAt (m x) (k x) p = ((u x).2.2.1, decide ((u x).2.1 = 1))))
      eA encBool := fun p => by
    have hl := polyLitAt hm hk (const p)
    have hfn : (fun x => decide (litAt (m x) (k x) p = ((u x).2.2.1, decide ((u x).2.1 = 1)))) =
        fun x => decide ((litAt (m x) (k x) p).1 = (u x).2.2.1) &&
          decide ((litAt (m x) (k x) p).2 = decide ((u x).2.1 = 1)) :=
      funext fun x => by cases litAt (m x) (k x) p; simp [Prod.mk.injEq]
    rw [hfn]
    exact (polyBinEq ((fst encNat encBool).comp hl) (hb.comp hu2)).bool_and'
      (polyBoolEq ((snd encNat encBool).comp hl) (decide_eq' hu1 (const 1)))
  exact (((decide_eq' hu0 (const 5)).bool_and' (decide_eq' hu1 hk)).bool_or'
    ((((decide_eq' hu0 (const 2)).bool_and' (decide_eq' hu1 (const 0))).bool_and'
      (decide_eq' hu2 hk)).bool_and' (polyIsXGood hm ha hk hu3))).bool_or'
    (((decide_eq' hu0 (const 0)).bool_and' (decide_eq' hu3 hk)).bool_and'
      (((hlitEq 0).bool_or' (hlitEq 1)).bool_or' (hlitEq 2)))

private theorem polyRutDir :
    let eI := encPair encSigma2ThreeCNF (encPair encRVert encRVert)
    ComputableInPolyTime
      (fun q : Sigma2ThreeCNF × (RVert × RVert) =>
        rutDir q.1.matrix (min (3 * q.1.matrix.length) q.1.numExist) q.2.1 q.2.2)
      eI encBool := by
  intro eI
  have hb := ComputableInPolyTime.unary_to_binary
  have hx := fst encSigma2ThreeCNF (encPair encRVert encRVert)
  have hm := computableInPolyTime_matrix hx
  have hc := (length_list (encList (encPair encNat encBool))).comp hm
  have haU := binary_min_unary' (unary_mul.comp ((const 3).prod hc))
    (computableInPolyTime_numExist hx)
  have ha := hb.comp haU
  have hp := snd encSigma2ThreeCNF (encPair encRVert encRVert)
  have hu := (fst encRVert encRVert).comp hp
  have hv := (snd encRVert encRVert).comp hp
  have proj0 : ∀ {w : _ → RVert}, ComputableInPolyTime w eI encRVert →
      ComputableInPolyTime (fun x => (w x).1) eI encUnary := fun hw => (fst encUnary _).comp hw
  have proj1 : ∀ {w : _ → RVert}, ComputableInPolyTime w eI encRVert →
      ComputableInPolyTime (fun x => (w x).2.1) eI encUnary :=
    fun hw => (fst encUnary _).comp ((snd encUnary _).comp hw)
  have proj2 : ∀ {w : _ → RVert}, ComputableInPolyTime w eI encRVert →
      ComputableInPolyTime (fun x => (w x).2.2.1) eI encUnary :=
    fun hw => (fst encUnary _).comp ((snd encUnary _).comp ((snd encUnary _).comp hw))
  have proj3 : ∀ {w : _ → RVert}, ComputableInPolyTime w eI encRVert →
      ComputableInPolyTime (fun x => (w x).2.2.2.1) eI encUnary :=
    fun hw => (fst encUnary _).comp
      ((snd encUnary _).comp ((snd encUnary _).comp ((snd encUnary _).comp hw)))
  have hu0 := proj0 hu; have hu1 := proj1 hu; have hu2 := proj2 hu; have hu3 := proj3 hu
  have hv0 := proj0 hv; have hv1 := proj1 hv; have hv2 := proj2 hv; have hv3 := proj3 hv
  have hqu : ComputableInPolyTime (fun x : Sigma2ThreeCNF × (RVert × RVert) => qClauseOf x.2.1)
      eI encUnary :=
    polyOfEq (ComputableInPolyTime.ite (c := fun x => x.2.1.1 = 5) (decide_eq' hu0 (const 5)) hu1
      (ComputableInPolyTime.ite (c := fun x => x.2.1.1 = 2) (decide_eq' hu0 (const 2)) hu2 hu3))
      fun x => by
        simp [qClauseOf_ite]
  have hqv : ComputableInPolyTime (fun x : Sigma2ThreeCNF × (RVert × RVert) => qClauseOf x.2.2)
      eI encUnary :=
    polyOfEq (ComputableInPolyTime.ite (c := fun x => x.2.2.1 = 5) (decide_eq' hv0 (const 5)) hv1
      (ComputableInPolyTime.ite (c := fun x => x.2.2.1 = 2) (decide_eq' hv0 (const 2)) hv2 hv3))
      fun x => by
        simp [qClauseOf_ite]
  have hr1a := (((decide_eq' hu0 (const 0)).bool_and' (decide_eq' hv0 (const 0))).bool_and'
    (polyUnaryNe hu1 hv1)).bool_and' (decide_eq' hu2 hv2)
  have hr1b := ((((decide_eq' hu0 (const 3)).bool_and' (decide_eq' hv0 (const 3))).bool_and'
    (decide_eq' hu1 hv1)).bool_and' (decide_eq' hu2 hv2)).bool_and' (decide_eq' hu3 hv3)
  have hr1c := (((decide_eq' hu0 (const 3)).bool_and' (decide_eq' hv0 (const 0))).bool_and'
    (decide_eq' hu1 hv2)).bool_and'
    (((decide_eq' hv1 (const 1)).bool_and' (decide_eq' hv3 hu2)).bool_or'
      ((decide_eq' hv1 (const 0)).bool_and' (decide_eq' hv3 hu3)))
  have hr2a := (((decide_eq' hu0 (const 2)).bool_and' (decide_eq' hv0 (const 2))).bool_and'
    (polyUnaryNe hu1 hv1)).bool_and' (decide_eq' hu2 hv2)
  have hr2b := ((((decide_eq' hu0 (const 4)).bool_and' (decide_eq' hv0 (const 4))).bool_and'
    (decide_eq' hu1 hv1)).bool_and' (decide_eq' hu2 hv2)).bool_and' (decide_eq' hu3 hv3)
  have hr2c := (((decide_eq' hu0 (const 4)).bool_and' (decide_eq' hv0 (const 2))).bool_and'
    (decide_eq' hu1 hv2)).bool_and'
    (((decide_eq' hv1 (const 0)).bool_and' (decide_eq' hv3 hu2)).bool_or'
      ((decide_eq' hv1 (const 1)).bool_and' (decide_eq' hv3 hu3)))
  have hr3 := ((decide_eq' hqu hqv).bool_and' (polyInQClique hm ha hqu hu)).bool_and'
    (polyInQClique hm ha hqu hv)
  have hlu := polyLitAt hm hu2 hu3
  have hr4 := ((((decide_eq' hu0 (const 2)).bool_and' (decide_eq' hu1 (const 0))).bool_and'
    (bool_not.comp (polyIsXGood hm ha hu2 hu3))).bool_and' (decide_eq' hv0 (const 1))).bool_and'
    ((bool_not.comp (polyBinEq (hb.comp hv2)
      (binary_sub' ((fst encNat encBool).comp hlu) ha))).bool_or'
      (polyBoolEq (decide_eq' hv1 (const 1)) ((snd encNat encBool).comp hlu)))
  have hr5 := (((decide_eq' hu0 (const 2)).bool_and' (decide_eq' hu1 (const 1))).bool_and'
    (decide_eq' hu3 (const 0))).bool_and' (decide_eq' hv0 (const 1))
  have hr6 := ((decide_eq' hu0 (const 1)).bool_and' (decide_eq' hv0 (const 1))).bool_and'
    (polyUnaryNe hu2 hv2)
  have hbyu := (decide_eq' hu0 (const 2)).bool_and'
    ((decide_eq' hu1 (const 1)).bool_or' (bool_not.comp (polyIsXGood hm ha hu2 hu3)))
  have hbyv := (decide_eq' hv0 (const 2)).bool_and'
    ((decide_eq' hv1 (const 1)).bool_or' (bool_not.comp (polyIsXGood hm ha hv2 hv3)))
  have hr7 := (hbyu.bool_and' hbyv).bool_and' (polyUnaryNe hu2 hv2)
  exact ((((((((((hr1a.bool_or' hr1b).bool_or' hr1c).bool_or' hr2a).bool_or' hr2b).bool_or'
    hr2c).bool_or' hr3).bool_or' hr4).bool_or' hr5).bool_or' hr6).bool_or' hr7)

private theorem polyRutNe :
    ComputableInPolyTime (fun p : RVert × RVert => decide (p.1 ≠ p.2))
      (encPair encRVert encRVert) encBool := by
  have hu := fst encRVert encRVert; have hv := snd encRVert encRVert
  have r1u := (snd encUnary _).comp hu; have r1v := (snd encUnary _).comp hv
  have r2u := (snd encUnary _).comp r1u; have r2v := (snd encUnary _).comp r1v
  have r3u := (snd encUnary _).comp r2u; have r3v := (snd encUnary _).comp r2v
  refine polyOfEq (((((polyUnaryNe ((fst encUnary _).comp hu) ((fst encUnary _).comp hv)).bool_or'
    (polyUnaryNe ((fst encUnary _).comp r1u) ((fst encUnary _).comp r1v))).bool_or'
    (polyUnaryNe ((fst encUnary _).comp r2u) ((fst encUnary _).comp r2v))).bool_or'
    (polyUnaryNe ((fst encUnary _).comp r3u) ((fst encUnary _).comp r3v))).bool_or'
    (polyUnaryNe ((snd encUnary _).comp r3u) ((snd encUnary _).comp r3v))) ?_
  rintro ⟨⟨a0, a1, a2, a3, a4⟩, ⟨b0, b1, b2, b3, b4⟩⟩
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;>
    by_cases h3 : a3 = b3 <;> by_cases h4 : a4 = b4 <;> simp [h0, h1, h2, h3, h4]

private theorem polyRutAdj :
    ComputableInPolyTime
      (fun q : Sigma2ThreeCNF × (RVert × RVert) =>
        rutAdj q.1.matrix (min (3 * q.1.matrix.length) q.1.numExist) q.2.1 q.2.2)
      (encPair encSigma2ThreeCNF (encPair encRVert encRVert)) encBool := by
  have hp := snd encSigma2ThreeCNF (encPair encRVert encRVert)
  have hswap : ComputableInPolyTime
      (fun q : Sigma2ThreeCNF × (RVert × RVert) => (q.1, (q.2.2, q.2.1)))
      (encPair encSigma2ThreeCNF (encPair encRVert encRVert))
      (encPair encSigma2ThreeCNF (encPair encRVert encRVert)) :=
    (fst encSigma2ThreeCNF _).prod
      (((snd encRVert encRVert).comp hp).prod ((fst encRVert encRVert).comp hp))
  exact polyOfEq ((polyRutNe.comp hp).bool_and'
    (polyRutDir.bool_or' (polyRutDir.comp hswap))) fun _ => rfl

private theorem polyMkRVert {α : Type} {eA : α ↪ List Bool} {f0 f1 f2 f3 f4 : α → ℕ}
    (h0 : ComputableInPolyTime f0 eA encUnary) (h1 : ComputableInPolyTime f1 eA encUnary)
    (h2 : ComputableInPolyTime f2 eA encUnary) (h3 : ComputableInPolyTime f3 eA encUnary)
    (h4 : ComputableInPolyTime f4 eA encUnary) :
    ComputableInPolyTime (fun x => ((f0 x, (f1 x, (f2 x, (f3 x, f4 x)))) : RVert))
      eA encRVert :=
  h0.prod (h1.prod (h2.prod (h3.prod h4)))


private def rutVertsPoly (x : Sigma2ThreeCNF) : List RVert :=
  rutVerts x.matrix (min (3 * x.matrix.length) x.numExist)
    (max (min (3 * x.matrix.length) x.numInner) 1) x.matrix.length

private theorem polyMatLen :
    ComputableInPolyTime (fun x : Sigma2ThreeCNF => x.matrix.length)
      encSigma2ThreeCNF encUnary :=
  (length_list _).comp (computableInPolyTime_matrix id')

private theorem polyRutVertsA :
    ComputableInPolyTime (fun x : Sigma2ThreeCNF =>
      let a := min (3 * x.matrix.length) x.numExist
      let b := max (min (3 * x.matrix.length) x.numInner) 1
      let c := x.matrix.length
      let v0 : List RVert := (List.range 2).flatMap fun sgn =>
        (List.range a).flatMap fun i => (List.range c).map fun r => (0, (sgn, (i, (r, 0))))
      let v1 : List RVert := (List.range 2).flatMap fun sgn =>
        (List.range b).map fun j => (1, (sgn, (j, (0, 0))))
      let v2 : List RVert := (List.range 2).flatMap fun kd =>
        (List.range c).flatMap fun k => (List.range 3).map fun p => (2, (kd, (k, (p, 0))))
      (v0 ++ v1) ++ v2) encSigma2ThreeCNF (encList encRVert) := by
  have hc := polyMatLen
  have hm := computableInPolyTime_matrix id'
  have hb := ComputableInPolyTime.unary_to_binary
  have haN := computableInPolyTime_numExist id'
  have hbN := computableInPolyTime_numInner id'
  have h3c := unary_mul.comp ((const 3).prod hc)
  let aU : Sigma2ThreeCNF → ℕ := fun x => min (3 * x.matrix.length) x.numExist
  let bU : Sigma2ThreeCNF → ℕ := fun x => max (min (3 * x.matrix.length) x.numInner) 1
  let tU : Sigma2ThreeCNF → ℕ := fun x => bU x + x.matrix.length
  have haU : ComputableInPolyTime aU encSigma2ThreeCNF encUnary := binary_min_unary' h3c haN
  have hbU : ComputableInPolyTime bU encSigma2ThreeCNF encUnary :=
    unary_max.comp ((binary_min_unary' h3c hbN).prod (const 1))
  have htU : ComputableInPolyTime tU encSigma2ThreeCNF encUnary := unary_add.comp (hbU.prod hc)
  have htm2 := unary_sub.comp (htU.prod (const 2))
  have c0 : ∀ {α eA}, ComputableInPolyTime (fun _ : α => 0) eA encUnary := const 0
  have hv0 : ComputableInPolyTime (fun x : Sigma2ThreeCNF =>
      (List.range 2).flatMap fun sgn => (List.range (aU x)).flatMap fun i =>
        (List.range x.matrix.length).map fun r => ((0, (sgn, (i, (r, 0)))) : RVert))
      encSigma2ThreeCNF (encList encRVert) :=
    let e1 := encPair encSigma2ThreeCNF encUnary
    let e2 := encPair e1 encUnary
    polyRangeFlatMap (f := fun x sgn => (List.range (aU x)).flatMap fun i =>
        (List.range x.matrix.length).map fun r => (0, (sgn, (i, (r, 0))))) (const 2)
      (polyRangeFlatMap (f := fun p i => (List.range p.1.matrix.length).map fun r =>
          (0, (p.2, (i, (r, 0))))) (haU.comp (fst _ _))
        (polyRangeMap (f := fun q r => (0, (q.1.2, (q.2, (r, 0)))))
          (hc.comp ((fst _ _).comp (fst e1 encUnary)))
          (polyMkRVert c0 ((snd encSigma2ThreeCNF encUnary).comp
            ((fst e1 encUnary).comp (fst e2 encUnary)))
            ((snd e1 encUnary).comp (fst e2 encUnary)) (snd e2 encUnary) c0)))
  have hv1 : ComputableInPolyTime (fun x : Sigma2ThreeCNF =>
      (List.range 2).flatMap fun sgn =>
        (List.range (bU x)).map fun j => ((1, (sgn, (j, (0, 0)))) : RVert))
      encSigma2ThreeCNF (encList encRVert) :=
    let e1 := encPair encSigma2ThreeCNF encUnary
    polyRangeFlatMap (f := fun x sgn => (List.range (bU x)).map fun j => (1, (sgn, (j, (0, 0)))))
      (const 2)
      (polyRangeMap (f := fun p j => (1, (p.2, (j, (0, 0))))) (hbU.comp (fst _ _))
        (polyMkRVert (const 1) ((snd encSigma2ThreeCNF encUnary).comp (fst e1 encUnary))
          (snd e1 encUnary) c0 c0))
  have hv2 : ComputableInPolyTime (fun x : Sigma2ThreeCNF =>
      (List.range 2).flatMap fun kd => (List.range x.matrix.length).flatMap fun k =>
        (List.range 3).map fun p => ((2, (kd, (k, (p, 0)))) : RVert))
      encSigma2ThreeCNF (encList encRVert) :=
    let e1 := encPair encSigma2ThreeCNF encUnary
    let e2 := encPair e1 encUnary
    polyRangeFlatMap (f := fun (x : Sigma2ThreeCNF) kd =>
        (List.range x.matrix.length).flatMap fun k =>
          (List.range 3).map fun p => (2, (kd, (k, (p, 0))))) (const 2)
      (polyRangeFlatMap (f := fun p k => (List.range 3).map fun q => (2, (p.2, (k, (q, 0)))))
        (hc.comp (fst _ _))
        (polyRangeMap (f := fun q p => (2, (q.1.2, (q.2, (p, 0))))) (const 3)
          (polyMkRVert (const 2)
            ((snd encSigma2ThreeCNF encUnary).comp ((fst e1 encUnary).comp (fst e2 encUnary)))
            ((snd e1 encUnary).comp (fst e2 encUnary)) (snd e2 encUnary) c0)))
  exact (hv0.listAppend' hv1).listAppend' hv2

private theorem polyRutVertsB :
    ComputableInPolyTime (fun x : Sigma2ThreeCNF =>
      let a := min (3 * x.matrix.length) x.numExist
      let b := max (min (3 * x.matrix.length) x.numInner) 1
      let c := x.matrix.length
      let t := b + c
      let v3 : List RVert := (List.range a).flatMap fun i =>
        (List.range c).flatMap fun r₁ => (List.range c).flatMap fun r₂ =>
          (List.range (t - 2)).map fun h => (3, (i, (r₁, (r₂, h))))
      v3) encSigma2ThreeCNF (encList encRVert) := by
  have hc := polyMatLen
  have hm := computableInPolyTime_matrix id'
  have hb := ComputableInPolyTime.unary_to_binary
  have h3c := unary_mul.comp ((const 3).prod hc)
  let aU : Sigma2ThreeCNF → ℕ := fun x => min (3 * x.matrix.length) x.numExist
  let bU : Sigma2ThreeCNF → ℕ := fun x => max (min (3 * x.matrix.length) x.numInner) 1
  let tU : Sigma2ThreeCNF → ℕ := fun x => bU x + x.matrix.length
  have haU : ComputableInPolyTime aU encSigma2ThreeCNF encUnary :=
    binary_min_unary' h3c (computableInPolyTime_numExist id')
  have hbU : ComputableInPolyTime bU encSigma2ThreeCNF encUnary :=
    unary_max.comp ((binary_min_unary' h3c (computableInPolyTime_numInner id')).prod (const 1))
  have htU : ComputableInPolyTime tU encSigma2ThreeCNF encUnary := unary_add.comp (hbU.prod hc)
  have htm2 := unary_sub.comp (htU.prod (const 2))
  have hv3 : ComputableInPolyTime (fun x : Sigma2ThreeCNF =>
      (List.range (aU x)).flatMap fun i => (List.range x.matrix.length).flatMap fun r₁ =>
        (List.range x.matrix.length).flatMap fun r₂ =>
          (List.range (tU x - 2)).map fun h => ((3, (i, (r₁, (r₂, h)))) : RVert))
      encSigma2ThreeCNF (encList encRVert) :=
    let e1 := encPair encSigma2ThreeCNF encUnary
    let e2 := encPair e1 encUnary
    let e3 := encPair e2 encUnary
    polyRangeFlatMap (f := fun x i => (List.range x.matrix.length).flatMap fun r₁ =>
        (List.range x.matrix.length).flatMap fun r₂ =>
          (List.range (tU x - 2)).map fun h => (3, (i, (r₁, (r₂, h))))) haU
      (polyRangeFlatMap (f := fun p r₁ => (List.range p.1.matrix.length).flatMap fun r₂ =>
          (List.range (tU p.1 - 2)).map fun h => (3, (p.2, (r₁, (r₂, h)))))
        (hc.comp (fst _ _))
        (polyRangeFlatMap (f := fun q r₂ =>
            (List.range (tU q.1.1 - 2)).map fun h => (3, (q.1.2, (q.2, (r₂, h)))))
          (hc.comp ((fst _ _).comp (fst e1 encUnary)))
          (polyRangeMap (f := fun r h => (3, (r.1.1.2, (r.1.2, (r.2, h)))))
            (htm2.comp ((fst _ _).comp ((fst e1 encUnary).comp (fst e2 encUnary))))
            (polyMkRVert (const 3)
              ((snd encSigma2ThreeCNF encUnary).comp
                ((fst e1 encUnary).comp ((fst e2 encUnary).comp (fst e3 encUnary))))
              ((snd e1 encUnary).comp ((fst e2 encUnary).comp (fst e3 encUnary)))
              ((snd e2 encUnary).comp (fst e3 encUnary)) (snd e3 encUnary)))))
  exact hv3

private theorem polyRutVertsB2 :
    ComputableInPolyTime (fun x : Sigma2ThreeCNF =>
      let b := max (min (3 * x.matrix.length) x.numInner) 1
      let c := x.matrix.length
      (List.range c).flatMap fun k => (List.range 3).flatMap fun p =>
        (List.range 3).flatMap fun q =>
          (List.range (b + c - 2)).map fun h => ((4, (k, (p, (q, h)))) : RVert))
      encSigma2ThreeCNF (encList encRVert) := by
  have hc := (length_list _).comp (computableInPolyTime_matrix id')
  have h3c := unary_mul.comp ((const 3).prod hc)
  let tU : Sigma2ThreeCNF → ℕ := fun x =>
    max (min (3 * x.matrix.length) x.numInner) 1 + x.matrix.length
  have htm2 := unary_sub.comp ((unary_add.comp ((unary_max.comp
    ((binary_min_unary' h3c (computableInPolyTime_numInner id')).prod (const 1))).prod hc)).prod
    (const 2))
  let e1 := encPair encSigma2ThreeCNF encUnary
  let e2 := encPair e1 encUnary
  let e3 := encPair e2 encUnary
  have hin : ComputableInPolyTime (fun r : (Sigma2ThreeCNF × ℕ) × ℕ =>
      (List.range 3).flatMap fun q =>
        (List.range (tU r.1.1 - 2)).map fun h => ((4, (r.1.2, (r.2, (q, h)))) : RVert))
      e2 (encList encRVert) :=
    polyRangeFlatMap (const 3) (polyRangeMap
      (htm2.comp ((fst encSigma2ThreeCNF encUnary).comp ((fst e1 encUnary).comp (fst e2 encUnary))))
      (polyMkRVert (const 4)
        ((snd encSigma2ThreeCNF encUnary).comp
          ((fst e1 encUnary).comp ((fst e2 encUnary).comp (fst e3 encUnary))))
        ((snd e1 encUnary).comp ((fst e2 encUnary).comp (fst e3 encUnary)))
        ((snd e2 encUnary).comp (fst e3 encUnary)) (snd e3 encUnary)))
  exact polyRangeFlatMap hc (polyRangeFlatMap (const 3) hin)

private theorem polyRutVertsC :
    ComputableInPolyTime (fun x : Sigma2ThreeCNF =>
      let a := min (3 * x.matrix.length) x.numExist
      let b := max (min (3 * x.matrix.length) x.numInner) 1
      let c := x.matrix.length
      (List.range c).flatMap fun k =>
        (List.range (b + c - 1 - xGoodCount x.matrix a k)).map fun h =>
          ((5, (k, (h, (0, 0)))) : RVert)) encSigma2ThreeCNF (encList encRVert) := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hm := computableInPolyTime_matrix id'
  have hc := (length_list _).comp hm
  have h3c := unary_mul.comp ((const 3).prod hc)
  let aU : Sigma2ThreeCNF → ℕ := fun x => min (3 * x.matrix.length) x.numExist
  let bU : Sigma2ThreeCNF → ℕ := fun x => max (min (3 * x.matrix.length) x.numInner) 1
  let tU : Sigma2ThreeCNF → ℕ := fun x => bU x + x.matrix.length
  have haU := binary_min_unary' h3c (computableInPolyTime_numExist id')
  have hbU := unary_max.comp
    ((binary_min_unary' h3c (computableInPolyTime_numInner id')).prod (const 1))
  have htU := unary_add.comp (hbU.prod hc)
  have c0 : ∀ {α eA}, ComputableInPolyTime (fun _ : α => 0) eA encUnary := const 0
  have hv5 : ComputableInPolyTime (fun x : Sigma2ThreeCNF =>
      (List.range x.matrix.length).flatMap fun k =>
        (List.range (tU x - 1 - xGoodCount x.matrix (aU x) k)).map fun h =>
          ((5, (k, (h, (0, 0)))) : RVert))
      encSigma2ThreeCNF (encList encRVert) := by
    let e1 := encPair encSigma2ThreeCNF encUnary
    have h1x : ∀ p : ℕ, ComputableInPolyTime (fun q : Sigma2ThreeCNF × ℕ =>
        if isXGood q.1.matrix (aU q.1) q.2 p = true then 1 else 0) e1 encUnary := fun p =>
      polyBoolIte (polyIsXGood (hm.comp (fst _ _)) ((hb.comp haU).comp (fst _ _))
        (snd _ _) (const p)) (const 1) (const 0)
    have hgk : ComputableInPolyTime (fun q : Sigma2ThreeCNF × ℕ =>
        xGoodCount q.1.matrix (aU q.1) q.2) e1 encUnary :=
      unary_add.comp ((unary_add.comp ((h1x 0).prod (h1x 1))).prod (h1x 2))
    have hcnt := unary_sub.comp
      ((unary_sub.comp ((htU.comp (fst _ _)).prod (const 1))).prod hgk)
    exact polyRangeFlatMap (f := fun x k =>
        (List.range (tU x - 1 - xGoodCount x.matrix (aU x) k)).map fun h =>
          (5, (k, (h, (0, 0))))) hc
      (polyRangeMap (f := fun q h => (5, (q.2, (h, (0, 0))))) hcnt
        (polyMkRVert (const 5) ((snd encSigma2ThreeCNF encUnary).comp (fst e1 encUnary))
          (snd e1 encUnary) c0 c0))
  exact hv5

private theorem polyRutVerts :
    ComputableInPolyTime rutVertsPoly encSigma2ThreeCNF (encList encRVert) :=
  polyOfEq (((polyRutVertsA.listAppend' polyRutVertsB).listAppend'
    polyRutVertsB2).listAppend' polyRutVertsC) fun _ => by
    exact rutVerts_assoc _ _ _ _

private theorem polyIsValidStrict :
    ComputableInPolyTime isValidStrictInput encSigma2ThreeCNF encBool := by
  have hc := polyMatLen
  have hm := computableInPolyTime_matrix id'
  have hb := ComputableInPolyTime.unary_to_binary
  have hcN := hb.comp hc
  have haN := computableInPolyTime_numExist id'
  have hbN := computableInPolyTime_numInner id'
  have h3cN := hb.comp (unary_mul.comp ((const 3).prod hc))
  let eC := encList (encPair encNat encBool)
  let eP := encPair encSigma2ThreeCNF eC
  have hcl := snd encSigma2ThreeCNF eC
  have hg : ∀ i : ℕ, ComputableInPolyTime (fun p : Sigma2ThreeCNF × Clause ℕ =>
      (p.2.getD i (0, false)).1) eP encNat := fun i =>
    (fst encNat encBool).comp (listGetDWithInput hcl (const i) (0, false))
  have hstBool : ComputableInPolyTime Sigma2ThreeCNF.isStrictBool encSigma2ThreeCNF encBool :=
    polyOfEq (allWithInput (test := fun (x : Sigma2ThreeCNF) (cl : Clause ℕ) =>
        decide (cl.length = 3) &&
        decide ((cl.getD 0 (0, false)).1 ≠ (cl.getD 1 (0, false)).1) &&
        decide ((cl.getD 1 (0, false)).1 ≠ (cl.getD 2 (0, false)).1) &&
        decide ((cl.getD 0 (0, false)).1 ≠ (cl.getD 2 (0, false)).1) &&
        cl.all fun l => decide (l.1 < x.numExist + x.numInner)) hm
      (((((decide_eq' ((length_list _).comp hcl) (const 3)).bool_and'
        (bool_not.comp (polyBinEq (hg 0) (hg 1)))).bool_and'
        (bool_not.comp (polyBinEq (hg 1) (hg 2)))).bool_and'
        (bool_not.comp (polyBinEq (hg 0) (hg 2)))).bool_and'
        (allWithInput (test := fun p l => decide (l.1 < p.1.numExist + p.1.numInner)) hcl
          (binary_lt' ((fst encNat encBool).comp (snd eP _))
            (binary_add' (haN.comp ((fst _ eC).comp (fst eP _)))
              (hbN.comp ((fst _ eC).comp (fst eP _)))))))) fun x =>
      Bool.eq_iff_iff.mpr (by
        rw [Sigma2ThreeCNF.isStrictBool_eq_true_iff]
        simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
        refine forall₂_congr fun cl _ => ⟨fun ⟨hl, h01, h12, h02, hlt⟩ => ?_,
          fun ⟨hl, hnd, hlt⟩ => ?_⟩
        · rcases cl with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp at hl
          simp only [List.getD_cons_zero, List.getD_cons_succ] at h01 h12 h02
          exact ⟨rfl, by simp [h01, h12, h02], hlt⟩
        · rcases cl with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp at hl
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
            and_true] at hnd
          exact ⟨rfl, hnd.1.1, hnd.2, hnd.1.2, hlt⟩)
  exact (((binary_lt' (const 6) hcN).bool_and' (polyBinLe haN h3cN)).bool_and'
    (polyBinLe hbN h3cN)).bool_and' hstBool

/-- Rutenburg's reduction is computable in polynomial time. -/
theorem computableInPolyTime_rutenburgReduction :
    ComputableInPolyTime rutenburgReduction encSigma2ThreeCNF encCliqueNodeDeletion := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hid : ComputableInPolyTime id encSigma2ThreeCNF encSigma2ThreeCNF := id'
  have hc := (length_list _).comp (computableInPolyTime_matrix id')
  have h3c := unary_mul.comp ((const 3).prod hc)
  have haU := binary_min_unary' h3c (computableInPolyTime_numExist id')
  have hbU := unary_max.comp
    ((binary_min_unary' h3c (computableInPolyTime_numInner id')).prod (const 1))
  have htU := unary_add.comp (hbU.prod hc)
  have hs := hb.comp (unary_add.comp ((unary_mul.comp (haU.prod hc)).prod h3c))
  have hG := Graph.computableInPolyTime_ofAdj
    (adj := fun x : Sigma2ThreeCNF => rutAdj x.matrix (min (3 * x.matrix.length) x.numExist))
    polyRutVerts polyRutAdj
  exact polyBoolIte (bool_not.comp polyIsValidStrict) (const cndNo)
    (encCliqueNodeDeletion_mk_polyTime hG hs (hb.comp htU))

/-- `strictSigma2ThreeCNF` reduces in polynomial time to `cliqueNodeDeletion`. -/
theorem polyTimeReducible_strictSigma2ThreeCNF_cliqueNodeDeletion :
    PolyTimeReducible encSigma2ThreeCNF encCliqueNodeDeletion
      strictSigma2ThreeCNF cliqueNodeDeletion :=
  ⟨rutenburgReduction, computableInPolyTime_rutenburgReduction,
    fun x => (rutenburgReduction_mem_iff x).symm⟩

/-- `CliqueNodeDeletion` is `Σ₂ᵖ`-hard (`defensive_domination.tex:267, 635`). -/
theorem cliqueNodeDeletion_sigmaPHard :
    SigmaPHard 2 encCliqueNodeDeletion cliqueNodeDeletion :=
  strictSigma2ThreeCNF_sigmaPHard.trans
    polyTimeReducible_strictSigma2ThreeCNF_cliqueNodeDeletion

/-- **Theorem 3** (`defensive_domination.tex:267`; Rutenburg 1986):
`CliqueNodeDeletion` is `Σ₂ᵖ`-complete. -/
theorem cliqueNodeDeletion_sigmaPComplete :
    SigmaPComplete 2 encCliqueNodeDeletion cliqueNodeDeletion :=
  ⟨cliqueNodeDeletion_mem_SigmaP, cliqueNodeDeletion_sigmaPHard⟩

/-- Non-degenerate witness on `K₄`: removing `1` vertex destroys every `4`-clique, while no removal
of at most `1` vertex destroys every `3`-clique. -/
theorem cliqueNodeDeletion_completeFour_witness :
    let K4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]⟩
    (⟨K4, 1, 4⟩ : CliqueNodeDeletionInstance) ∈ cliqueNodeDeletion ∧
      (⟨K4, 1, 3⟩ : CliqueNodeDeletionInstance) ∉ cliqueNodeDeletion := by
  intro K4
  have hcard : Fintype.card {v // v ∈ K4.vertices} = 4 := by
    rw [K4.card_vertexSubtype]; decide
  have hv0 : (0 : ℕ) ∈ K4.vertices := by decide
  have hadj_nat : ∀ u ∈ K4.vertices, ∀ v ∈ K4.vertices, u ≠ v → K4.toSimpleGraph.Adj u v := by
    intro u hu v hv hne
    rw [← Graph.adjBool_eq_true_iff]
    simp only [K4, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | rfl
  constructor
  · rw [mem_cliqueNodeDeletion_iff_disjoint]
    refine ⟨le_rfl, show 1 ≤ 4 by decide, {⟨0, hv0⟩}, by simp, fun Q hdisj hQ => ?_⟩
    have hsub : Q ⊆ Finset.univ \ {⟨0, hv0⟩} := fun u hu =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
        fun h => Finset.disjoint_left.mp hdisj hu h⟩
    have hle := Finset.card_le_card hsub
    rw [hQ.card_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      hcard, Finset.card_singleton] at hle
    change 4 ≤ 4 - 1 at hle; omega
  · rw [mem_cliqueNodeDeletion_iff_disjoint]
    rintro ⟨_, _, X, hXc, hno⟩
    have hge : 3 ≤ (Finset.univ \ X).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hcard]
      change X.card ≤ 1 at hXc; omega
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hge
    exact hno Q (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hQsub hu)).2)
      ⟨fun u _ v _ huv => hadj_nat u.1 u.2 v.1 v.2 fun e => huv (Subtype.ext e), hQcard⟩

end Papers.arxiv_2504_14390
