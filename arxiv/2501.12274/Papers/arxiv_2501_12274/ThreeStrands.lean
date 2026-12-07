module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2501_12274.Defs
public import Papers.arxiv_2501_12274.GkConstruction

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2501_12274.HittingFormula
import Papers.arxiv_2501_12274.ProblemBridge
import Papers.arxiv_2501_12274.RecoveryGraph

/-!
# Three-Strand Random Access Expectation (`k = 3`, Section 4.2.1 & Appendix A)

Formalizes the exact non-recovery subset counts `betaCount_g3Rep` for `G_3(x, y)`, the closed-form
expectation `toReal_TmaxMatrix_g3Rep` and its Appendix A decomposition
`toReal_TmaxMatrix_g3Rep_appendixA`, Lemma 5, the exact `[BLLLRS25]` limit,
the concrete `TAsymp 3 ≤ 2.645` bound (`TAsymp_three_le`), and the repaired asymptotic Corollary 2
from Section 4.2.1 and Appendix A of Boruchovsky et al., "Making It to
First: The Random Access Problem in DNA Storage" (`arXiv:2501.12274v2`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_12274

open Finset
open scoped Topology ENNReal

/-! ### Exact non-recovery subset counts `β_i^s(G_3(x, y))` -/

private abbrev G3Col (x y : ℕ) : Type := (PairIdx 3 × Fin x) ⊕ (Fin 3 × Fin y)

private lemma ne_add_one_fin3 (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide
private lemma ne_add_two_fin3 (i : Fin 3) : i ≠ i + 2 := by fin_cases i <;> decide
private lemma add_one_ne_add_two_fin3 (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide

private lemma eq_or_add_one_or_add_two_fin3 (i w : Fin 3) :
    w = i ∨ w = i + 1 ∨ w = i + 2 := by
  fin_cases i <;> fin_cases w <;> decide

private lemma pairIdx3_eq_or (i : Fin 3) (p : PairIdx 3) :
    p = PairIdx.pair i (i + 1) (ne_add_one_fin3 i) ∨
      p = PairIdx.pair i (i + 2) (ne_add_two_fin3 i) ∨
      p = PairIdx.pair (i + 1) (i + 2) (add_one_ne_add_two_fin3 i) := by
  have hp : p.1.1 ≠ p.1.2 := p.2.ne
  simp only [eq_comm (a := p), PairIdx.pair_eq_iff]
  rcases eq_or_add_one_or_add_two_fin3 i p.1.1 with h1 | h1 | h1 <;>
    rcases eq_or_add_one_or_add_two_fin3 i p.1.2 with h2 | h2 | h2 <;>
    simp_all

private lemma not_isCycle_of_edge_subset {V : Type*} {Γ : SimpleGraph V}
    (P : Finset (Sym2 V)) (hP : P.card ≤ 2)
    (hsub : ∀ ⦃u v : V⦄, Γ.Adj u v → s(u, v) ∈ P)
    {u : V} (c : Γ.Walk u u) (hc : c.IsCycle) : False := by
  classical
  have hle : c.edges.toFinset.card ≤ 2 := by
    refine (Finset.card_le_card fun e he ↦ ?_).trans hP
    rw [List.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ a b => exact hsub (c.adj_of_mem_edges he)
  have hge : 3 ≤ c.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hc.isCircuit.isTrail.edges_nodup, c.length_edges]
    exact hc.three_le_length
  omega

private lemma not_reachable_of_no_adj {V : Type*} {Γ : SimpleGraph V}
    {a b : V} (hne : a ≠ b) (hno : ∀ w, ¬ Γ.Adj b w) : ¬ Γ.Reachable a b := by
  intro h
  obtain ⟨p⟩ := h.symm
  cases p with
  | nil => exact hne rfl
  | cons hadj _ => exact hno _ hadj

private noncomputable def g3EdgeSet (x y : ℕ) (p : PairIdx 3) : Finset (G3Col x y) :=
  (Finset.univ : Finset (Fin x)).map
    ⟨fun r ↦ Sum.inl (p, r), fun _ _ h ↦ by simpa using h⟩

private noncomputable def g3VertSet (x y : ℕ) (w : Fin 3) : Finset (G3Col x y) :=
  (Finset.univ : Finset (Fin y)).map
    ⟨fun r ↦ Sum.inr (w, r), fun _ _ h ↦ by simpa using h⟩

private lemma mem_g3EdgeSet {x y : ℕ} (p : PairIdx 3) (z : G3Col x y) :
    z ∈ g3EdgeSet x y p ↔ ∃ r : Fin x, z = Sum.inl (p, r) := by
  simp [g3EdgeSet, eq_comm]; rfl

private lemma mem_g3VertSet {x y : ℕ} (w : Fin 3) (z : G3Col x y) :
    z ∈ g3VertSet x y w ↔ ∃ r : Fin y, z = Sum.inr (w, r) := by
  simp [g3VertSet, eq_comm]; rfl

private lemma card_g3EdgeSet (x y : ℕ) (p : PairIdx 3) : (g3EdgeSet x y p).card = x := by
  simp [g3EdgeSet]

private lemma card_g3VertSet (x y : ℕ) (w : Fin 3) : (g3VertSet x y w).card = y := by
  simp [g3VertSet]

private lemma disjoint_g3EdgeSet {x y : ℕ} {a b : PairIdx 3} (hab : a ≠ b) :
    Disjoint (g3EdgeSet x y a) (g3EdgeSet x y b) := by
  rw [Finset.disjoint_left]
  intro z ha hb
  rcases (mem_g3EdgeSet a z).mp ha with ⟨_, rfl⟩
  rcases (mem_g3EdgeSet b _).mp hb with ⟨_, h⟩
  exact hab (congrArg Prod.fst (Sum.inl.inj h))

private lemma disjoint_g3VertSet {x y : ℕ} {a b : Fin 3} (hab : a ≠ b) :
    Disjoint (g3VertSet x y a) (g3VertSet x y b) := by
  rw [Finset.disjoint_left]
  intro z ha hb
  rcases (mem_g3VertSet a z).mp ha with ⟨_, rfl⟩
  rcases (mem_g3VertSet b _).mp hb with ⟨_, h⟩
  exact hab (congrArg Prod.fst (Sum.inr.inj h))

private lemma disjoint_g3EdgeSet_vertSet (x y : ℕ) (p : PairIdx 3) (w : Fin 3) :
    Disjoint (g3EdgeSet x y p) (g3VertSet x y w) := by
  rw [Finset.disjoint_left]
  intro z ha hb
  rcases (mem_g3EdgeSet p z).mp ha with ⟨_, rfl⟩
  rcases (mem_g3VertSet w _).mp hb with ⟨_, h⟩
  cases h

private lemma card_biUnion_insert_powersetCard {α : Type*} [DecidableEq α]
    (E V : Finset α) (hdisj : Disjoint E V) (m : ℕ) :
    (E.biUnion fun c ↦ (Finset.powersetCard m V).image (insert c)).card =
      E.card * V.card.choose m := by
  rw [Finset.card_biUnion]
  · have hfib : ∀ c ∈ E, ((Finset.powersetCard m V).image (insert c)).card = V.card.choose m := by
      intro c hc
      rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
      intro U₁ hU₁ U₂ hU₂ hEq
      have hc1 : c ∉ U₁ :=
        fun h ↦ Finset.disjoint_left.mp hdisj hc ((Finset.mem_powersetCard.mp hU₁).1 h)
      have hc2 : c ∉ U₂ :=
        fun h ↦ Finset.disjoint_left.mp hdisj hc ((Finset.mem_powersetCard.mp hU₂).1 h)
      have her := congrArg (fun S : Finset α ↦ S.erase c) hEq
      simpa [Finset.erase_insert hc1, Finset.erase_insert hc2] using her
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  · intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT1 with ⟨U₁, _, rfl⟩
    rcases Finset.mem_image.mp hT2 with ⟨U₂, hU₂, hEq⟩
    have hc1_mem : c₁ ∈ insert c₂ U₂ := hEq ▸ Finset.mem_insert_self c₁ U₁
    rcases Finset.mem_insert.mp hc1_mem with rfl | hmem
    · exact hne rfl
    · exact Finset.disjoint_left.mp hdisj hc₁ ((Finset.mem_powersetCard.mp hU₂).1 hmem)

private lemma card_image_pair_prod {α : Type*} [DecidableEq α]
    (E₁ E₂ : Finset α) (hdisj : Disjoint E₁ E₂) :
    ((E₁ ×ˢ E₂).image fun ab ↦ ({ab.1, ab.2} : Finset α)).card = E₁.card * E₂.card := by
  rw [Finset.card_image_of_injOn, Finset.card_product]
  intro p hp q hq hEq
  rcases p with ⟨a₁, b₁⟩
  rcases q with ⟨a₂, b₂⟩
  rw [Finset.mem_coe, Finset.mem_product] at hp hq
  dsimp only at hEq
  have ha1 : a₁ ∈ ({a₂, b₂} : Finset α) := hEq ▸ Finset.mem_insert_self a₁ _
  have hb1 : b₁ ∈ ({a₂, b₂} : Finset α) :=
    hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
  rcases Finset.mem_insert.mp ha1 with rfl | ha1'
  · rcases Finset.mem_insert.mp hb1 with hb1' | hb1'
    · exfalso; exact Finset.disjoint_left.mp hdisj hq.1 (hb1' ▸ hp.2)
    · rw [Finset.mem_singleton] at hb1'; subst hb1'; rfl
  · exfalso; rw [Finset.mem_singleton] at ha1'
    exact Finset.disjoint_left.mp hdisj hp.1 (ha1' ▸ hq.2)

private lemma g3_col_mem_map_iff {x y : ℕ} (T : Finset (G3Col x y)) (a : G3Col x y) :
    gkColEquiv 3 x y a ∈ T.map (gkColEquiv 3 x y).toEmbedding ↔ a ∈ T := by
  simp

private lemma g3_adj_iff {x y : ℕ} (T : Finset (G3Col x y)) (u v : Fin 3) :
    (colSubsetGraph (T.map (gkColEquiv 3 x y).toEmbedding)).Adj u v ↔
      ∃ (huv : u ≠ v) (r : Fin x), Sum.inl (PairIdx.pair u v huv, r) ∈ T := by
  simp only [colSubsetGraph_adj, Function.Embedding.coeFn_mk, Finset.mem_map]
  constructor
  · rintro ⟨huv, r, z, hz, hze⟩
    exact ⟨huv, r, ((gkColEquiv 3 x y).injective hze) ▸ hz⟩
  · rintro ⟨huv, r, hr⟩
    exact ⟨huv, r, Sum.inl (PairIdx.pair u v huv, r), hr, rfl⟩

private lemma hasRecoveryCycle_three_of_all_edges {x y : ℕ}
    {T : Finset (G3Col x y)} (i : Fin 3) {r₁ r₂ r₃ : Fin x}
    (h1 : Sum.inl (PairIdx.pair i (i + 1) (ne_add_one_fin3 i), r₁) ∈ T)
    (h2 : Sum.inl (PairIdx.pair i (i + 2) (ne_add_two_fin3 i), r₂) ∈ T)
    (h3 : Sum.inl (PairIdx.pair (i + 1) (i + 2) (add_one_ne_add_two_fin3 i), r₃) ∈ T) :
    HasRecoveryCycle (T.map (gkColEquiv 3 x y).toEmbedding) i := by
  let S := T.map (gkColEquiv 3 x y).toEmbedding
  have hij₁ := ne_add_one_fin3 i
  have hij₂ := ne_add_two_fin3 i
  have hj₁₂ := add_one_ne_add_two_fin3 i
  have ha1 : (colSubsetGraph S).Adj i (i + 1) :=
    (colSubsetGraph_adj S i (i + 1)).mpr ⟨hij₁, r₁, Finset.mem_map_of_mem _ h1⟩
  have ha3 : (colSubsetGraph S).Adj (i + 1) (i + 2) :=
    (colSubsetGraph_adj S (i + 1) (i + 2)).mpr ⟨hj₁₂, r₃, Finset.mem_map_of_mem _ h3⟩
  have ha2 : (colSubsetGraph S).Adj (i + 2) i := by
    refine (colSubsetGraph_adj S (i + 2) i).mpr ⟨hij₂.symm, r₂, ?_⟩
    rw [PairIdx.pair_comm hij₂.symm]
    exact Finset.mem_map_of_mem _ h2
  let c : (colSubsetGraph S).Walk i i :=
    SimpleGraph.Walk.cons ha1 (SimpleGraph.Walk.cons ha3 (SimpleGraph.Walk.cons ha2 .nil))
  rw [hasRecoveryCycle_iff]
  refine Or.inr (Or.inr ⟨i, c, SimpleGraph.Reachable.refl i, ?_⟩)
  refine ⟨⟨⟨?_⟩, by simp [c]⟩, by simp [c, hij₁.symm, hij₂.symm, hj₁₂]⟩
  simp [c, hij₁, hij₂, hj₁₂, hij₁.symm, hij₂.symm]

private lemma not_hasRecoveryCycle_of_subset_A0 {x y : ℕ} (i : Fin 3)
    {T : Finset (G3Col x y)}
    (hsub : T ⊆ g3EdgeSet x y (PairIdx.pair (i + 1) (i + 2) (add_one_ne_add_two_fin3 i)) ∪
      (g3VertSet x y (i + 1) ∪ g3VertSet x y (i + 2))) :
    ¬ HasRecoveryCycle (T.map (gkColEquiv 3 x y).toEmbedding) i := by
  let S := T.map (gkColEquiv 3 x y).toEmbedding
  have hij₁ := ne_add_one_fin3 i
  have hij₂ := ne_add_two_fin3 i
  have hj₁₂ := add_one_ne_add_two_fin3 i
  let p₁ := PairIdx.pair i (i + 1) hij₁
  let p₂ := PairIdx.pair i (i + 2) hij₂
  let p₃ := PairIdx.pair (i + 1) (i + 2) hj₁₂
  have hp13 : p₁ ≠ p₃ := fun h ↦ by
    rw [PairIdx.pair_eq_pair_iff hij₁ hj₁₂] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hij₁ h; exact hij₂ h]
  have hp23 : p₂ ≠ p₃ := fun h ↦ by
    rw [PairIdx.pair_eq_pair_iff hij₂ hj₁₂] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hij₁ h; exact hij₂ h]
  have hno_adj : ∀ w, ¬ (colSubsetGraph S).Adj i w := fun w hadj ↦ by
    rw [g3_adj_iff] at hadj
    rcases hadj with ⟨hiw, _, hr⟩
    have hmem := hsub hr
    simp only [Finset.mem_union, mem_g3EdgeSet, mem_g3VertSet] at hmem
    rcases hmem with ⟨_, hr'⟩ | ⟨_, hr'⟩ | ⟨_, hr'⟩
    · have hp := congrArg Prod.fst (Sum.inl.inj hr')
      rcases eq_or_add_one_or_add_two_fin3 i w with rfl | hw | hw
      · exact hiw rfl
      · exact hp13 (((PairIdx.pair_eq_pair_iff hiw hij₁).mpr (Or.inl ⟨rfl, hw⟩)).symm.trans hp)
      · exact hp23 (((PairIdx.pair_eq_pair_iff hiw hij₂).mpr (Or.inl ⟨rfl, hw⟩)).symm.trans hp)
    · cases hr'
    · cases hr'
  have hreach_eq : ∀ w, (colSubsetGraph S).Reachable i w → w = i := fun w hw ↦ by
    obtain ⟨p⟩ := hw
    cases p with
    | nil => rfl
    | cons hadj _ => exact False.elim (hno_adj _ hadj)
  rw [hasRecoveryCycle_iff]
  rintro (⟨w, hw, hv⟩ | ⟨u, v, hu, hv, hd⟩ | ⟨_, c, _, hc⟩)
  · have hw_eq := hreach_eq w hw
    rw [hasVertexInSubset_iff] at hv
    rcases hv with ⟨r, hr⟩
    rcases Finset.mem_map.mp hr with ⟨z, hz, hze⟩
    have hzi : z = Sum.inr (w, r) := (gkColEquiv 3 x y).injective hze
    have hmem := hsub (hzi ▸ hz)
    simp only [Finset.mem_union, mem_g3EdgeSet, mem_g3VertSet] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · exact hij₁ (hw_eq.symm.trans (congrArg Prod.fst (Sum.inr.inj h)))
    · exact hij₂ (hw_eq.symm.trans (congrArg Prod.fst (Sum.inr.inj h)))
  · rw [hreach_eq u hu, hreach_eq v hv] at hd
    exact hd.ne rfl
  · exact not_isCycle_of_edge_subset ({s(i + 1, i + 2)} : Finset (Sym2 (Fin 3))) (by simp)
      (fun a b hab ↦ by
        rw [g3_adj_iff] at hab
        rcases hab with ⟨hne, _, hr⟩
        have hmem := hsub hr
        simp only [Finset.mem_union, mem_g3EdgeSet, mem_g3VertSet] at hmem
        rcases hmem with ⟨_, hr'⟩ | ⟨_, hr'⟩ | ⟨_, hr'⟩
        · have hp : PairIdx.pair a b hne = p₃ := congrArg Prod.fst (Sum.inl.inj hr')
          rw [PairIdx.pair_eq_pair_iff hne hj₁₂] at hp
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
        · cases hr'
        · cases hr')
      c hc

private lemma not_hasRecoveryCycle_single_edge {x y : ℕ} {i w w' : Fin 3}
    (hiw : i ≠ w) (hiw' : i ≠ w') (hww' : w ≠ w')
    {c : G3Col x y} (hc : c ∈ g3EdgeSet x y (PairIdx.pair i w hiw))
    {U : Finset (G3Col x y)} (hUV : U ⊆ g3VertSet x y w') :
    ¬ HasRecoveryCycle ((insert c U).map (gkColEquiv 3 x y).toEmbedding) i := by
  let T := insert c U
  let S := T.map (gkColEquiv 3 x y).toEmbedding
  let p := PairIdx.pair i w hiw
  rcases (mem_g3EdgeSet p c).mp hc with ⟨r₀, rfl⟩
  have hin : ∀ z ∈ T, z = Sum.inl (p, r₀) ∨ z ∈ g3VertSet x y w' := fun z hz ↦
    (Finset.mem_insert.mp hz).elim Or.inl fun hzU ↦ Or.inr (hUV hzU)
  have hno_adj : ∀ z, ¬ (colSubsetGraph S).Adj w' z := fun z hadj ↦ by
    rw [g3_adj_iff] at hadj
    rcases hadj with ⟨hne, _, hr⟩
    rcases hin _ hr with h1 | h2
    · have hp := congrArg Prod.fst (Sum.inl.inj h1)
      rw [PairIdx.pair_eq_pair_iff hne hiw] at hp
      rcases hp with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hiw' h.symm; exact hww' h.symm]
    · rcases (mem_g3VertSet w' _).mp h2 with ⟨_, h⟩; cases h
  have hreach_ne : ∀ z, (colSubsetGraph S).Reachable i z → z ≠ w' := fun z hz heq ↦
    not_reachable_of_no_adj hiw' hno_adj (heq ▸ hz)
  rw [hasRecoveryCycle_iff]
  rintro (⟨z, hz, hv⟩ | ⟨u, v, _, _, hd⟩ | ⟨_, c', _, hc'⟩)
  · rw [hasVertexInSubset_iff] at hv
    rcases hv with ⟨r, hr⟩
    rcases hin _ ((g3_col_mem_map_iff T _).mp hr) with h1 | h2
    · cases h1
    · rcases (mem_g3VertSet w' _).mp h2 with ⟨_, h⟩
      exact hreach_ne z hz (congrArg Prod.fst (Sum.inr.inj h))
  · rw [hasDoubleEdge_iff] at hd
    rcases hd with ⟨huv, r₁, r₂, hrne, hr1, hr2⟩
    rcases hin _ ((g3_col_mem_map_iff T _).mp hr1) with h1 | h1v
    · rcases hin _ ((g3_col_mem_map_iff T _).mp hr2) with h2 | h2v
      · exact hrne (congrArg Prod.snd (Sum.inl.inj (h1.trans h2.symm)))
      · rcases (mem_g3VertSet w' _).mp h2v with ⟨_, h⟩; cases h
    · rcases (mem_g3VertSet w' _).mp h1v with ⟨_, h⟩; cases h
  · exact not_isCycle_of_edge_subset ({s(i, w)} : Finset (Sym2 (Fin 3))) (by simp)
      (fun a b hab ↦ by
        rw [g3_adj_iff] at hab
        rcases hab with ⟨hne, _, hr⟩
        rcases hin _ hr with h1 | h2
        · have hp := congrArg Prod.fst (Sum.inl.inj h1)
          rw [PairIdx.pair_eq_pair_iff hne hiw] at hp
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
        · rcases (mem_g3VertSet w' _).mp h2 with ⟨_, h⟩; cases h)
      c' hc'

private lemma not_hasRecoveryCycle_pair_edges {x y : ℕ} (i : Fin 3) {p q : PairIdx 3}
    (hpq : p ≠ q) {a b : G3Col x y} (ha : a ∈ g3EdgeSet x y p) (hb : b ∈ g3EdgeSet x y q) :
    ¬ HasRecoveryCycle (({a, b} : Finset (G3Col x y)).map (gkColEquiv 3 x y).toEmbedding) i := by
  let T : Finset (G3Col x y) := {a, b}
  rcases (mem_g3EdgeSet p a).mp ha with ⟨ra, rfl⟩
  rcases (mem_g3EdgeSet q b).mp hb with ⟨rb, rfl⟩
  rw [hasRecoveryCycle_iff]
  rintro (⟨w, _, hv⟩ | ⟨u, v, _, _, hd⟩ | ⟨_, c', _, hc'⟩)
  · rw [hasVertexInSubset_iff] at hv
    rcases hv with ⟨r, hr⟩
    have hmem : Sum.inr (w, r) ∈ T := (g3_col_mem_map_iff T _).mp hr
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> cases h
  · rw [hasDoubleEdge_iff] at hd
    rcases hd with ⟨huv, r₁, r₂, hrne, hr1, hr2⟩
    have h1T : Sum.inl (PairIdx.pair u v huv, r₁) ∈ T := (g3_col_mem_map_iff T _).mp hr1
    have h2T : Sum.inl (PairIdx.pair u v huv, r₂) ∈ T := (g3_col_mem_map_iff T _).mp hr2
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at h1T h2T
    rcases h1T with h1 | h1 <;> rcases h2T with h2 | h2
    · exact hrne (congrArg Prod.snd (Sum.inl.inj (h1.trans h2.symm)))
    · exact hpq ((congrArg Prod.fst (Sum.inl.inj h1)).symm.trans
        (congrArg Prod.fst (Sum.inl.inj h2)))
    · exact hpq ((congrArg Prod.fst (Sum.inl.inj h2)).symm.trans
        (congrArg Prod.fst (Sum.inl.inj h1)))
    · exact hrne (congrArg Prod.snd (Sum.inl.inj (h1.trans h2.symm)))
  · exact not_isCycle_of_edge_subset ({s(p.1.1, p.1.2), s(q.1.1, q.1.2)} : Finset (Sym2 (Fin 3)))
      Finset.card_le_two (fun u v huv ↦ by
        rw [g3_adj_iff] at huv
        rcases huv with ⟨hne, _, hr⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with hr | hr
        · rcases (PairIdx.pair_eq_iff hne p).mp (congrArg Prod.fst (Sum.inl.inj hr)) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]
        · rcases (PairIdx.pair_eq_iff hne q).mp (congrArg Prod.fst (Sum.inl.inj hr)) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap])
      c' hc'

/-- Exact non-recovery subset count `β_i^s(G_3(x, y))` (`1 ≤ s`) for any recovery-complete
`G_3(x, y)` matrix with `β ≠ 0`. -/
theorem betaCount_g3Rep {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 3 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (i : Fin 3) {s : ℕ} (hs : 1 ≤ s) :
    betaCount (gkRepMatrix β exps y) i s =
      (x + 2 * y).choose s + 2 * x * y.choose (s - 1) + if s = 2 then 3 * x ^ 2 else 0 := by
  classical
  let eCol := gkColEquiv 3 x y
  let j₁ : Fin 3 := i + 1
  let j₂ : Fin 3 := i + 2
  have hij₁ : i ≠ j₁ := ne_add_one_fin3 i
  have hij₂ : i ≠ j₂ := ne_add_two_fin3 i
  have hj₁₂ : j₁ ≠ j₂ := add_one_ne_add_two_fin3 i
  let p₁ : PairIdx 3 := PairIdx.pair i j₁ hij₁
  let p₂ : PairIdx 3 := PairIdx.pair i j₂ hij₂
  let p₃ : PairIdx 3 := PairIdx.pair j₁ j₂ hj₁₂
  have hp12 : p₁ ≠ p₂ := fun h ↦ by
    rw [PairIdx.pair_eq_pair_iff hij₁ hij₂] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hj₁₂ h; exact hij₂ h]
  have hp13 : p₁ ≠ p₃ := fun h ↦ by
    rw [PairIdx.pair_eq_pair_iff hij₁ hj₁₂] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hij₁ h; exact hij₂ h]
  have hp23 : p₂ ≠ p₃ := fun h ↦ by
    rw [PairIdx.pair_eq_pair_iff hij₂ hj₁₂] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hij₁ h; exact hij₂ h]
  let A₀ := g3EdgeSet x y p₃ ∪ (g3VertSet x y j₁ ∪ g3VertSet x y j₂)
  have hA₀_card : A₀.card = x + 2 * y := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨disjoint_g3EdgeSet_vertSet x y _ _, disjoint_g3EdgeSet_vertSet x y _ _⟩),
      Finset.card_union_of_disjoint (disjoint_g3VertSet hj₁₂),
      card_g3EdgeSet, card_g3VertSet, card_g3VertSet]
    ring
  let fam0 := Finset.powersetCard s A₀
  let famSingle : PairIdx 3 → Fin 3 → Finset (Finset (G3Col x y)) := fun p w ↦
    (g3EdgeSet x y p).biUnion fun c ↦
      (Finset.powersetCard (s - 1) (g3VertSet x y w)).image (insert c)
  let famPair : PairIdx 3 → PairIdx 3 → Finset (Finset (G3Col x y)) := fun p q ↦
    if s = 2 then (g3EdgeSet x y p ×ˢ g3EdgeSet x y q).image fun ab ↦ ({ab.1, ab.2} : Finset _)
    else ∅
  let fam1 := famSingle p₁ j₂
  let fam2 := famSingle p₂ j₁
  let fam12 := famPair p₁ p₂
  let fam13 := famPair p₁ p₃
  let fam23 := famPair p₂ p₃
  have hfam0_card : fam0.card = (x + 2 * y).choose s := by rw [Finset.card_powersetCard, hA₀_card]
  have hfamSingle_card : ∀ p w, (famSingle p w).card = x * y.choose (s - 1) := fun p w ↦ by
    rw [card_biUnion_insert_powersetCard _ _ (disjoint_g3EdgeSet_vertSet x y p w),
      card_g3EdgeSet, card_g3VertSet]
  have hfamPair_card : ∀ {p q}, p ≠ q →
      (famPair p q).card = if s = 2 then x ^ 2 else 0 := fun {p q} hpq ↦ by
    dsimp [famPair]
    split_ifs
    · rw [card_image_pair_prod _ _ (disjoint_g3EdgeSet hpq), card_g3EdgeSet, card_g3EdgeSet]; ring
    · simp
  let hasE : PairIdx 3 → Finset (G3Col x y) → Prop := fun p T ↦ ∃ r : Fin x, Sum.inl (p, r) ∈ T
  have hsig0 : ∀ {T}, T ∈ fam0 → ¬ hasE p₁ T ∧ ¬ hasE p₂ T := fun hT ↦ by
    have hsub := (Finset.mem_powersetCard.mp hT).1
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩ <;>
      exact Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr
        ⟨disjoint_g3EdgeSet (by assumption), Finset.disjoint_union_right.mpr
          ⟨disjoint_g3EdgeSet_vertSet x y _ _, disjoint_g3EdgeSet_vertSet x y _ _⟩⟩)
        ((mem_g3EdgeSet _ _).mpr ⟨r, rfl⟩) (hsub hr)
  have hsigSingle : ∀ {p q m : PairIdx 3} {w : Fin 3} {T}, p ≠ q → p ≠ m →
      T ∈ famSingle p w → hasE p T ∧ ¬ hasE q T ∧ ¬ hasE m T := fun {p q m w T} hpq hpm hT ↦ by
    rcases Finset.mem_biUnion.mp hT with ⟨c, hc, hTU⟩
    rcases Finset.mem_image.mp hTU with ⟨U, hU, rfl⟩
    rcases (mem_g3EdgeSet p c).mp hc with ⟨r₀, rfl⟩
    have hUV := (Finset.mem_powersetCard.mp hU).1
    refine ⟨⟨r₀, Finset.mem_insert_self _ _⟩, fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · rcases Finset.mem_insert.mp hr with h | h
      · exact hpq (congrArg Prod.fst (Sum.inl.inj h)).symm
      · exact Finset.disjoint_left.mp (disjoint_g3EdgeSet_vertSet x y q w)
          ((mem_g3EdgeSet q _).mpr ⟨r, rfl⟩) (hUV h)
    · rcases Finset.mem_insert.mp hr with h | h
      · exact hpm (congrArg Prod.fst (Sum.inl.inj h)).symm
      · exact Finset.disjoint_left.mp (disjoint_g3EdgeSet_vertSet x y m w)
          ((mem_g3EdgeSet m _).mpr ⟨r, rfl⟩) (hUV h)
  have hsigPair : ∀ {p q m : PairIdx 3} {T}, p ≠ m → q ≠ m → T ∈ famPair p q →
      hasE p T ∧ hasE q T ∧ ¬ hasE m T := fun {p q m T} hpm hqm hT ↦ by
    dsimp [famPair] at hT
    split_ifs at hT
    · rcases Finset.mem_image.mp hT with ⟨⟨a, b⟩, hab, rfl⟩
      rw [Finset.mem_product] at hab
      rcases (mem_g3EdgeSet p a).mp hab.1 with ⟨ra, rfl⟩
      rcases (mem_g3EdgeSet q b).mp hab.2 with ⟨rb, rfl⟩
      refine ⟨⟨ra, Finset.mem_insert_self _ _⟩,
        ⟨rb, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, fun ⟨r, hr⟩ ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h
      · exact hpm (congrArg Prod.fst (Sum.inl.inj h)).symm
      · exact hqm (congrArg Prod.fst (Sum.inl.inj h)).symm
    · simp at hT
  let F_T := fam0 ∪ (fam1 ∪ (fam2 ∪ (fam12 ∪ (fam13 ∪ fam23))))
  let F_S := (Finset.powersetCard s Finset.univ).filter fun S ↦
    S ∉ recoveryFamilyMatrix (gkRepMatrix β exps y) i
  have hfwd_single : ∀ {w w' : Fin 3} (hiw : i ≠ w) (hiw' : i ≠ w') (hww' : w ≠ w') {T},
      T ∈ famSingle (PairIdx.pair i w hiw) w' →
        T.card = s ∧ ¬ HasRecoveryCycle (T.map eCol.toEmbedding) i := by
    intro w w' hiw hiw' hww' T hT
    rcases Finset.mem_biUnion.mp hT with ⟨c, hc, hTU⟩
    rcases Finset.mem_image.mp hTU with ⟨U, hU, rfl⟩
    have hcU : c ∉ U := fun h ↦
      Finset.disjoint_left.mp (disjoint_g3EdgeSet_vertSet x y _ w')
        hc ((Finset.mem_powersetCard.mp hU).1 h)
    exact ⟨by rw [Finset.card_insert_of_notMem hcU, (Finset.mem_powersetCard.mp hU).2]; omega,
      not_hasRecoveryCycle_single_edge hiw hiw' hww' hc (Finset.mem_powersetCard.mp hU).1⟩
  have hfwd_pair : ∀ {p q : PairIdx 3}, p ≠ q → ∀ {T}, T ∈ famPair p q →
      T.card = s ∧ ¬ HasRecoveryCycle (T.map eCol.toEmbedding) i := by
    intro p q hpq T hT
    dsimp [famPair] at hT
    split_ifs at hT with hs2
    · rcases Finset.mem_image.mp hT with ⟨⟨a, b⟩, hab, rfl⟩
      rw [Finset.mem_product] at hab
      have hne : a ≠ b := fun h ↦ Finset.disjoint_left.mp (disjoint_g3EdgeSet hpq)
        hab.1 (h ▸ hab.2)
      exact ⟨hs2 ▸ Finset.card_pair hne, not_hasRecoveryCycle_pair_edges i hpq hab.1 hab.2⟩
    · simp at hT
  have hF_T_iff : ∀ T, T ∈ F_T ↔ T.card = s ∧ ¬ HasRecoveryCycle (T.map eCol.toEmbedding) i := by
    intro T
    let S := T.map eCol.toEmbedding
    constructor
    · intro hT
      simp only [F_T, Finset.mem_union] at hT
      rcases hT with h0 | h1 | h2 | h12 | h13 | h23
      · exact ⟨(Finset.mem_powersetCard.mp h0).2,
          not_hasRecoveryCycle_of_subset_A0 i (Finset.mem_powersetCard.mp h0).1⟩
      · exact hfwd_single hij₁ hij₂ hj₁₂ h1
      · exact hfwd_single hij₂ hij₁ hj₁₂.symm h2
      · exact hfwd_pair hp12 h12
      · exact hfwd_pair hp13 h13
      · exact hfwd_pair hp23 h23
    · rintro ⟨hcard_T, hnot⟩
      have hnoV : ∀ w, (colSubsetGraph S).Reachable i w → ∀ r : Fin y, Sum.inr (w, r) ∉ T :=
        fun w hw r hr ↦ hnot ((hasRecoveryCycle_iff _ _).mpr
          (Or.inl ⟨w, hw, (hasVertexInSubset_iff _ _).mpr ⟨r, (g3_col_mem_map_iff T _).mpr hr⟩⟩))
      have huniq : ∀ {u v : Fin 3} (huv : u ≠ v),
          (colSubsetGraph S).Reachable i u → (colSubsetGraph S).Reachable i v →
          ∀ r₁ r₂ : Fin x, Sum.inl (PairIdx.pair u v huv, r₁) ∈ T →
            Sum.inl (PairIdx.pair u v huv, r₂) ∈ T → r₁ = r₂ := by
        intro u v huv hu hv r₁ r₂ hr1 hr2
        by_contra hne
        exact hnot ((hasRecoveryCycle_iff _ _).mpr (Or.inr (Or.inl ⟨u, v, hu, hv,
          (hasDoubleEdge_iff _ _ _).mpr ⟨huv, r₁, r₂, hne,
            (g3_col_mem_map_iff T _).mpr hr1, (g3_col_mem_map_iff T _).mpr hr2⟩⟩)))
      have hreach1 : hasE p₁ T → (colSubsetGraph S).Reachable i j₁ := fun ⟨r, hr⟩ ↦
        SimpleGraph.Adj.reachable ((g3_adj_iff T i j₁).mpr ⟨hij₁, r, hr⟩)
      have hreach2 : hasE p₂ T → (colSubsetGraph S).Reachable i j₂ := fun ⟨r, hr⟩ ↦
        SimpleGraph.Adj.reachable ((g3_adj_iff T i j₂).mpr ⟨hij₂, r, hr⟩)
      have hpair_case : ∀ {p q m : PairIdx 3} {rp rq : Fin x}, p ≠ q →
          (∀ z, z = p ∨ z = q ∨ z = m) →
          Sum.inl (p, rp) ∈ T → Sum.inl (q, rq) ∈ T → ¬ hasE m T →
          (colSubsetGraph S).Reachable i j₁ → (colSubsetGraph S).Reachable i j₂ →
          (∀ r₁ r₂ : Fin x, Sum.inl (p, r₁) ∈ T → Sum.inl (p, r₂) ∈ T → r₁ = r₂) →
          (∀ r₁ r₂ : Fin x, Sum.inl (q, r₁) ∈ T → Sum.inl (q, r₂) ∈ T → r₁ = r₂) →
          T ∈ famPair p q := by
        intro p q m rp rq hpq hcov hp_mem hq_mem hm_not hr1 hr2 hup huq
        have hT_eq : T = {Sum.inl (p, rp), Sum.inl (q, rq)} := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            rcases z with ⟨pz, rz⟩ | ⟨wz, rz⟩
            · rcases hcov pz with rfl | rfl | rfl
              · exact Or.inl (by rw [hup rz rp hz hp_mem])
              · exact Or.inr (by rw [huq rz rq hz hq_mem])
              · exact False.elim (hm_not ⟨rz, hz⟩)
            · exfalso
              rcases eq_or_add_one_or_add_two_fin3 i wz with hw | hw | hw
              · exact hnoV i (SimpleGraph.Reachable.refl i) rz (hw ▸ hz)
              · rw [hw] at hz; exact hnoV j₁ hr1 rz hz
              · rw [hw] at hz; exact hnoV j₂ hr2 rz hz
          · rintro (rfl | rfl) <;> assumption
        have hs2 : s = 2 := by
          have hne : (Sum.inl (p, rp) : G3Col x y) ≠ Sum.inl (q, rq) :=
            fun h ↦ hpq (congrArg Prod.fst (Sum.inl.inj h))
          rw [← hcard_T, hT_eq, Finset.card_pair hne]
        dsimp [famPair]
        split_ifs
        rw [Finset.mem_image]
        refine ⟨(Sum.inl (p, rp), Sum.inl (q, rq)), Finset.mem_product.mpr
          ⟨(mem_g3EdgeSet p _).mpr ⟨rp, rfl⟩, (mem_g3EdgeSet q _).mpr ⟨rq, rfl⟩⟩, hT_eq.symm⟩
      have hsingle_case : ∀ {p q m : PairIdx 3} {w₁ w₂ : Fin 3} {rp : Fin x},
          (∀ z, z = p ∨ z = q ∨ z = m) → (∀ w : Fin 3, w = i ∨ w = w₁ ∨ w = w₂) →
          Sum.inl (p, rp) ∈ T → ¬ hasE q T → ¬ hasE m T →
          (colSubsetGraph S).Reachable i w₁ →
          (∀ r₁ r₂ : Fin x, Sum.inl (p, r₁) ∈ T → Sum.inl (p, r₂) ∈ T → r₁ = r₂) →
          T ∈ famSingle p w₂ := by
        intro p q m w₁ w₂ rp hcov hcovw hp_mem hq_not hm_not hw1 hup
        let U := T.erase (Sum.inl (p, rp))
        have hU_sub : U ⊆ g3VertSet x y w₂ := by
          intro z hz
          have hzne := (Finset.mem_erase.mp hz).1
          have hzT := (Finset.mem_erase.mp hz).2
          rcases z with ⟨pz, rz⟩ | ⟨wz, rz⟩
          · exfalso
            rcases hcov pz with rfl | rfl | rfl
            · exact hzne (by rw [hup rz rp hzT hp_mem])
            · exact hq_not ⟨rz, hzT⟩
            · exact hm_not ⟨rz, hzT⟩
          · rcases hcovw wz with hw | hw | hw
            · exact False.elim (hnoV i (SimpleGraph.Reachable.refl i) rz (hw ▸ hzT))
            · rw [hw] at hzT; exact False.elim (hnoV w₁ hw1 rz hzT)
            · exact (mem_g3VertSet w₂ _).mpr ⟨rz, hw ▸ rfl⟩
        exact Finset.mem_biUnion.mpr ⟨Sum.inl (p, rp), (mem_g3EdgeSet p _).mpr ⟨rp, rfl⟩,
          Finset.mem_image.mpr ⟨U, Finset.mem_powersetCard.mpr
            ⟨hU_sub, by rw [Finset.card_erase_of_mem hp_mem, hcard_T]⟩,
            Finset.insert_erase hp_mem⟩⟩
      simp only [F_T, Finset.mem_union]
      by_cases he1 : hasE p₁ T
      · obtain ⟨r₁, hr₁⟩ := he1
        have hrj1 := hreach1 ⟨r₁, hr₁⟩
        by_cases he2 : hasE p₂ T
        · obtain ⟨r₂, hr₂⟩ := he2
          have hrj2 := hreach2 ⟨r₂, hr₂⟩
          have he3 : ¬ hasE p₃ T := fun ⟨r₃, hr₃⟩ ↦
            hnot (hasRecoveryCycle_three_of_all_edges i hr₁ hr₂ hr₃)
          refine Or.inr (Or.inr (Or.inr (Or.inl (hpair_case hp12 (pairIdx3_eq_or i) hr₁ hr₂ he3
            hrj1 hrj2 (fun a b ↦ huniq hij₁ (SimpleGraph.Reachable.refl i) hrj1 a b)
            (fun a b ↦ huniq hij₂ (SimpleGraph.Reachable.refl i) hrj2 a b)))))
        · by_cases he3 : hasE p₃ T
          · obtain ⟨r₃, hr₃⟩ := he3
            have hrj2 : (colSubsetGraph S).Reachable i j₂ :=
              hrj1.trans (SimpleGraph.Adj.reachable ((g3_adj_iff T j₁ j₂).mpr ⟨hj₁₂, r₃, hr₃⟩))
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpair_case hp13 (fun z ↦ by
              rcases pairIdx3_eq_or i z with h | h | h <;> tauto) hr₁ hr₃ he2 hrj1 hrj2
              (fun a b ↦ huniq hij₁ (SimpleGraph.Reachable.refl i) hrj1 a b)
              (fun a b ↦ huniq hj₁₂ hrj1 hrj2 a b))))))
          · exact Or.inr (Or.inl (hsingle_case (pairIdx3_eq_or i)
              (eq_or_add_one_or_add_two_fin3 i) hr₁ he2 he3 hrj1
              (fun a b ↦ huniq hij₁ (SimpleGraph.Reachable.refl i) hrj1 a b)))
      · by_cases he2 : hasE p₂ T
        · obtain ⟨r₂, hr₂⟩ := he2
          have hrj2 := hreach2 ⟨r₂, hr₂⟩
          by_cases he3 : hasE p₃ T
          · obtain ⟨r₃, hr₃⟩ := he3
            have hadj21 : (colSubsetGraph S).Adj j₂ j₁ := by
              refine (g3_adj_iff T j₂ j₁).mpr ⟨hj₁₂.symm, r₃, ?_⟩
              rwa [PairIdx.pair_comm hj₁₂.symm]
            have hrj1 : (colSubsetGraph S).Reachable i j₁ := hrj2.trans hadj21.reachable
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hpair_case hp23 (fun z ↦ by
              rcases pairIdx3_eq_or i z with h | h | h <;> tauto) hr₂ hr₃ he1 hrj1 hrj2
              (fun a b ↦ huniq hij₂ (SimpleGraph.Reachable.refl i) hrj2 a b)
              (fun a b ↦ huniq hj₁₂ hrj1 hrj2 a b))))))
          · refine Or.inr (Or.inr (Or.inl (hsingle_case (fun z ↦ by
              rcases pairIdx3_eq_or i z with h | h | h <;> tauto)
              (fun w ↦ by rcases eq_or_add_one_or_add_two_fin3 i w with h | h | h <;> tauto)
              hr₂ he1 he3 hrj2 (fun a b ↦ huniq hij₂ (SimpleGraph.Reachable.refl i) hrj2 a b))))
        · have hT_sub : T ⊆ A₀ := by
            intro z hz
            rcases z with ⟨pz, rz⟩ | ⟨wz, rz⟩
            · rcases pairIdx3_eq_or i pz with rfl | rfl | rfl
              · exact False.elim (he1 ⟨rz, hz⟩)
              · exact False.elim (he2 ⟨rz, hz⟩)
              · exact Finset.mem_union_left _ ((mem_g3EdgeSet p₃ _).mpr ⟨rz, rfl⟩)
            · rcases eq_or_add_one_or_add_two_fin3 i wz with hw | hw | hw
              · exact False.elim (hnoV i (SimpleGraph.Reachable.refl i) rz (hw ▸ hz))
              · exact Finset.mem_union_right _
                  (Finset.mem_union_left _ ((mem_g3VertSet j₁ _).mpr ⟨rz, hw ▸ rfl⟩))
              · exact Finset.mem_union_right _
                  (Finset.mem_union_right _ ((mem_g3VertSet j₂ _).mpr ⟨rz, hw ▸ rfl⟩))
          exact Or.inl (Finset.mem_powersetCard.mpr ⟨hT_sub, hcard_T⟩)
  have hd_all :
      Disjoint fam0 (fam1 ∪ (fam2 ∪ (fam12 ∪ (fam13 ∪ fam23)))) ∧
      Disjoint fam1 (fam2 ∪ (fam12 ∪ (fam13 ∪ fam23))) ∧
      Disjoint fam2 (fam12 ∪ (fam13 ∪ fam23)) ∧
      Disjoint fam12 (fam13 ∪ fam23) ∧
      Disjoint fam13 fam23 := by
    simp only [Finset.disjoint_union_right]
    simp only [Finset.disjoint_left]
    refine ⟨⟨fun _ h0 h1 ↦ (hsig0 h0).1 (hsigSingle hp12 hp13 h1).1,
        fun _ h0 h2 ↦ (hsig0 h0).2 (hsigSingle hp12.symm hp23 h2).1,
        fun _ h0 h12 ↦ (hsig0 h0).1 (hsigPair hp13 hp23 h12).1,
        fun _ h0 h13 ↦ (hsig0 h0).1 (hsigPair hp12 hp23.symm h13).1,
        fun _ h0 h23 ↦ (hsig0 h0).2 (hsigPair hp12.symm hp13.symm h23).1⟩,
      ⟨fun _ h1 h2 ↦ (hsigSingle hp12 hp13 h1).2.1 (hsigSingle hp12.symm hp23 h2).1,
        fun _ h1 h12 ↦ (hsigSingle hp12 hp13 h1).2.1 (hsigPair hp13 hp23 h12).2.1,
        fun _ h1 h13 ↦ (hsigSingle hp12 hp13 h1).2.2 (hsigPair hp12 hp23.symm h13).2.1,
        fun _ h1 h23 ↦ (hsigSingle hp12 hp13 h1).2.1 (hsigPair hp12.symm hp13.symm h23).1⟩,
      ⟨fun _ h2 h12 ↦ (hsigSingle hp12.symm hp23 h2).2.1 (hsigPair hp13 hp23 h12).1,
        fun _ h2 h13 ↦ (hsigSingle hp12.symm hp23 h2).2.1 (hsigPair hp12 hp23.symm h13).1,
        fun _ h2 h23 ↦ (hsigSingle hp12.symm hp23 h2).2.2 (hsigPair hp12.symm hp13.symm h23).2.1⟩,
      ⟨fun _ h12 h13 ↦ (hsigPair hp13 hp23 h12).2.2 (hsigPair hp12 hp23.symm h13).2.1,
        fun _ h12 h23 ↦ (hsigPair hp13 hp23 h12).2.2 (hsigPair hp12.symm hp13.symm h23).2.1⟩,
      fun _ h13 h23 ↦ (hsigPair hp12 hp23.symm h13).2.2 (hsigPair hp12.symm hp13.symm h23).1⟩
  have hF_eq : F_S = F_T.map
      ⟨fun T ↦ T.map eCol.toEmbedding, Finset.map_injective eCol.toEmbedding⟩ := by
    ext S
    simp only [F_S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hS_card, hnot⟩
      refine ⟨S.map eCol.symm.toEmbedding, ?_, by ext c; simp [eCol]⟩
      have hback : (S.map eCol.symm.toEmbedding).map eCol.toEmbedding = S := by
        ext c; simp [eCol]
      rw [hF_T_iff, Finset.card_map, hS_card, hback]
      exact ⟨rfl, hnot⟩
    · rintro ⟨T, hT, rfl⟩
      rw [Finset.card_map]
      exact (hF_T_iff T).mp hT
  rw [betaCount_eq_card_powersetCard]
  change F_S.card = _
  rw [hF_eq, Finset.card_map]
  dsimp only [F_T]
  rw [Finset.card_union_of_disjoint hd_all.1, Finset.card_union_of_disjoint hd_all.2.1,
    Finset.card_union_of_disjoint hd_all.2.2.1, Finset.card_union_of_disjoint hd_all.2.2.2.1,
    Finset.card_union_of_disjoint hd_all.2.2.2.2, hfam0_card, hfamSingle_card p₁ j₂,
    hfamSingle_card p₂ j₁, hfamPair_card hp12, hfamPair_card hp13, hfamPair_card hp23]
  split_ifs <;> ring

/-! ### Hockey-stick binomial reciprocal sum and closed form for `G_3(x, y)` -/

private lemma sum_Ico_choose_div_choose {M r n : ℕ} (hM : M + r + 1 ≤ n) :
    ∑ s ∈ Finset.Ico r (M + r + 1), ((M.choose (s - r) : ℝ) / ((n - 1).choose s : ℝ)) =
      (Nat.factorial r * n : ℝ) / ∏ j ∈ Finset.range (r + 1), ((n - M - j : ℕ) : ℝ) := by
  induction M generalizing r n with
  | zero =>
    rw [zero_add, Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, Nat.sub_zero]
    have hc_pos : ((n - 1).choose r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hp_pos : (∏ j ∈ Finset.range (r + 1), ((n - j : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        Nat.cast_ne_zero.mpr (by rw [Finset.mem_range] at hj; omega)
    rw [div_eq_div_iff hc_pos hp_pos, one_mul]
    have hnat : ∏ j ∈ Finset.range (r + 1), (n - j) =
        Nat.factorial r * n * (n - 1).choose r := by
      rw [Finset.prod_range_succ' (fun j ↦ n - j) r, Nat.sub_zero]
      have hdesc : ∏ j ∈ Finset.range r, (n - (j + 1)) = (n - 1).descFactorial r := by
        rw [Nat.descFactorial_eq_prod_range]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Nat.sub_sub, add_comm 1 j]
      rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose]
      ring
    exact_mod_cast hnat
  | succ M ih =>
    have ih1 := ih (by omega : M + r + 1 ≤ n)
    have ih2 := ih (by omega : M + (r + 1) + 1 ≤ n)
    rw [Finset.sum_Ico_eq_sum_range, show M + 1 + r + 1 - r = M + 2 by omega]
    simp_rw [Nat.add_sub_cancel_left]
    rw [Finset.sum_range_succ' (fun k ↦ ((M + 1).choose k : ℝ) / ((n - 1).choose (r + k) : ℝ))
      (M + 1), add_zero, Nat.choose_zero_right, Nat.cast_one]
    have hsplit :
        ∑ k ∈ Finset.range (M + 1),
            ((M + 1).choose (k + 1) : ℝ) / ((n - 1).choose (r + (k + 1)) : ℝ) =
          ∑ k ∈ Finset.range (M + 1),
            ((M.choose (k + 1) : ℝ) / ((n - 1).choose (r + (k + 1)) : ℝ) +
              (M.choose k : ℝ) / ((n - 1).choose ((r + 1) + k) : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, add_comm (M.choose k), Nat.cast_add, add_div,
        show r + (k + 1) = (r + 1) + k by ring]
    rw [hsplit, Finset.sum_add_distrib, add_right_comm]
    have hfirst :
        (∑ k ∈ Finset.range (M + 1), (M.choose (k + 1) : ℝ) / ((n - 1).choose (r + (k + 1)) : ℝ)) +
            (1 : ℝ) / ((n - 1).choose r : ℝ) =
          ∑ s ∈ Finset.Ico r (M + r + 1), (M.choose (s - r) : ℝ) / ((n - 1).choose s : ℝ) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self M), Nat.cast_zero,
        zero_div, add_zero, Finset.sum_Ico_eq_sum_range, show M + r + 1 - r = M + 1 by omega]
      simp_rw [Nat.add_sub_cancel_left]
      rw [Finset.sum_range_succ' (fun k ↦ (M.choose k : ℝ) / ((n - 1).choose (r + k) : ℝ)) M,
        add_zero, Nat.choose_zero_right, Nat.cast_one]
    have hsecond :
        ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) / ((n - 1).choose ((r + 1) + k) : ℝ) =
          ∑ s ∈ Finset.Ico (r + 1) (M + (r + 1) + 1),
            (M.choose (s - (r + 1)) : ℝ) / ((n - 1).choose s : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range, show M + (r + 1) + 1 - (r + 1) = M + 1 by omega]
      simp_rw [Nat.add_sub_cancel_left]
    rw [hfirst, hsecond, ih1, ih2]
    let P : ℝ := ∏ j ∈ Finset.range (r + 1), ((n - M - j : ℕ) : ℝ)
    let Q : ℝ := ∏ j ∈ Finset.range (r + 1), ((n - (M + 1) - j : ℕ) : ℝ)
    have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
      Nat.cast_ne_zero.mpr (by rw [Finset.mem_range] at hj; omega)
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
      Nat.cast_ne_zero.mpr (by rw [Finset.mem_range] at hj; omega)
    have hprod2 : ∏ j ∈ Finset.range (r + 1 + 1), ((n - M - j : ℕ) : ℝ) =
        P * ((n - M - (r + 1) : ℕ) : ℝ) :=
      Finset.prod_range_succ (fun j ↦ ((n - M - j : ℕ) : ℝ)) (r + 1)
    have hprod2' : ∏ j ∈ Finset.range (r + 1 + 1), ((n - M - j : ℕ) : ℝ) =
        Q * ((n - M : ℕ) : ℝ) := by
      rw [Finset.prod_range_succ' (fun j ↦ ((n - M - j : ℕ) : ℝ)) (r + 1), Nat.sub_zero]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1; omega
    have hPQ : P * ((n - M - (r + 1) : ℕ) : ℝ) = Q * ((n - M : ℕ) : ℝ) :=
      hprod2.symm.trans hprod2'
    have hd1 : ((n - M - (r + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd_nat : ((n - M - (r + 1) : ℕ) : ℝ) + ((r : ℝ) + 1) = ((n - M : ℕ) : ℝ) := by
      rw [← Nat.cast_succ]
      exact_mod_cast (show n - M - (r + 1) + (r + 1) = n - M by omega)
    change (Nat.factorial r * n : ℝ) / P +
        (Nat.factorial (r + 1) * n : ℝ) /
          ∏ j ∈ Finset.range (r + 1 + 1), ((n - M - j : ℕ) : ℝ) =
      (Nat.factorial r * n : ℝ) / Q
    rw [hprod2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hnum : (Nat.factorial r : ℝ) * n / P +
        ((r + 1 : ℝ) * (Nat.factorial r : ℝ) * n) / (P * ((n - M - (r + 1) : ℕ) : ℝ)) =
      (Nat.factorial r : ℝ) * n * ((n - M : ℕ) : ℝ) / (P * ((n - M - (r + 1) : ℕ) : ℝ)) := by
      field_simp [hP_ne, hd1]
      rw [hadd_nat]
    rw [hnum, hPQ, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (by omega : n - M ≠ 0))]

/-- Real expected column draws to recover strand `i` of a recovery-complete `G_3(x, y)` matrix
with `β ≠ 0` and `1 ≤ x, 1 ≤ y`. -/
theorem toReal_tauExpMatrix_g3Rep {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 3 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y)) (hx : 1 ≤ x) (hy : 1 ≤ y) (i : Fin 3) :
    (tauExpMatrix (gkRepMatrix β exps y) i).toReal =
      1 + (x + 2 * y : ℝ) / (2 * x + y) +
        2 * x * (3 * x + 3 * y : ℝ) / ((3 * x + 2 * y : ℝ) * (3 * x + 2 * y - 1)) +
        3 * (x : ℝ) ^ 2 / (((3 * x + 3 * y - 1).choose 2 : ℕ) : ℝ) := by
  rw [toReal_tauExpMatrix_eq_one_add_sum_beta hrc.rank_eq i]
  let n : ℕ := 3 * y + Nat.choose 3 2 * x
  have hn_eq : n = 3 * x + 3 * y := by
    have : Nat.choose 3 2 = 3 := by decide
    dsimp [n]; rw [this]; ring
  have hterm : ∀ s ∈ Finset.Ico 1 n,
      (betaCount (gkRepMatrix β exps y) i s : ℝ) / ((n - 1).choose s : ℝ) =
        ((x + 2 * y).choose s : ℝ) / ((n - 1).choose s : ℝ) +
          (2 * (x : ℝ) * (y.choose (s - 1) : ℝ)) / ((n - 1).choose s : ℝ) +
          (if s = 2 then 3 * (x : ℝ) ^ 2 else 0) / ((n - 1).choose s : ℝ) := by
    intro s hs
    rw [betaCount_g3Rep hβ hrc i (Finset.mem_Ico.mp hs).1]
    push_cast
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum1 : 1 + ∑ s ∈ Finset.Ico 1 n, ((x + 2 * y).choose s : ℝ) / ((n - 1).choose s : ℝ) =
      1 + (x + 2 * y : ℝ) / (2 * x + y) := by
    have hle1 : x + 2 * y + 1 ≤ n := by omega
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ x + 2 * y + 1) hle1]
    have htail : ∑ s ∈ Finset.Ico (x + 2 * y + 1) n,
        ((x + 2 * y).choose s : ℝ) / ((n - 1).choose s : ℝ) =
        0 := Finset.sum_eq_zero fun s hs ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hs).1, Nat.cast_zero, zero_div]
    rw [htail, add_zero]
    have hadd0 :
        1 + ∑ s ∈ Finset.Ico 1 (x + 2 * y + 1),
            ((x + 2 * y).choose s : ℝ) / ((n - 1).choose s : ℝ) =
          ∑ s ∈ Finset.Ico 0 (x + 2 * y + 1),
            ((x + 2 * y).choose (s - 0) : ℝ) / ((n - 1).choose s : ℝ) := by
      symm
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < x + 2 * y + 1)]
      simp
    rw [hadd0, sum_Ico_choose_div_choose (M := x + 2 * y) (r := 0) (n := n) hle1,
      Finset.range_one, Finset.prod_singleton, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one,
      one_mul, hn_eq]
    have hsub : ((3 * x + 3 * y - (x + 2 * y) : ℕ) : ℝ) = 2 * x + y := by
      exact_mod_cast (show 3 * x + 3 * y - (x + 2 * y) = 2 * x + y by omega)
    rw [hsub]
    have hden : (2 * (x : ℝ) + y) ≠ 0 := by positivity
    push_cast; field_simp [hden]; ring
  have hsum2 : ∑ s ∈ Finset.Ico 1 n,
        (2 * (x : ℝ) * (y.choose (s - 1) : ℝ)) / ((n - 1).choose s : ℝ) =
      2 * x * (3 * x + 3 * y : ℝ) / ((3 * x + 2 * y : ℝ) * (3 * x + 2 * y - 1)) := by
    have hle2 : y + 2 ≤ n := by omega
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ y + 2) hle2]
    have htail : ∑ s ∈ Finset.Ico (y + 2) n,
        (2 * (x : ℝ) * (y.choose (s - 1) : ℝ)) / ((n - 1).choose s : ℝ) =
        0 := Finset.sum_eq_zero fun s hs ↦ by
      have hlt : y < s - 1 := by have := (Finset.mem_Ico.mp hs).1; omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_div]
    rw [htail, add_zero]
    simp_rw [mul_div_assoc]
    rw [← Finset.mul_sum, sum_Ico_choose_div_choose (M := y) (r := 1) (n := n) hle2,
      Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton, Nat.sub_zero,
      Nat.factorial_one, Nat.cast_one, one_mul, hn_eq]
    have hsub0 : ((3 * x + 3 * y - y : ℕ) : ℝ) = 3 * x + 2 * y := by
      exact_mod_cast (show 3 * x + 3 * y - y = 3 * x + 2 * y by omega)
    have hsub1 : ((3 * x + 3 * y - y - 1 : ℕ) : ℝ) = 3 * x + 2 * y - 1 := by
      rw [show 3 * x + 3 * y - y - 1 = 3 * x + 2 * y - 1 by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hsub0, hsub1]; push_cast; ring
  have hsum3 : ∑ s ∈ Finset.Ico 1 n,
        (if s = 2 then 3 * (x : ℝ) ^ 2 else 0) / ((n - 1).choose s : ℝ) =
      3 * (x : ℝ) ^ 2 / (((3 * x + 3 * y - 1).choose 2 : ℕ) : ℝ) := by
    have h2mem : 2 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hrew : ∑ s ∈ Finset.Ico 1 n,
          (if s = 2 then 3 * (x : ℝ) ^ 2 else 0) / ((n - 1).choose s : ℝ) =
        ∑ s ∈ Finset.Ico 1 n,
          (if s = 2 then 3 * (x : ℝ) ^ 2 / ((n - 1).choose 2 : ℝ) else 0) :=
      Finset.sum_congr rfl fun s _ ↦ by
        split_ifs with hs2
        · subst hs2; rfl
        · simp
    rw [hrew, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd h2mem h), hn_eq]
  linarith [hsum1, hsum2, hsum3]

/-- Closed-form worst-case expectation `(TmaxMatrix (gkRepMatrix β exps y)).toReal` for `k = 3`,
`β ≠ 0`, `1 ≤ x`, `1 ≤ y`. -/
theorem toReal_TmaxMatrix_g3Rep {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 3 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y)) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (TmaxMatrix (gkRepMatrix β exps y)).toReal =
      1 + (x + 2 * y : ℝ) / (2 * x + y) +
        2 * x * (3 * x + 3 * y : ℝ) / ((3 * x + 2 * y : ℝ) * (3 * x + 2 * y - 1)) +
        3 * (x : ℝ) ^ 2 / (((3 * x + 3 * y - 1).choose 2 : ℕ) : ℝ) := by
  rw [toReal_TmaxMatrix_eq_sup hrc.rank_eq]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (toReal_tauExpMatrix_g3Rep hβ hrc hx hy i).le) ?_
  calc _ = (tauExpMatrix (gkRepMatrix β exps y) 0).toReal :=
          (toReal_tauExpMatrix_g3Rep hβ hrc hx hy 0).symm
      _ ≤ _ := Finset.le_sup' (fun i : Fin 3 ↦ (tauExpMatrix (gkRepMatrix β exps y) i).toReal)
          (Finset.mem_univ 0)

/-- Extended nonnegative real form of `toReal_TmaxMatrix_g3Rep`. -/
theorem TmaxMatrix_g3Rep {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 3 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y)) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    TmaxMatrix (gkRepMatrix β exps y) = ENNReal.ofReal
      (1 + (x + 2 * y : ℝ) / (2 * x + y) +
        2 * x * (3 * x + 3 * y : ℝ) / ((3 * x + 2 * y : ℝ) * (3 * x + 2 * y - 1)) +
        3 * (x : ℝ) ^ 2 / (((3 * x + 3 * y - 1).choose 2 : ℕ) : ℝ)) := by
  rw [← toReal_TmaxMatrix_g3Rep hβ hrc hx hy,
    ENNReal.ofReal_toReal (TmaxMatrix_ne_top_of_rank_eq hrc.rank_eq)]

private lemma cast_choose_two_eq (m : ℕ) :
    ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  rcases m with _ | m
  · simp
  · have hmul : 2 * (m + 1).choose 2 = m * (m + 1) := by
      simpa [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] using
        (Nat.descFactorial_eq_factorial_mul_choose (m + 1) 2).symm
    have hreal : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hmul
    have hm : (m : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
    rw [hm] at hreal
    linarith

private lemma choose_div_choose_eq_prod {a b s : ℕ} (hsb : s ≤ b) :
    ((a.choose s : ℕ) : ℝ) / ((b.choose s : ℕ) : ℝ) =
      ∏ j ∈ Finset.range s, ((a : ℝ) - j) / ((b : ℝ) - j) := by
  have hb_pos : ((b.choose s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsb).ne'
  have hprod_b : (∏ j ∈ Finset.range s, ((b : ℝ) - j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      have : (j : ℝ) < b := Nat.cast_lt.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hsb)
      linarith
  have hfac_a : (Nat.factorial s : ℝ) * (a.choose s : ℝ) =
      ∏ j ∈ Finset.range s, ((a : ℝ) - j) := by
    by_cases hsa : s ≤ a
    · have hnat : Nat.factorial s * a.choose s = ∏ j ∈ Finset.range s, (a - j) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      have hcast : ((∏ j ∈ Finset.range s, (a - j) : ℕ) : ℝ) =
          ∏ j ∈ Finset.range s, ((a : ℝ) - j) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Nat.cast_sub (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hsa).le]
      rw [← hcast]; exact_mod_cast hnat
    · have ha_lt : a < s := Nat.lt_of_not_le hsa
      rw [Nat.choose_eq_zero_of_lt ha_lt, Nat.cast_zero, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_range.mpr ha_lt) (sub_self _)).symm
  have hfac_b : (Nat.factorial s : ℝ) * (b.choose s : ℝ) =
      ∏ j ∈ Finset.range s, ((b : ℝ) - j) := by
    have hnat : Nat.factorial s * b.choose s = ∏ j ∈ Finset.range s, (b - j) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hcast : ((∏ j ∈ Finset.range s, (b - j) : ℕ) : ℝ) =
        ∏ j ∈ Finset.range s, ((b : ℝ) - j) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Nat.cast_sub (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hsb).le]
    rw [← hcast]; exact_mod_cast hnat
  rw [Finset.prod_div_distrib, div_eq_div_iff hb_pos hprod_b]
  calc (a.choose s : ℝ) * ∏ j ∈ Finset.range s, ((b : ℝ) - j)
      = (a.choose s : ℝ) * ((Nat.factorial s : ℝ) * (b.choose s : ℝ)) := by rw [hfac_b]
    _ = ((Nat.factorial s : ℝ) * (a.choose s : ℝ)) * (b.choose s : ℝ) := by ring
    _ = (∏ j ∈ Finset.range s, ((a : ℝ) - j)) * (b.choose s : ℝ) := by rw [hfac_a]

/-- Appendix A (`main.tex:1641`) decomposition of `(TmaxMatrix (gkRepMatrix β exps y)).toReal`
for `G_3(x, y)` with `β ≠ 0`, `1 ≤ x`, and `1 ≤ y`. -/
theorem toReal_TmaxMatrix_g3Rep_appendixA {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 3 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y)) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (TmaxMatrix (gkRepMatrix β exps y)).toReal =
      3 + 2 / ((3 * x + 3 * y : ℝ) - 2) - ((y : ℝ) - 1) / ((3 * x + 3 * y : ℝ) - 1) -
        (2 * ((y : ℝ) * x + (x.choose 2 : ℝ)) + (y : ℝ) * (3 * x + 2 * y) +
            (1 / 2 : ℝ) * y * ((y : ℝ) - 1)) /
          (((3 * x + 3 * y - 1).choose 2 : ℕ) : ℝ) +
        (∑ s ∈ Finset.Icc 3 (x + 2 * y),
          ∏ j ∈ Finset.range s,
            ((x + 2 * y : ℝ) - j) / ((3 * x + 3 * y : ℝ) - j - 1)) +
        ∑ s ∈ Finset.Icc 3 (y + 1),
          (2 * (x : ℝ) * (y.choose (s - 1) : ℝ)) / (((3 * x + 3 * y - 1).choose s : ℕ) : ℝ) := by
  have h0 : (TmaxMatrix (gkRepMatrix β exps y)).toReal =
      (tauExpMatrix (gkRepMatrix β exps y) 0).toReal := by
    rw [toReal_TmaxMatrix_g3Rep hβ hrc hx hy, toReal_tauExpMatrix_g3Rep hβ hrc hx hy 0]
  rw [h0, toReal_tauExpMatrix_eq_one_add_sum_beta hrc.rank_eq 0]
  let n : ℕ := 3 * y + Nat.choose 3 2 * x
  have hn_eq : n = 3 * x + 3 * y := by
    have : Nat.choose 3 2 = 3 := by decide
    dsimp [n]; rw [this]; ring
  have h13 : Finset.Ico 1 n = insert 1 (insert 2 (Finset.Ico 3 n)) := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [h13, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hterm_tail : ∀ s ∈ Finset.Ico 3 n,
      (betaCount (gkRepMatrix β exps y) 0 s : ℝ) / ((n - 1).choose s : ℝ) =
        ((x + 2 * y).choose s : ℝ) / ((n - 1).choose s : ℝ) +
          (2 * (x : ℝ) * (y.choose (s - 1) : ℝ)) / ((n - 1).choose s : ℝ) := fun s hs ↦ by
    have hs3 : 3 ≤ s := (Finset.mem_Ico.mp hs).1
    rw [betaCount_g3Rep hβ hrc 0 (by omega : 1 ≤ s), ite_eq_right_iff.mpr (by omega), add_zero]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm_tail, Finset.sum_add_distrib]
  have hsum_A : ∑ s ∈ Finset.Ico 3 n, ((x + 2 * y).choose s : ℝ) / ((n - 1).choose s : ℝ) =
      ∑ s ∈ Finset.Icc 3 (x + 2 * y),
        ∏ j ∈ Finset.range s, ((x + 2 * y : ℝ) - j) / ((3 * x + 3 * y : ℝ) - j - 1) := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : 3 ≤ x + 2 * y + 1)
      (by omega : x + 2 * y + 1 ≤ n)]
    have htail : ∑ s ∈ Finset.Ico (x + 2 * y + 1) n,
        ((x + 2 * y).choose s : ℝ) / ((n - 1).choose s : ℝ) =
        0 := Finset.sum_eq_zero fun s hs ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hs).1, Nat.cast_zero, zero_div]
    rw [htail, add_zero, show Finset.Icc 3 (x + 2 * y) = Finset.Ico 3 (x + 2 * y + 1) by
      ext s; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [choose_div_choose_eq_prod (by have := (Finset.mem_Ico.mp hs).2; omega)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcast : ((n - 1 : ℕ) : ℝ) - j = (3 * x + 3 * y : ℝ) - j - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), hn_eq]; push_cast; ring
    rw [hcast]; push_cast; rfl
  have hsum_B : ∑ s ∈ Finset.Ico 3 n,
        (2 * (x : ℝ) * (y.choose (s - 1) : ℝ)) / ((n - 1).choose s : ℝ) =
      ∑ s ∈ Finset.Icc 3 (y + 1),
        (2 * (x : ℝ) * (y.choose (s - 1) : ℝ)) / (((3 * x + 3 * y - 1).choose s : ℕ) : ℝ) := by
    rw [show Finset.Icc 3 (y + 1) = Finset.Ico 3 (y + 2) by
      ext s; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    by_cases hy2 : 3 ≤ y + 2
    · rw [← Finset.sum_Ico_consecutive _ hy2 (by omega : y + 2 ≤ n)]
      have htail : ∑ s ∈ Finset.Ico (y + 2) n,
          (2 * (x : ℝ) * (y.choose (s - 1) : ℝ)) / ((n - 1).choose s : ℝ) =
          0 := Finset.sum_eq_zero fun s hs ↦ by
        have hlt : y < s - 1 := by have := (Finset.mem_Ico.mp hs).1; omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_div]
      rw [htail, add_zero, hn_eq]
    · have hy1 : y = 1 := by omega
      subst hy1
      rw [show Finset.Ico 3 (1 + 2) = ∅ by decide, Finset.sum_empty]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs3 : 3 ≤ s := (Finset.mem_Ico.mp hs).1
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < s - 1), Nat.cast_zero, mul_zero, zero_div]
  rw [hsum_A, hsum_B]
  have hhead :
      1 + ((betaCount (gkRepMatrix β exps y) 0 1 : ℝ) / ((n - 1).choose 1 : ℝ) +
          (betaCount (gkRepMatrix β exps y) 0 2 : ℝ) / ((n - 1).choose 2 : ℝ)) =
        3 + 2 / ((3 * x + 3 * y : ℝ) - 2) - ((y : ℝ) - 1) / ((3 * x + 3 * y : ℝ) - 1) -
          (2 * ((y : ℝ) * x + (x.choose 2 : ℝ)) + (y : ℝ) * (3 * x + 2 * y) +
              (1 / 2 : ℝ) * y * ((y : ℝ) - 1)) /
            (((3 * x + 3 * y - 1).choose 2 : ℕ) : ℝ) := by
    rw [betaCount_g3Rep hβ hrc 0 (by omega : 1 ≤ 1), betaCount_g3Rep hβ hrc 0 (by omega : 1 ≤ 2)]
    simp only [OfNat.one_ne_ofNat, ↓reduceIte, add_zero, Nat.sub_self, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.reduceSub, hn_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le' hx
    obtain ⟨y', rfl⟩ := Nat.exists_eq_add_of_le' hy
    rw [show 3 * (x' + 1) + 3 * (y' + 1) - 1 = 3 * x' + 3 * y' + 5 by omega,
      cast_choose_two_eq (3 * x' + 3 * y' + 5), cast_choose_two_eq (x' + 1 + 2 * (y' + 1)),
      cast_choose_two_eq (x' + 1)]
    push_cast
    rw [show 3 * ((x' : ℝ) + 1) + 3 * ((y' : ℝ) + 1) - 2 = 3 * x' + 3 * y' + 4 by ring,
      show 3 * ((x' : ℝ) + 1) + 3 * ((y' : ℝ) + 1) - 1 = 3 * x' + 3 * y' + 5 by ring,
      show (3 * (x' : ℝ) + 3 * y' + 5) - 1 = 3 * x' + 3 * y' + 4 by ring]
    field_simp
    ring
  linarith [hhead]

/-! ### Lemma 5, `[BLLLRS25]` limit, and Repaired Corollary 2 -/

/-- Exact asymptotic limit from `[BLLLRS25]` (`main.tex:788`) for
`lim_{x → ∞} T_max(G_3(x, α x))`. -/
noncomputable def threeStrandBLLLRS (α : ℝ) : ℝ :=
  (153 + 543 * α + 805 * α ^ 2 + 611 * α ^ 3 + 234 * α ^ 4 + 36 * α ^ 5) /
    (3 * (1 + α) ^ 2 * (2 + α) * (3 + 2 * α) ^ 2)

/-- Definitional formula for `threeStrandBLLLRS`. -/
theorem threeStrandBLLLRS_def (α : ℝ) :
    threeStrandBLLLRS α =
      (153 + 543 * α + 805 * α ^ 2 + 611 * α ^ 3 + 234 * α ^ 4 + 36 * α ^ 5) /
        (3 * (1 + α) ^ 2 * (2 + α) * (3 + 2 * α) ^ 2) := by
  rfl

/-- Upper-bound expression from Lemma 5 (`main.tex:778`). -/
noncomputable def threeStrandLemma5Bound (α : ℝ) : ℝ :=
  3 - α / (3 + 3 * α) - (2 + 10 * α + 5 * α ^ 2) / (9 * (1 + α) ^ 2) +
    (1 + 2 * α) ^ 3 / (9 * (1 + α) ^ 2 * (2 + α)) +
    2 * α ^ 2 * (9 + 7 * α) / (9 * (1 + α) ^ 2 * (3 + 2 * α) ^ 2)

/-- Definitional formula for `threeStrandLemma5Bound`. -/
theorem threeStrandLemma5Bound_def (α : ℝ) :
    threeStrandLemma5Bound α =
      3 - α / (3 + 3 * α) - (2 + 10 * α + 5 * α ^ 2) / (9 * (1 + α) ^ 2) +
        (1 + 2 * α) ^ 3 / (9 * (1 + α) ^ 2 * (2 + α)) +
        2 * α ^ 2 * (9 + 7 * α) / (9 * (1 + α) ^ 2 * (3 + 2 * α) ^ 2) := by
  rfl

/-- Exact algebraic equivalence between the `[BLLLRS25]` limit (`threeStrandBLLLRS α`) and the
Lemma 5 upper-bound expression (`threeStrandLemma5Bound α`) for all `α ≥ 0`. -/
theorem threeStrandBLLLRS_eq_lemma5Bound {α : ℝ} (hα : 0 ≤ α) :
    threeStrandBLLLRS α = threeStrandLemma5Bound α := by
  rw [threeStrandBLLLRS_def, threeStrandLemma5Bound_def]
  have h1 : 1 + α ≠ 0 := by linarith
  have h2 : 2 + α ≠ 0 := by linarith
  have h3 : 3 + 2 * α ≠ 0 := by linarith
  have h33 : 3 + 3 * α ≠ 0 := by linarith
  field_simp [h1, h2, h3, h33]
  ring

private lemma threeStrandBLLLRS_eq_four_terms {α : ℝ} (hα : 0 ≤ α) :
    threeStrandBLLLRS α =
      1 + (1 + 2 * α) / (2 + α) + 6 * (1 + α) / (3 + 2 * α) ^ 2 + 2 / (3 * (1 + α) ^ 2) := by
  rw [threeStrandBLLLRS_def]
  have h1 : 1 + α ≠ 0 := by linarith
  have h2 : 2 + α ≠ 0 := by linarith
  have h3 : 3 + 2 * α ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ring

/-- Convergence of `(TmaxMatrix (gkRepMatrix (β x) (exps x) (y x))).toReal` to both
`threeStrandBLLLRS α` and `threeStrandLemma5Bound α` for any recovery-complete sequence of
`G_3(x, y x)` matrices with `y x / x → α`. -/
theorem tendsto_toReal_TmaxMatrix_g3Rep {F : ℕ → Type*} [∀ x, Field (F x)]
    {α : ℝ} (hα : 0 ≤ α) {y : ℕ → ℕ} (hy : ∀ x, 1 ≤ y x)
    (hy_tendsto : Filter.Tendsto (fun x : ℕ ↦ (y x : ℝ) / x) Filter.atTop (𝓝 α))
    (β : ∀ x : ℕ, F x) (hβ : ∀ x, β x ≠ 0)
    (exps : ∀ x : ℕ, PairIdx 3 × Fin x → ℕ)
    (hrc : ∀ x : ℕ, IsRecoveryComplete (gkRepMatrix (β x) (exps x) (y x))) :
    Filter.Tendsto
        (fun x : ℕ ↦ (TmaxMatrix (gkRepMatrix (β x) (exps x) (y x))).toReal)
        Filter.atTop (𝓝 (threeStrandBLLLRS α)) ∧
      Filter.Tendsto
        (fun x : ℕ ↦ (TmaxMatrix (gkRepMatrix (β x) (exps x) (y x))).toReal)
        Filter.atTop (𝓝 (threeStrandLemma5Bound α)) := by
  let u : ℕ → ℝ := fun x ↦ (y x : ℝ) / x
  have hinv : Filter.Tendsto (fun x : ℕ ↦ (x : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2α : 2 + α ≠ 0 := by linarith
  have h32α : 3 + 2 * α ≠ 0 := by linarith
  have h1α : 1 + α ≠ 0 := by linarith
  have hlim1 : Filter.Tendsto (fun x : ℕ ↦ (1 + 2 * u x) / (2 + u x)) Filter.atTop
      (𝓝 ((1 + 2 * α) / (2 + α))) :=
    (tendsto_const_nhds.add (hy_tendsto.const_mul 2)).div
      (tendsto_const_nhds.add hy_tendsto) h2α
  have hlim2 : Filter.Tendsto
      (fun x : ℕ ↦ 2 * (3 + 3 * u x) / ((3 + 2 * u x) * (3 + 2 * u x - (x : ℝ)⁻¹)))
      Filter.atTop (𝓝 (6 * (1 + α) / (3 + 2 * α) ^ 2)) := by
    have hdiv :=
      (((tendsto_const_nhds (x := (3 : ℝ))).add (hy_tendsto.const_mul 3)).const_mul 2).div
        (((tendsto_const_nhds (x := (3 : ℝ))).add (hy_tendsto.const_mul 2)).mul
          (((tendsto_const_nhds (x := (3 : ℝ))).add (hy_tendsto.const_mul 2)).sub hinv))
        (by rw [sub_zero]; exact mul_ne_zero h32α h32α)
    rwa [show 2 * (3 + 3 * α) / ((3 + 2 * α) * (3 + 2 * α - 0)) =
      6 * (1 + α) / (3 + 2 * α) ^ 2 by field_simp [h32α]; ring] at hdiv
  have hlim3 : Filter.Tendsto
      (fun x : ℕ ↦ 6 / ((3 + 3 * u x - (x : ℝ)⁻¹) * (3 + 3 * u x - 2 * (x : ℝ)⁻¹)))
      Filter.atTop (𝓝 (2 / (3 * (1 + α) ^ 2))) := by
    have h33 : 3 + 3 * α ≠ 0 := by linarith
    have hdiv := (tendsto_const_nhds (x := (6 : ℝ))).div
      (((tendsto_const_nhds.add (hy_tendsto.const_mul 3)).sub hinv).mul
        ((tendsto_const_nhds.add (hy_tendsto.const_mul 3)).sub (hinv.const_mul 2)))
      (by simp only [sub_zero, mul_zero]; exact mul_ne_zero h33 h33)
    rwa [show (6 : ℝ) / ((3 + 3 * α - 0) * (3 + 3 * α - 2 * 0)) =
      2 / (3 * (1 + α) ^ 2) by field_simp [h1α]; ring] at hdiv
  have hsum_lim : Filter.Tendsto
      (fun x : ℕ ↦ 1 + (1 + 2 * u x) / (2 + u x) +
        2 * (3 + 3 * u x) / ((3 + 2 * u x) * (3 + 2 * u x - (x : ℝ)⁻¹)) +
        6 / ((3 + 3 * u x - (x : ℝ)⁻¹) * (3 + 3 * u x - 2 * (x : ℝ)⁻¹)))
      Filter.atTop (𝓝 (threeStrandBLLLRS α)) := by
    rw [threeStrandBLLLRS_eq_four_terms hα]
    exact ((tendsto_const_nhds.add hlim1).add hlim2).add hlim3
  have hev : ∀ᶠ x : ℕ in Filter.atTop,
      1 + (1 + 2 * u x) / (2 + u x) +
          2 * (3 + 3 * u x) / ((3 + 2 * u x) * (3 + 2 * u x - (x : ℝ)⁻¹)) +
          6 / ((3 + 3 * u x - (x : ℝ)⁻¹) * (3 + 3 * u x - 2 * (x : ℝ)⁻¹)) =
        (TmaxMatrix (gkRepMatrix (β x) (exps x) (y x))).toReal := by
    filter_upwards [Filter.eventually_ge_atTop 1] with x hx1
    rw [toReal_TmaxMatrix_g3Rep (hβ x) (hrc x) hx1 (hy x),
      cast_choose_two_eq (3 * x + 3 * y x - 1)]
    have hm_cast : ((3 * x + 3 * y x - 1 : ℕ) : ℝ) = 3 * (x : ℝ) + 3 * (y x : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := hy x; omega : 1 ≤ 3 * x + 3 * y x)]; push_cast; ring
    rw [hm_cast]
    have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hu_nn : 0 ≤ u x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hxinv : (x : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hx1)
    have h6 : (6 : ℝ) ≤ 3 * x + 3 * y x := by
      exact_mod_cast (by have := hy x; omega : 6 ≤ 3 * x + 3 * y x)
    have h5 : (5 : ℝ) ≤ 3 * x + 2 * y x := by
      exact_mod_cast (by have := hy x; omega : 5 ≤ 3 * x + 2 * y x)
    have hd1 : 2 * (x : ℝ) + y x ≠ 0 := by positivity
    have hd2 : 3 * (x : ℝ) + 2 * y x ≠ 0 := by positivity
    have hd3 : 3 * (x : ℝ) + 2 * y x - 1 ≠ 0 := by linarith
    have hd4 : 3 * (x : ℝ) + 3 * y x - 1 ≠ 0 := by linarith
    have hd5 : (3 * (x : ℝ) + 3 * y x - 1) - 1 ≠ 0 := by linarith
    have hu1 : 2 + u x ≠ 0 := by linarith
    have hu2 : 3 + 2 * u x ≠ 0 := by linarith
    have hu3 : 3 + 2 * u x - (x : ℝ)⁻¹ ≠ 0 := by linarith
    have hu4 : 3 + 3 * u x - (x : ℝ)⁻¹ ≠ 0 := by linarith
    have hu5 : 3 + 3 * u x - 2 * (x : ℝ)⁻¹ ≠ 0 := by linarith
    dsimp only [u]
    field_simp [hx0, hd1, hd2, hd3, hd4, hd5, hu1, hu2, hu3, hu4, hu5]
    ring
  have hmain := hsum_lim.congr' hev
  exact ⟨hmain, threeStrandBLLLRS_eq_lemma5Bound hα ▸ hmain⟩

/-- Lemma 5 and `[BLLLRS25]` (`main.tex:788`): for every `α ≥ 0` and every
sequence `y x ≥ 1` with `y x / x → α`, there exists an explicit recovery-complete family
`gkRepMatrix` over binary extension fields `GaloisField 2 (t x * 3)` whose worst-case expectation
converges to both `threeStrandBLLLRS α` and `threeStrandLemma5Bound α` (with `limsup` at most
`threeStrandLemma5Bound α`). -/
theorem exists_g3Rep_tendsto_lemma5 {α : ℝ} (hα : 0 ≤ α) (y : ℕ → ℕ) (hy : ∀ x, 1 ≤ y x)
    (hy_tendsto : Filter.Tendsto (fun x : ℕ ↦ (y x : ℝ) / x) Filter.atTop (𝓝 α)) :
    ∃ (t : ℕ → ℕ)
      (β : ∀ x : ℕ, (GaloisField 2 (t x * 3))ˣ)
      (exps : ∀ x : ℕ, PairIdx 3 × Fin x → ℕ),
      (∀ x : ℕ, IsRecoveryComplete
        (gkRepMatrix (β x : GaloisField 2 (t x * 3)) (exps x) (y x))) ∧
      (∀ x : ℕ, (gkRepMatrix (β x : GaloisField 2 (t x * 3)) (exps x) (y x)).rank = 3) ∧
      Filter.Tendsto
        (fun x : ℕ ↦ (TmaxMatrix
          (gkRepMatrix (β x : GaloisField 2 (t x * 3)) (exps x) (y x))).toReal)
        Filter.atTop (𝓝 (threeStrandBLLLRS α)) ∧
      Filter.Tendsto
        (fun x : ℕ ↦ (TmaxMatrix
          (gkRepMatrix (β x : GaloisField 2 (t x * 3)) (exps x) (y x))).toReal)
        Filter.atTop (𝓝 (threeStrandLemma5Bound α)) ∧
      Filter.limsup
        (fun x : ℕ ↦ (TmaxMatrix
          (gkRepMatrix (β x : GaloisField 2 (t x * 3)) (exps x) (y x))).toReal)
        Filter.atTop ≤ threeStrandLemma5Bound α := by
  let t : ℕ → ℕ := fun x ↦ max 1 (Nat.clog 2 (x * Nat.choose 3 2 - 1))
  have hex : ∀ x : ℕ, ∃ (β : (GaloisField 2 (t x * 3))ˣ) (exps : PairIdx 3 × Fin x → ℕ),
      IsRecoveryComplete (gkRepMatrix (β : GaloisField 2 (t x * 3)) exps (y x)) :=
    fun x ↦ exists_gkRepMatrix_isRecoveryComplete_clog (k := 3) (x := x) (y := y x)
      (by omega) (hy x)
  choose β exps hrc using hex
  have hlim := tendsto_toReal_TmaxMatrix_g3Rep (F := fun x ↦ GaloisField 2 (t x * 3)) hα hy
    hy_tendsto (fun x ↦ (β x : GaloisField 2 (t x * 3))) (fun x ↦ (β x).ne_zero) exps hrc
  exact ⟨t, β, exps, hrc, fun x ↦ (hrc x).rank_eq, hlim.1, hlim.2, le_of_eq hlim.2.limsup_eq⟩

/-- Numerical check (`main.tex:784`): `threeStrandLemma5Bound 0.834 < 2.645`. -/
theorem threeStrandLemma5Bound_0834_lt : threeStrandLemma5Bound (0.834 : ℝ) < 2.645 := by
  rw [threeStrandLemma5Bound_def]
  norm_num

/-- Numerical check (`main.tex:788`): `threeStrandBLLLRS 0.834 < 2.645`. -/
theorem threeStrandBLLLRS_0834_lt : threeStrandBLLLRS (0.834 : ℝ) < 2.645 := by
  rw [threeStrandBLLLRS_eq_lemma5Bound (by norm_num)]
  exact threeStrandLemma5Bound_0834_lt

/-- Exact equality `2.645 = 0.88166... * 3` (`(881 + 2 / 3) / 1000 * 3`) from Corollary 2
(`main.tex:784`). -/
theorem two_point_six_four_five_eq : (2.645 : ℝ) = ((881 + 2 / 3 : ℝ) / 1000) * 3 := by
  norm_num

/-- Concrete `(x = 1000, y = 834)` certificate: over any field `F`, any recovery-complete
`G_3(1000, 834)` matrix (`β ≠ 0`) has worst-case expectation strictly below `2.645`. -/
theorem toReal_TmaxMatrix_g3Rep_1000_834_lt {F : Type*} [Field F] {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 3 × Fin 1000 → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps 834)) :
    (TmaxMatrix (gkRepMatrix β exps 834)).toReal < 2.645 := by
  rw [toReal_TmaxMatrix_g3Rep hβ hrc (by omega) (by omega)]
  norm_num [Nat.choose_two_right]

/-- `ℝ≥0∞` form of the concrete `(x = 1000, y = 834)` upper bound `TmaxMatrix < 2.645`. -/
theorem TmaxMatrix_g3Rep_1000_834_lt {F : Type*} [Field F] {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 3 × Fin 1000 → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps 834)) :
    TmaxMatrix (gkRepMatrix β exps 834) < ENNReal.ofReal 2.645 := by
  rw [← ENNReal.ofReal_toReal (TmaxMatrix_ne_top_of_rank_eq hrc.rank_eq)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    (toReal_TmaxMatrix_g3Rep_1000_834_lt hβ hrc)

private lemma TAsymp_three_le_of_g3Rep_le {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) {B : ℝ}
    (hval : 1 + (x + 2 * y : ℝ) / (2 * x + y) +
        2 * x * (3 * x + 3 * y : ℝ) / ((3 * x + 2 * y : ℝ) * (3 * x + 2 * y - 1)) +
        3 * (x : ℝ) ^ 2 / (((3 * x + 3 * y - 1).choose 2 : ℕ) : ℝ) ≤ B) :
    TAsymp 3 ≤ ENNReal.ofReal B := by
  refine TAsymp_le_of_forall_exists fun N ↦ ?_
  let t : ℕ := max N (max 1 (Nat.clog 2 (x * Nat.choose 3 2 - 1)))
  have ht1 : 1 ≤ t := le_trans (le_max_left 1 _) (le_max_right N _)
  have hx_cap : x * Nat.choose 3 2 ≤ 2 ^ t + 1 := by
    have hlog := Nat.le_pow_clog (by omega : 1 < 2) (x * Nat.choose 3 2 - 1)
    have hpow : 2 ^ Nat.clog 2 (x * Nat.choose 3 2 - 1) ≤ 2 ^ t :=
      Nat.pow_le_pow_right (by omega : 1 ≤ 2)
        ((le_max_right 1 (Nat.clog 2 (x * Nat.choose 3 2 - 1))).trans
          (le_max_right N (max 1 (Nat.clog 2 (x * Nat.choose 3 2 - 1)))))
    omega
  obtain ⟨β, exps, hrc⟩ :=
    exists_gkRepMatrix_isRecoveryComplete (k := 3) (x := x) (y := y) (by omega) hy ht1 hx_cap
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 (t * 3)
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ (t * 3) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (t * 3) (by omega)
  have hq_ge : N ≤ 2 ^ (t * 3) :=
    (le_max_left N _).trans ((Nat.le_mul_of_pos_right t (by omega)).trans
      (Nat.lt_pow_self (by norm_num : 1 < 2)).le)
  have hTm_le : TmaxMatrix (gkRepMatrix (β : F) exps y) ≤ ENNReal.ofReal B := by
    rw [TmaxMatrix_g3Rep β.ne_zero hrc hx hy]
    exact ENNReal.ofReal_le_ofReal hval
  exact ⟨2 ^ (t * 3), hq_ge, hcard ▸ FiniteField.isPrimePow_card F,
    (Tq_le_TmaxMatrix_of_rank_eq hcard (by omega) hrc.rank_eq).trans hTm_le⟩

/-- Asymptotic upper bound `T(3) ≤ 2.645` (`TAsymp 3 ≤ ENNReal.ofReal 2.645`) obtained from
`G_3(1000, 834)` over binary extension fields `GaloisField 2 (t * 3)`. -/
theorem TAsymp_three_le : TAsymp 3 ≤ ENNReal.ofReal 2.645 :=
  TAsymp_three_le_of_g3Rep_le (x := 1000) (y := 834) (by omega) (by omega)
    (by norm_num [Nat.choose_two_right])

/-- Asymptotic upper bound `T(3) ≤ threeStrandLemma5Bound α` for every `α ≥ 0`. -/
theorem TAsymp_three_le_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    TAsymp 3 ≤ ENNReal.ofReal (threeStrandLemma5Bound α) := by
  have hbound_nn : 0 ≤ threeStrandLemma5Bound α := by
    rw [← threeStrandBLLLRS_eq_lemma5Bound hα, threeStrandBLLLRS_def]
    positivity
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  let y : ℕ → ℕ := fun x ↦ max 1 (Nat.floor (α * x))
  have hy1 : ∀ x, 1 ≤ y x := fun x ↦ le_max_left 1 _
  have hy_tendsto : Filter.Tendsto (fun x : ℕ ↦ (y x : ℝ) / x) Filter.atTop (𝓝 α) := by
    have hlo : ∀ᶠ x : ℕ in Filter.atTop, α - (x : ℝ)⁻¹ ≤ (y x : ℝ) / x := by
      filter_upwards [Filter.eventually_ge_atTop 1] with x hx1
      have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
      have hfl : α * (x : ℝ) - 1 < (Nat.floor (α * (x : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (α * (x : ℝ))]
      have hmax : (Nat.floor (α * (x : ℝ)) : ℝ) ≤ (y x : ℝ) := by
        exact_mod_cast le_max_right 1 (Nat.floor (α * x))
      calc α - (x : ℝ)⁻¹ = (α * (x : ℝ) - 1) / (x : ℝ) := by field_simp [hx_pos.ne']
        _ ≤ (y x : ℝ) / (x : ℝ) := div_le_div_of_nonneg_right (by linarith) hx_pos.le
    have hhi : ∀ᶠ x : ℕ in Filter.atTop, (y x : ℝ) / x ≤ α + (x : ℝ)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with x hx1
      have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
      have hmax : (y x : ℝ) ≤ 1 + (Nat.floor (α * (x : ℝ)) : ℝ) := by
        exact_mod_cast (max_le (by omega) (Nat.le_add_left _ _) : y x ≤ 1 + Nat.floor (α * x))
      have hfl : (Nat.floor (α * (x : ℝ)) : ℝ) ≤ α * (x : ℝ) :=
        Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg x))
      calc (y x : ℝ) / (x : ℝ)
          ≤ (1 + α * (x : ℝ)) / (x : ℝ) := div_le_div_of_nonneg_right (by linarith) hx_pos.le
        _ = α + (x : ℝ)⁻¹ := by field_simp [hx_pos.ne']; ring
    have hinv : Filter.Tendsto (fun x : ℕ ↦ (x : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := α)).sub hinv)
      (by simpa using (tendsto_const_nhds (x := α)).add hinv) hlo hhi
  obtain ⟨t₀, β₀, exps₀, hrc₀, _, _, hlim, _⟩ := exists_g3Rep_tendsto_lemma5 hα y hy1 hy_tendsto
  obtain ⟨x, hx1, hx_lt⟩ := ((Filter.eventually_ge_atTop 1).and
    (hlim.eventually (gt_mem_nhds (by linarith : threeStrandLemma5Bound α <
      threeStrandLemma5Bound α + (ε : ℝ))))).exists
  have hval_lt :
      1 + (x + 2 * y x : ℝ) / (2 * x + y x) +
          2 * x * (3 * x + 3 * y x : ℝ) / ((3 * x + 2 * y x : ℝ) * (3 * x + 2 * y x - 1)) +
          3 * (x : ℝ) ^ 2 / (((3 * x + 3 * y x - 1).choose 2 : ℕ) : ℝ) <
        threeStrandLemma5Bound α + (ε : ℝ) :=
    (toReal_TmaxMatrix_g3Rep (β₀ x).ne_zero (hrc₀ x) hx1 (hy1 x)) ▸ hx_lt
  refine (TAsymp_three_le_of_g3Rep_le hx1 (hy1 x) hval_lt.le).trans_eq ?_
  rw [ENNReal.ofReal_add hbound_nn hε_pos.le, ENNReal.ofReal_coe_nnreal]

/-- Repaired Corollary 2 (general recovery-complete family): for any `y x ≥ 1` with
`y x / x → 0.834`, every recovery-complete family `gkRepMatrix (β x) (exps x) (y x)` satisfies
`TmaxMatrix < 2.645` eventually as `x → ∞`. -/
theorem eventually_toReal_TmaxMatrix_g3Rep_0834_lt {F : ℕ → Type*} [∀ x, Field (F x)]
    {y : ℕ → ℕ} (hy : ∀ x, 1 ≤ y x)
    (hy_tendsto : Filter.Tendsto (fun x : ℕ ↦ (y x : ℝ) / x) Filter.atTop (𝓝 (0.834 : ℝ)))
    (β : ∀ x : ℕ, F x) (hβ : ∀ x, β x ≠ 0)
    (exps : ∀ x : ℕ, PairIdx 3 × Fin x → ℕ)
    (hrc : ∀ x : ℕ, IsRecoveryComplete (gkRepMatrix (β x) (exps x) (y x))) :
    ∀ᶠ x : ℕ in Filter.atTop,
      (TmaxMatrix (gkRepMatrix (β x) (exps x) (y x))).toReal < 2.645 :=
  (tendsto_toReal_TmaxMatrix_g3Rep (by norm_num) hy hy_tendsto β hβ exps hrc).2.eventually
    (gt_mem_nhds threeStrandLemma5Bound_0834_lt)

/-- Repaired Corollary 2 (`main.tex:784`): for any `y x ≥ 1` with `y x / x → 0.834`, there exists
an explicit recovery-complete family `gkRepMatrix` over `GaloisField 2 (t x * 3)` whose
worst-case expectation converges to `threeStrandBLLLRS 0.834 < 2.645` and is strictly below
`2.645` (`ENNReal.ofReal 2.645`) for all sufficiently large `x`. -/
theorem tendsto_g3Rep_0834_lt (y : ℕ → ℕ) (hy : ∀ x, 1 ≤ y x)
    (hy_tendsto : Filter.Tendsto (fun x : ℕ ↦ (y x : ℝ) / x) Filter.atTop (𝓝 (0.834 : ℝ))) :
    ∃ (t : ℕ → ℕ)
      (β : ∀ x : ℕ, (GaloisField 2 (t x * 3))ˣ)
      (exps : ∀ x : ℕ, PairIdx 3 × Fin x → ℕ),
      (∀ x : ℕ, IsRecoveryComplete
        (gkRepMatrix (β x : GaloisField 2 (t x * 3)) (exps x) (y x))) ∧
      Filter.Tendsto
        (fun x : ℕ ↦ (TmaxMatrix
          (gkRepMatrix (β x : GaloisField 2 (t x * 3)) (exps x) (y x))).toReal)
        Filter.atTop (𝓝 (threeStrandBLLLRS 0.834)) ∧
      (∀ᶠ x : ℕ in Filter.atTop,
        (TmaxMatrix
          (gkRepMatrix (β x : GaloisField 2 (t x * 3)) (exps x) (y x))).toReal < 2.645) ∧
      (∀ᶠ x : ℕ in Filter.atTop,
        TmaxMatrix
          (gkRepMatrix (β x : GaloisField 2 (t x * 3)) (exps x) (y x)) < ENNReal.ofReal 2.645) := by
  obtain ⟨t, β, exps, hrc, _, hlim1, hlim2, _⟩ :=
    exists_g3Rep_tendsto_lemma5 (by norm_num : (0 : ℝ) ≤ 0.834) y hy hy_tendsto
  have hev_real : ∀ᶠ x : ℕ in Filter.atTop,
      (TmaxMatrix
        (gkRepMatrix (β x : GaloisField 2 (t x * 3)) (exps x) (y x))).toReal < 2.645 :=
    hlim2.eventually (gt_mem_nhds threeStrandLemma5Bound_0834_lt)
  have hev_enn : ∀ᶠ x : ℕ in Filter.atTop,
      TmaxMatrix (gkRepMatrix (β x : GaloisField 2 (t x * 3)) (exps x) (y x)) <
        ENNReal.ofReal 2.645 := by
    filter_upwards [hev_real] with x hx
    rw [← ENNReal.ofReal_toReal (TmaxMatrix_ne_top_of_rank_eq (hrc x).rank_eq)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hx
  exact ⟨t, β, exps, hrc, hlim1, hev_real, hev_enn⟩

end Papers.arxiv_2501_12274
