module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuga Kanaya, Kenjiro Takazawa, "On the
   Equivalence of the Graph-Structural and Optimization-Based Characterizations of Popular
   Matchings", arXiv:2508.00349 (v1), https://arxiv.org/abs/2508.00349. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00349.IncompleteLists

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual Potential Construction and Sufficiency for SMI Popular Matchings

Formalizes Subsection 5.1 (`main.tex:1502–1763`) of Yuga Kanaya and Kenjiro Takazawa, *On the
Equivalence of the Graph-Structural and Optimization-Based Characterizations of Popular Matchings*
(`arXiv:2508.00349v2`), under standard Lean axioms and without appealing to popularity:

1. **Alternating paths with `(+, +)` edges (`IsPlusPlusAltPath`, `CloserToU`, `CloserToV`,
   `uEven`, `uOdd`, `vEven`, `vOdd`)**: Family `𝒫` of `M`-alternating paths in `G_M^+` containing
   a `(+, +)` edge, vertex partition along `P ∈ 𝒫` by proximity to `u_P` vs. `v_P`, and exact
   subpath characterizations.
2. **Disjointness (`lem_disjoint`)**: Proof via walk shortcutting and `GraphChar` that
   `uOdd ∩ uEven = ∅` and `vOdd ∩ vEven = ∅`.
3. **Explicit `{0, 1, 2}` dual solution (`dualStarU`, `dualStarV`, `lem_dual_smi`)**: Feasibility
   of `y^* ∈ {0, 1, 2}^{U ∪ V}` for the general bipartite matching dual LP on `(G, w_M)` and
   objective identity `∑ y^* = 2 |M|`.
4. **Main implication & corollaries (`graphChar_imp_optChar`, `cor_wcover_smi`, `cor_smi`)**:
   Direct proof that `GraphChar M → OptChar M`, optimality of `y^*` as a minimum `w_M`-vertex
   cover, and existence of a `{0, 1, 2}`-optimal dual solution.

## Main declarations

- `Papers.arxiv_2508_00349.StableMatchingIncomplete.IsPlusPlusAltPath`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.CloserToU`,
  `Papers.arxiv_2508_00349.StableMatchingIncomplete.CloserToV`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.uEven`,
  `Papers.arxiv_2508_00349.StableMatchingIncomplete.uOdd`,
  `Papers.arxiv_2508_00349.StableMatchingIncomplete.vEven`,
  `Papers.arxiv_2508_00349.StableMatchingIncomplete.vOdd`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.lem_disjoint`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.dualStarU`,
  `Papers.arxiv_2508_00349.StableMatchingIncomplete.dualStarV`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.lem_dual_smi`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.graphChar_imp_optChar`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.cor_wcover_smi`
- `Papers.arxiv_2508_00349.StableMatchingIncomplete.cor_smi`

## Source correspondence

- Subsection 5.1 (`main.tex:1523–1549`): `IsPlusPlusAltPath`, `CloserToU`, `CloserToV`, `uEven`,
  `uOdd`, `vEven`, `vOdd`
- `\label{LEMdisjoint}` (`main.tex:1551–1578`): `lem_disjoint`
- `\eqref{EQySMI1}`–`\eqref{EQySMI2}` (`main.tex:1580–1603`): `dualStarU`, `dualStarV`
- Subsection 5.1 dual feasibility lemma (`main.tex:1605–1732`): `lem_dual_smi`
- Subsection 5.1 sufficiency (`main.tex:1505–1521, 1731`): `graphChar_imp_optChar`
- `\label{CORwcoverSMI}` (`main.tex:1737–1743`): `cor_wcover_smi`
- `\label{CORSMI}` (`main.tex:1759–1762`): `cor_smi`

## Formalization Notes

None.
-/

public section

open SimpleGraph Optimization

namespace Papers.arxiv_2508_00349
namespace StableMatchingIncomplete

/-! ### 1. Alternating Paths with `(+, +)` Edges and Proximity Partition -/

section WalkHelpers

private lemma edges_getElem_eq {W : Type*} {H : SimpleGraph W} {x y : W} (p : H.Walk x y)
    {i : ℕ} (hi : i < p.length) :
    p.edges[i]'(by rwa [Walk.length_edges]) = s(p.getVert i, p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons hab q ih =>
    cases i with
    | zero => simp
    | succ k =>
      simpa [Walk.edges_cons, Walk.getVert_cons_succ] using ih (by simpa using hi)

private lemma getVert_edge_mem_edgeSet {W : Type*} {H : SimpleGraph W} {x y : W}
    (p : H.Walk x y) {i : ℕ} (hi : i < p.length) :
    s(p.getVert i, p.getVert (i + 1)) ∈ p.edgeSet := by
  rw [Walk.mem_edgeSet, ← edges_getElem_eq p hi]; exact List.getElem_mem _

private lemma mem_edgeSet_exists_append {W : Type*} {H : SimpleGraph W} {x y a b : W}
    {p : H.Walk x y} (hs : s(a, b) ∈ p.edgeSet) :
    (∃ (hab : H.Adj a b) (pL : H.Walk x a) (pR : H.Walk b y),
      p = pL.append (Walk.cons hab pR)) ∨
    (∃ (hba : H.Adj b a) (pL : H.Walk x b) (pR : H.Walk a y),
      p = pL.append (Walk.cons hba pR)) := by
  rw [Walk.mem_edgeSet] at hs
  induction p with
  | nil => simp at hs
  | @cons u v y huv q ih =>
    rcases List.mem_cons.mp hs with hhead | htail
    · rcases Sym2.eq_iff.mp hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨huv, Walk.nil, q, rfl⟩
      · exact Or.inr ⟨huv, Walk.nil, q, rfl⟩
    · rcases ih htail with ⟨hab, pL, pR, rfl⟩ | ⟨hba, pL, pR, rfl⟩
      · exact Or.inl ⟨hab, Walk.cons huv pL, pR, (Walk.cons_append huv pL _).symm⟩
      · exact Or.inr ⟨hba, Walk.cons huv pL, pR, (Walk.cons_append huv pL _).symm⟩

private lemma isCycle_of_support_tail_nodup {W : Type*} {H : SimpleGraph W} {x : W}
    {c : H.Walk x x} (hlen : 3 ≤ c.length) (hnodup : c.support.tail.Nodup) : c.IsCycle := by
  cases c with
  | nil => simp at hlen
  | @cons _ y _ hxy p =>
    have hp : p.IsPath := Walk.IsPath.mk' (by simpa [Walk.support_cons] using hnodup)
    rw [Walk.cons_isCycle_iff]
    refine ⟨hp, fun hmem ↦ ?_⟩
    have hp_len : 2 ≤ p.length := by simpa using hlen
    have hinj : ∀ {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length),
        p.getVert i = p.getVert j → i = j := fun hi hj heq ↦
      (List.Nodup.getElem_inj_iff hp.support_nodup).mp <| by
        rwa [← Walk.getVert_eq_support_getElem p hi, ← Walk.getVert_eq_support_getElem p hj]
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    rw [Walk.length_edges] at hi
    rcases Sym2.eq_iff.mp ((edges_getElem_eq p hi).symm.trans hget) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := hinj (by omega) le_rfl (h1.trans (Walk.getVert_length p).symm); omega
    · have := hinj (by omega) (Nat.zero_le _) (h1.trans (Walk.getVert_zero p).symm)
      have := hinj (by omega) le_rfl (h2.trans (Walk.getVert_length p).symm); omega

/-- `q` is a contiguous subwalk of `p` (allowing traversal in either direction along `p`). -/
def IsSubwalk {W : Type*} {H : SimpleGraph W} {a b x y : W}
    (q : H.Walk a b) (p : H.Walk x y) : Prop :=
  (∃ (p₁ : H.Walk x a) (p₂ : H.Walk b y), p = p₁.append (q.append p₂)) ∨
    ∃ (p₁ : H.Walk x b) (p₂ : H.Walk a y), p = p₁.append (q.reverse.append p₂)

@[simp, grind =] lemma isSubwalk_iff {W : Type*} {H : SimpleGraph W} {a b x y : W}
    {q : H.Walk a b} {p : H.Walk x y} : IsSubwalk q p ↔
      (∃ (p₁ : H.Walk x a) (p₂ : H.Walk b y), p = p₁.append (q.append p₂)) ∨
        ∃ (p₁ : H.Walk x b) (p₂ : H.Walk a y), p = p₁.append (q.reverse.append p₂) := Iff.rfl

lemma IsSubwalk.reverse_left {W : Type*} {H : SimpleGraph W} {a b x y : W}
    {q : H.Walk a b} {p : H.Walk x y} (h : IsSubwalk q p) : IsSubwalk q.reverse p := by
  rcases h with ⟨p₁, p₂, rfl⟩ | ⟨p₁, p₂, rfl⟩
  · exact Or.inr ⟨p₁, p₂, by simp⟩
  · exact Or.inl ⟨p₁, p₂, rfl⟩

lemma IsSubwalk.reverse_right {W : Type*} {H : SimpleGraph W} {a b x y : W}
    {q : H.Walk a b} {p : H.Walk x y} (h : IsSubwalk q p) : IsSubwalk q p.reverse := by
  rcases h with ⟨p₁, p₂, rfl⟩ | ⟨p₁, p₂, rfl⟩
  · exact Or.inr ⟨p₂.reverse, p₁.reverse, by simp [Walk.append_assoc]⟩
  · exact Or.inl ⟨p₂.reverse, p₁.reverse, by simp [Walk.append_assoc]⟩

lemma IsSubwalk.support_subset {W : Type*} {H : SimpleGraph W} {a b x y : W}
    {q : H.Walk a b} {p : H.Walk x y} (h : IsSubwalk q p) {z : W} (hz : z ∈ q.support) :
    z ∈ p.support := by
  rcases h with ⟨p₁, p₂, rfl⟩ | ⟨p₁, p₂, rfl⟩ <;>
    simp [Walk.mem_support_append_iff, Walk.support_reverse, hz]

lemma IsSubwalk.edgeSet_subset {W : Type*} {H : SimpleGraph W} {a b x y : W}
    {q : H.Walk a b} {p : H.Walk x y} (h : IsSubwalk q p) : q.edgeSet ⊆ p.edgeSet := by
  intro s hs
  rcases h with ⟨p₁, p₂, rfl⟩ | ⟨p₁, p₂, rfl⟩ <;>
    simp [Walk.edgeSet_append, Walk.edgeSet_reverse, hs]

lemma IsSubwalk.isPath {W : Type*} {H : SimpleGraph W} {a b x y : W}
    {q : H.Walk a b} {p : H.Walk x y} (h : IsSubwalk q p) (hp : p.IsPath) : q.IsPath := by
  rcases h with ⟨p₁, p₂, rfl⟩ | ⟨p₁, p₂, rfl⟩
  · exact hp.of_append_right.of_append_left
  · exact Walk.reverse_reverse q ▸ hp.of_append_right.of_append_left.reverse

private lemma isAlternatingWalk_of_append_left {W : Type*} {H : SimpleGraph W} (M : H.Subgraph)
    {a b c : W} {p₁ : H.Walk a b} {p₂ : H.Walk b c} (h : M.IsAlternatingWalk (p₁.append p₂)) :
    M.IsAlternatingWalk p₁ := by
  rw [Subgraph.isAlternatingWalk_iff] at h ⊢
  intro i hi
  have hstep := h i (by rw [Walk.length_append]; omega)
  rw [Walk.getVert_append, Walk.getVert_append, Walk.getVert_append'] at hstep
  simpa only [show i < p₁.length by omega, show i + 1 < p₁.length by omega,
    show i + 2 ≤ p₁.length by omega, ↓reduceIte] using hstep

private lemma isAlternatingWalk_of_append_right {W : Type*} {H : SimpleGraph W} (M : H.Subgraph)
    {a b c : W} {p₁ : H.Walk a b} {p₂ : H.Walk b c} (h : M.IsAlternatingWalk (p₁.append p₂)) :
    M.IsAlternatingWalk p₂ :=
  Walk.reverse_reverse p₂ ▸
    (isAlternatingWalk_of_append_left M (Walk.reverse_append p₁ p₂ ▸ h.reverse)).reverse

lemma IsSubwalk.isAlternatingWalk {W : Type*} {H : SimpleGraph W} {M : H.Subgraph} {a b x y : W}
    {q : H.Walk a b} {p : H.Walk x y} (h : IsSubwalk q p) (hp : M.IsAlternatingWalk p) :
    M.IsAlternatingWalk q := by
  rcases h with ⟨p₁, p₂, rfl⟩ | ⟨p₁, p₂, rfl⟩
  · exact isAlternatingWalk_of_append_left M (isAlternatingWalk_of_append_right M hp)
  · exact Walk.reverse_reverse q ▸ (isAlternatingWalk_of_append_left M
      (isAlternatingWalk_of_append_right M hp)).reverse

end WalkHelpers

section Partition
variable {U V : Type*} (I : StableMatchingIncomplete U V)

/-- Membership of a walk `p` in the family `𝒫` of simple `M`-alternating paths in `G_M^+`
containing at least one `(+, +)` edge. -/
def IsPlusPlusAltPath (M : I.G.Subgraph) {x y : U ⊕ V}
    (p : (I.reducedGraph M).Walk x y) : Prop :=
  p.IsPath ∧ (I.liftMatching M).IsAlternatingWalk p ∧ ∃ s ∈ p.edgeSet, I.IsPlusPlusSym2 M s

@[simp, grind =] lemma isPlusPlusAltPath_iff {M : I.G.Subgraph} {x y : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} : I.IsPlusPlusAltPath M p ↔
      p.IsPath ∧ (I.liftMatching M).IsAlternatingWalk p ∧
        ∃ s ∈ p.edgeSet, I.IsPlusPlusSym2 M s := Iff.rfl

lemma IsPlusPlusAltPath.reverse {M : I.G.Subgraph} {x y : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} (hp : I.IsPlusPlusAltPath M p) :
    I.IsPlusPlusAltPath M p.reverse := by
  rcases I.isPlusPlusAltPath_iff.mp hp with ⟨hpath, halt, s, hs, hpp⟩
  exact I.isPlusPlusAltPath_iff.mpr
    ⟨hpath.reverse, halt.reverse, s, by rwa [Walk.edgeSet_reverse], hpp⟩

/-- Under `I.GraphChar M`, every path `p` in `𝒫` contains a unique `(+, +)` edge
`e = (u_P, v_P)`. -/
theorem IsPlusPlusAltPath.existsUnique_plusPlusEdge {M : I.G.Subgraph} (hG : I.GraphChar M)
    {x y : U ⊕ V} {p : (I.reducedGraph M).Walk x y} (hp : I.IsPlusPlusAltPath M p) :
    ∃! e : BipartiteEdge I.G, s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet ∧ I.IsPlusPlusEdge M e := by
  rcases I.isPlusPlusAltPath_iff.mp hp with ⟨hpath, halt, s₀, hs₀, hpp₀⟩
  rcases I.isPlusPlusSym2_iff.mp hpp₀ with ⟨e₀, rfl, he₀⟩
  refine ⟨e₀, ⟨hs₀, he₀⟩, fun e₁ ⟨hs₁, he₁⟩ ↦ ?_⟩
  have hsym := (I.graphChar_iff.mp hG).2.2.2 x y p hpath halt
    s(.inl e₁.1.1, .inr e₁.1.2) hs₁ s(.inl e₀.1.1, .inr e₀.1.2) hs₀
    (I.isPlusPlusSym2_iff.mpr ⟨e₁, rfl, he₁⟩) (I.isPlusPlusSym2_iff.mpr ⟨e₀, rfl, he₀⟩)
  rcases Sym2.eq_iff.mp hsym with ⟨hu, hv⟩ | ⟨hfalse, _⟩
  · exact Subtype.ext (Prod.ext (Sum.inl.inj hu) (Sum.inr.inj hv))
  · cases hfalse

/-- On a walk `p` in `G_M^+` and an edge `e = (u_P, v_P)`, a vertex `z` is closer to `u_P` than
to `v_P` if some subwalk of `p` connecting `z` and `u_P` does not visit `v_P`. -/
def CloserToU (M : I.G.Subgraph) (e : BipartiteEdge I.G) {x y : U ⊕ V}
    (p : (I.reducedGraph M).Walk x y) (z : U ⊕ V) : Prop :=
  ∃ q : (I.reducedGraph M).Walk z (.inl e.1.1), IsSubwalk q p ∧ Sum.inr e.1.2 ∉ q.support

/-- On a walk `p` in `G_M^+` and an edge `e = (u_P, v_P)`, a vertex `z` on `p` is closer to `v_P`
than to `u_P` if `z` lies on `p` and is not closer to `u_P` than to `v_P`. -/
def CloserToV (M : I.G.Subgraph) (e : BipartiteEdge I.G) {x y : U ⊕ V}
    (p : (I.reducedGraph M).Walk x y) (z : U ⊕ V) : Prop :=
  z ∈ p.support ∧ ¬ I.CloserToU M e p z

@[simp, grind =] lemma closerToU_iff {M : I.G.Subgraph} {e : BipartiteEdge I.G} {x y : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} {z : U ⊕ V} : I.CloserToU M e p z ↔
      ∃ q : (I.reducedGraph M).Walk z (.inl e.1.1),
        IsSubwalk q p ∧ Sum.inr e.1.2 ∉ q.support := Iff.rfl

@[simp, grind =] lemma closerToV_iff {M : I.G.Subgraph} {e : BipartiteEdge I.G} {x y : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} {z : U ⊕ V} :
    I.CloserToV M e p z ↔ z ∈ p.support ∧ ¬ I.CloserToU M e p z := Iff.rfl

lemma CloserToU.mem_support {M : I.G.Subgraph} {e : BipartiteEdge I.G} {x y : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} {z : U ⊕ V} (hz : I.CloserToU M e p z) : z ∈ p.support :=
  let ⟨q, hsub, _⟩ := I.closerToU_iff.mp hz; hsub.support_subset (Walk.start_mem_support q)

lemma CloserToU.reverse {M : I.G.Subgraph} {e : BipartiteEdge I.G} {x y : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} {z : U ⊕ V} (hz : I.CloserToU M e p z) :
    I.CloserToU M e p.reverse z :=
  let ⟨q, hsub, hnot⟩ := I.closerToU_iff.mp hz; I.closerToU_iff.mpr ⟨q, hsub.reverse_right, hnot⟩

lemma CloserToV.reverse {M : I.G.Subgraph} {e : BipartiteEdge I.G} {x y : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} {z : U ⊕ V} (hz : I.CloserToV M e p z) :
    I.CloserToV M e p.reverse z := by
  rcases I.closerToV_iff.mp hz with ⟨hmem, hnot⟩
  exact I.closerToV_iff.mpr ⟨Walk.support_reverse p ▸ List.mem_reverse.mpr hmem,
    fun h ↦ hnot (Walk.reverse_reverse p ▸ h.reverse)⟩

private lemma bridge_walk_stays_right {W : Type*} {H : SimpleGraph W} {x y a b : W}
    {pL : H.Walk x a} {hab : H.Adj a b} {pR : H.Walk b y}
    (hp : (pL.append (Walk.cons hab pR)).IsPath) {z w : W} (q : H.Walk z w)
    (hsub : q.edgeSet ⊆ (pL.append (Walk.cons hab pR)).edgeSet)
    (ha : a ∉ q.support) (hz : z ∈ pR.support) : w ∈ pR.support := by
  have hsup_eq : (pL.append (Walk.cons hab pR)).support = pL.support ++ pR.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have hdisj := (List.nodup_append.mp (hsup_eq ▸ hp.support_nodup)).2.2
  induction q with
  | nil => exact hz
  | @cons u v w huv q' ih =>
    have hau : u ≠ a := fun heq ↦ ha (heq ▸ Walk.start_mem_support _)
    have hav : v ≠ a := fun heq ↦ ha (Walk.support_cons huv q' ▸
      List.mem_cons_of_mem u (heq ▸ Walk.start_mem_support q'))
    have hedges : s(u, v) ∈ (pL.append (Walk.cons hab pR)).edges :=
      Walk.mem_edgeSet.mp (hsub (Walk.mem_edgeSet.mpr (by simp)))
    rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at hedges
    have hv : v ∈ pR.support := by
      rcases hedges with hL | heq | hR
      · exact absurd rfl (hdisj u (Walk.fst_mem_support_of_mem_edges pL hL) u hz)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact absurd rfl hau
        · exact absurd rfl hav
      · exact Walk.snd_mem_support_of_mem_edges pR hR
    exact ih (fun s hs ↦ hsub (Walk.mem_edgeSet.mpr (List.mem_cons_of_mem _
      (Walk.mem_edgeSet.mp hs)))) (fun hmem ↦ ha (List.mem_cons_of_mem _ hmem)) hv

/-- Left vertices closer to `u_P` than to `v_P` on some `P ∈ 𝒫`. -/
def uEven (M : I.G.Subgraph) : Set U :=
  {u : U | ∃ (x y : U ⊕ V) (p : (I.reducedGraph M).Walk x y) (e : BipartiteEdge I.G),
    I.IsPlusPlusAltPath M p ∧ s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet ∧
      I.IsPlusPlusEdge M e ∧ I.CloserToU M e p (.inl u)}

/-- Left vertices closer to `v_P` than to `u_P` on some `P ∈ 𝒫`. -/
def uOdd (M : I.G.Subgraph) : Set U :=
  {u : U | ∃ (x y : U ⊕ V) (p : (I.reducedGraph M).Walk x y) (e : BipartiteEdge I.G),
    I.IsPlusPlusAltPath M p ∧ s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet ∧
      I.IsPlusPlusEdge M e ∧ I.CloserToV M e p (.inl u)}

/-- Right vertices closer to `v_P` than to `u_P` on some `P ∈ 𝒫`. -/
def vEven (M : I.G.Subgraph) : Set V :=
  {v : V | ∃ (x y : U ⊕ V) (p : (I.reducedGraph M).Walk x y) (e : BipartiteEdge I.G),
    I.IsPlusPlusAltPath M p ∧ s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet ∧
      I.IsPlusPlusEdge M e ∧ I.CloserToV M e p (.inr v)}

/-- Right vertices closer to `u_P` than to `v_P` on some `P ∈ 𝒫`. -/
def vOdd (M : I.G.Subgraph) : Set V :=
  {v : V | ∃ (x y : U ⊕ V) (p : (I.reducedGraph M).Walk x y) (e : BipartiteEdge I.G),
    I.IsPlusPlusAltPath M p ∧ s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet ∧
      I.IsPlusPlusEdge M e ∧ I.CloserToU M e p (.inr v)}

@[simp, grind =] lemma mem_uEven_iff {M : I.G.Subgraph} {u : U} : u ∈ I.uEven M ↔
    ∃ (x y : U ⊕ V) (p : (I.reducedGraph M).Walk x y) (e : BipartiteEdge I.G),
      I.IsPlusPlusAltPath M p ∧ s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet ∧
        I.IsPlusPlusEdge M e ∧ I.CloserToU M e p (.inl u) := Iff.rfl

@[simp, grind =] lemma mem_uOdd_iff {M : I.G.Subgraph} {u : U} : u ∈ I.uOdd M ↔
    ∃ (x y : U ⊕ V) (p : (I.reducedGraph M).Walk x y) (e : BipartiteEdge I.G),
      I.IsPlusPlusAltPath M p ∧ s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet ∧
        I.IsPlusPlusEdge M e ∧ I.CloserToV M e p (.inl u) := Iff.rfl

@[simp, grind =] lemma mem_vEven_iff {M : I.G.Subgraph} {v : V} : v ∈ I.vEven M ↔
    ∃ (x y : U ⊕ V) (p : (I.reducedGraph M).Walk x y) (e : BipartiteEdge I.G),
      I.IsPlusPlusAltPath M p ∧ s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet ∧
        I.IsPlusPlusEdge M e ∧ I.CloserToV M e p (.inr v) := Iff.rfl

@[simp, grind =] lemma mem_vOdd_iff {M : I.G.Subgraph} {v : V} : v ∈ I.vOdd M ↔
    ∃ (x y : U ⊕ V) (p : (I.reducedGraph M).Walk x y) (e : BipartiteEdge I.G),
      I.IsPlusPlusAltPath M p ∧ s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet ∧
        I.IsPlusPlusEdge M e ∧ I.CloserToU M e p (.inr v) := Iff.rfl

end Partition

/-! ### 2. Directed `U`-to-`M` Alternating Walks and Disjointness (`lem_disjoint`) -/

section Disjointness
variable {U V : Type*} (I : StableMatchingIncomplete U V)

private def isLeftVert : U ⊕ V → Prop | .inl _ => True | .inr _ => False
@[simp] private lemma isLeftVert_inl (u : U) : isLeftVert (.inl u : U ⊕ V) := trivial
@[simp] private lemma not_isLeftVert_inr (v : V) : ¬ isLeftVert (.inr v : U ⊕ V) := id

private lemma reducedGraph_isLeftVert_iff {M : I.G.Subgraph} {x y : U ⊕ V}
    (h : (I.reducedGraph M).Adj x y) : isLeftVert x ↔ ¬ isLeftVert y := by
  rcases x with u | v <;> rcases y with u' | v' <;> simp_all [isLeftVert]

/-- A walk in `G_M^+` is `U`-to-`M` oriented if every directed step `x → z` belongs to `M`
precisely when `x ∈ U`. -/
private def IsUMWalk (M : I.G.Subgraph) : ∀ {x y : U ⊕ V}, (I.reducedGraph M).Walk x y → Prop
  | _, _, .nil => True
  | _, _, @Walk.cons _ _ x z _ _ q => (M.Adj x z ↔ isLeftVert x) ∧ IsUMWalk M q

@[simp] private lemma isUMWalk_nil (M : I.G.Subgraph) (x : U ⊕ V) :
    I.IsUMWalk M (.nil : (I.reducedGraph M).Walk x x) := trivial

@[simp] private lemma isUMWalk_cons {M : I.G.Subgraph} {x z y : U ⊕ V}
    (hxz : (I.reducedGraph M).Adj x z) (q : (I.reducedGraph M).Walk z y) :
    I.IsUMWalk M (Walk.cons hxz q) ↔ (M.Adj x z ↔ isLeftVert x) ∧ I.IsUMWalk M q := Iff.rfl

@[simp] private lemma isUMWalk_append {M : I.G.Subgraph} {x y z : U ⊕ V}
    (p₁ : (I.reducedGraph M).Walk x y) (p₂ : (I.reducedGraph M).Walk y z) :
    I.IsUMWalk M (p₁.append p₂) ↔ I.IsUMWalk M p₁ ∧ I.IsUMWalk M p₂ := by
  induction p₁ <;> simp [*, and_assoc]

private lemma isAlternatingWalk_of_isUMWalk {M : I.G.Subgraph} {x y : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} (hp : I.IsUMWalk M p) :
    (I.liftMatching M).IsAlternatingWalk p := by
  rw [Subgraph.isAlternatingWalk_iff]
  induction p with
  | nil => simp
  | @cons x z y hxz q ih =>
    rcases hp with ⟨h1, hq⟩
    rintro (_ | k) hi
    · cases q with
      | nil => simp at hi
      | @cons z w y hzw q' =>
        have hbip := I.reducedGraph_isLeftVert_iff hxz
        have h2 := hq.1
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ, I.liftMatching_adj_iff]; tauto
    · simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hi
      simpa only [Walk.getVert_cons_succ] using ih hq k hi

private lemma adj_getVert_iff_of_isUMWalk {M : I.G.Subgraph} {x y : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} (hp : I.IsUMWalk M p) {i : ℕ} (hi : i < p.length) :
    M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ isLeftVert (p.getVert i) := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons x z y hxz q ih =>
    cases i with
    | zero => simpa using hp.1
    | succ k => simpa only [Walk.getVert_cons_succ] using ih hp.2 (by simpa using hi)

private lemma isUMWalk_or_reverse {M : I.G.Subgraph} {x y : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} (halt : (I.liftMatching M).IsAlternatingWalk p) :
    I.IsUMWalk M p ∨ I.IsUMWalk M p.reverse := by
  induction p with
  | nil => exact Or.inl trivial
  | @cons x z y hxz q ih =>
    have hq_alt := isAlternatingWalk_of_append_right (I.liftMatching M)
      (p₁ := Walk.cons hxz .nil) (p₂ := q) (by simpa using halt)
    have hbip := I.reducedGraph_isLeftVert_iff hxz
    cases q with
    | nil =>
      by_cases h : M.Adj x z ↔ isLeftVert x
      · exact Or.inl ⟨h, trivial⟩
      · have hsymm := M.adj_comm z x
        simp only [Walk.reverse_cons, Walk.reverse_nil, Walk.nil_append, isUMWalk_cons,
          isUMWalk_nil, and_true]
        exact Or.inr (by tauto)
    | @cons z w y hzw q' =>
      have h0 : M.Adj x z ↔ ¬ M.Adj z w := by
        simpa [I.liftMatching_adj_iff] using Subgraph.isAlternatingWalk_iff.mp halt 0 (by simp)
      rcases ih hq_alt with hq_um | hq_rev
      · exact Or.inl ⟨by have := hq_um.1; tauto, hq_um⟩
      · have hzw_bip := I.reducedGraph_isLeftVert_iff hzw
        have hwz_um : M.Adj w z ↔ isLeftVert w := by
          rw [Walk.reverse_cons, isUMWalk_append, isUMWalk_cons] at hq_rev; exact hq_rev.2.1
        have hsymm_zw := M.adj_comm w z; have hsymm_xz := M.adj_comm z x
        rw [Walk.reverse_cons, isUMWalk_append, isUMWalk_cons]
        exact Or.inr ⟨hq_rev, ⟨by tauto, trivial⟩⟩

private lemma not_m_adj_of_isPlusPlusEdge {M : I.G.Subgraph} {e : BipartiteEdge I.G}
    (he : I.IsPlusPlusEdge M e) : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ by
  have h0 := I.alphaLabel_of_adj hm; rw [(I.isPlusPlusEdge_iff.mp he).1] at h0; cases h0

private lemma reducedGraph_adj_of_isPlusPlusEdge {M : I.G.Subgraph} {e : BipartiteEdge I.G}
    (he : I.IsPlusPlusEdge M e) : (I.reducedGraph M).Adj (.inr e.1.2) (.inl e.1.1) :=
  I.reducedGraph_adj_inr_inl_iff.mpr ⟨e.2, fun ⟨hα, _⟩ ↦ by
    rw [(I.isPlusPlusEdge_iff.mp he).1] at hα; cases hα⟩

private lemma closerToU_oriented_iff {M : I.G.Subgraph} {e : BipartiteEdge I.G} {x y : U ⊕ V}
    {pL : (I.reducedGraph M).Walk x (.inr e.1.2)}
    {heb : (I.reducedGraph M).Adj (.inr e.1.2) (.inl e.1.1)}
    {pR : (I.reducedGraph M).Walk (.inl e.1.1) y}
    (hp : (pL.append (Walk.cons heb pR)).IsPath) {z : U ⊕ V} :
    I.CloserToU M e (pL.append (Walk.cons heb pR)) z ↔ z ∈ pR.support := by
  have hsup_eq : (pL.append (Walk.cons heb pR)).support = pL.support ++ pR.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have hdisj := (List.nodup_append.mp (hsup_eq ▸ hp.support_nodup)).2.2
  refine ⟨fun hz ↦ ?_, fun hzR ↦ ?_⟩
  · obtain ⟨q, hsub, hnot⟩ := I.closerToU_iff.mp hz
    exact bridge_walk_stays_right hp q.reverse (Walk.edgeSet_reverse q ▸ hsub.edgeSet_subset)
      (fun hmem ↦ hnot (List.mem_reverse.mp (Walk.support_reverse q ▸ hmem)))
      (Walk.start_mem_support pR)
  · obtain ⟨r₁, r₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hzR
    refine I.closerToU_iff.mpr ⟨r₁.reverse,
      Or.inr ⟨pL.append (Walk.cons heb .nil), r₂, by simp [← Walk.append_assoc]⟩, fun hmem ↦ ?_⟩
    exact hdisj _ (Walk.end_mem_support pL) _ ((Walk.mem_support_append_iff _ _).mpr
      (Or.inl (List.mem_reverse.mp (Walk.support_reverse r₁ ▸ hmem)))) rfl

private lemma closerToV_oriented_iff {M : I.G.Subgraph} {e : BipartiteEdge I.G} {x y : U ⊕ V}
    {pL : (I.reducedGraph M).Walk x (.inr e.1.2)}
    {heb : (I.reducedGraph M).Adj (.inr e.1.2) (.inl e.1.1)}
    {pR : (I.reducedGraph M).Walk (.inl e.1.1) y}
    (hp : (pL.append (Walk.cons heb pR)).IsPath) {z : U ⊕ V} :
    I.CloserToV M e (pL.append (Walk.cons heb pR)) z ↔ z ∈ pL.support := by
  have hsup_eq : (pL.append (Walk.cons heb pR)).support = pL.support ++ pR.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have hdisj := (List.nodup_append.mp (hsup_eq ▸ hp.support_nodup)).2.2
  rw [I.closerToV_iff, I.closerToU_oriented_iff hp]
  exact ⟨fun ⟨hmem, hnotR⟩ ↦ (List.mem_append.mp (hsup_eq ▸ hmem)).resolve_right hnotR,
    fun hzL ↦ ⟨hsup_eq.symm ▸ List.mem_append_left _ hzL, fun hzR ↦ hdisj z hzL z hzR rfl⟩⟩

private lemma exists_oriented_decomp {M : I.G.Subgraph} {x y : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} {e : BipartiteEdge I.G}
    (hp : I.IsPlusPlusAltPath M p) (hs : s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet)
    (he : I.IsPlusPlusEdge M e) :
    ∃ (x' y' : U ⊕ V) (pL : (I.reducedGraph M).Walk x' (.inr e.1.2))
      (heb : (I.reducedGraph M).Adj (.inr e.1.2) (.inl e.1.1))
      (pR : (I.reducedGraph M).Walk (.inl e.1.1) y'),
      (pL.append (Walk.cons heb pR)).IsPath ∧ I.IsUMWalk M (pL.append (Walk.cons heb pR)) ∧
      (p.support = (pL.append (Walk.cons heb pR)).support ∨
        p.reverse.support = (pL.append (Walk.cons heb pR)).support) ∧
      (∀ z, I.CloserToU M e p z ↔ z ∈ pR.support) ∧
      (∀ z, I.CloserToV M e p z ↔ z ∈ pL.support) := by
  have hnm := I.not_m_adj_of_isPlusPlusEdge he
  have orient_um : ∀ {a b : U ⊕ V} (pL : (I.reducedGraph M).Walk a (.inr e.1.2))
      (heb : (I.reducedGraph M).Adj (.inr e.1.2) (.inl e.1.1))
      (pR : (I.reducedGraph M).Walk (.inl e.1.1) b),
      (I.liftMatching M).IsAlternatingWalk (pL.append (Walk.cons heb pR)) →
      I.IsUMWalk M (pL.append (Walk.cons heb pR)) := fun pL heb pR halt ↦ by
    rcases I.isUMWalk_or_reverse halt with hum | hrev
    · exact hum
    · rw [Walk.reverse_append, Walk.reverse_cons, isUMWalk_append, isUMWalk_append,
        isUMWalk_cons] at hrev
      exact absurd (hrev.1.2.1.mpr trivial) hnm
  rcases I.isPlusPlusAltPath_iff.mp hp with ⟨hpath, halt, _⟩
  rw [Sym2.eq_swap] at hs
  rcases mem_edgeSet_exists_append hs with ⟨heb, pL, pR, rfl⟩ | ⟨hbe, pL', pR', hpeq⟩
  · exact ⟨x, y, pL, heb, pR, hpath, orient_um pL heb pR halt, Or.inl rfl,
      fun _ ↦ I.closerToU_oriented_iff hpath, fun _ ↦ I.closerToV_oriented_iff hpath⟩
  · have hrev_eq : p.reverse = pR'.reverse.append (Walk.cons hbe.symm pL'.reverse) := by
      rw [hpeq, Walk.reverse_append, Walk.reverse_cons]; simp [← Walk.append_assoc]
    have hpath' := hrev_eq ▸ hpath.reverse
    refine ⟨y, x, pR'.reverse, hbe.symm, pL'.reverse, hpath',
      orient_um _ hbe.symm _ (hrev_eq ▸ halt.reverse), Or.inr (congrArg Walk.support hrev_eq),
      fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [← I.closerToU_oriented_iff hpath', ← hrev_eq]
      exact ⟨CloserToU.reverse I, fun h ↦ Walk.reverse_reverse p ▸ h.reverse⟩
    · rw [← I.closerToV_oriented_iff hpath', ← hrev_eq]
      exact ⟨CloserToV.reverse I, fun h ↦ Walk.reverse_reverse p ▸ h.reverse⟩

private lemma exists_right_witness {M : I.G.Subgraph} {x y z : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} {e : BipartiteEdge I.G}
    (hp : I.IsPlusPlusAltPath M p) (hs : s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet)
    (he : I.IsPlusPlusEdge M e) (hz : I.CloserToU M e p z) :
    ∃ (heb : (I.reducedGraph M).Adj (.inr e.1.2) (.inl e.1.1))
      (q₁ : (I.reducedGraph M).Walk (.inl e.1.1) z),
      (Walk.cons heb q₁).IsPath ∧ I.IsUMWalk M q₁ := by
  obtain ⟨_, _, pL, heb, pR, hp₀, hum₀, _, hU, _⟩ := I.exists_oriented_decomp hp hs he
  obtain ⟨q₁, r₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp ((hU z).mp hz)
  have hsub : IsSubwalk (Walk.cons heb q₁) (pL.append (Walk.cons heb (q₁.append r₂))) :=
    Or.inl ⟨pL, r₂, by simp⟩
  rw [isUMWalk_append, isUMWalk_cons, isUMWalk_append] at hum₀
  exact ⟨heb, q₁, hsub.isPath hp₀, hum₀.2.2.1⟩

private lemma exists_left_witness {M : I.G.Subgraph} {x y z : U ⊕ V}
    {p : (I.reducedGraph M).Walk x y} {e : BipartiteEdge I.G}
    (hp : I.IsPlusPlusAltPath M p) (hs : s(.inl e.1.1, .inr e.1.2) ∈ p.edgeSet)
    (he : I.IsPlusPlusEdge M e) (hz : I.CloserToV M e p z) :
    ∃ (heb : (I.reducedGraph M).Adj (.inr e.1.2) (.inl e.1.1))
      (q₂ : (I.reducedGraph M).Walk z (.inr e.1.2)),
      (q₂.append (Walk.cons heb Walk.nil)).IsPath ∧ I.IsUMWalk M q₂ := by
  obtain ⟨_, _, pL, heb, pR, hp₀, hum₀, _, _, hV⟩ := I.exists_oriented_decomp hp hs he
  obtain ⟨l₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp ((hV z).mp hz)
  have hsub : IsSubwalk (q₂.append (Walk.cons heb .nil))
      ((l₁.append q₂).append (Walk.cons heb pR)) :=
    Or.inl ⟨l₁, pR, by simp [← Walk.append_assoc]⟩
  rw [isUMWalk_append, isUMWalk_append] at hum₀
  exact ⟨heb, q₂, hsub.isPath hp₀, hum₀.1.2⟩

private lemma false_of_isUMWalk_plusPlus {M : I.G.Subgraph} (hG : I.GraphChar M)
    {e : BipartiteEdge I.G} (he : I.IsPlusPlusEdge M e)
    (heb : (I.reducedGraph M).Adj (.inr e.1.2) (.inl e.1.1))
    {r : (I.reducedGraph M).Walk (.inl e.1.1) (.inr e.1.2)}
    (hr_path : r.IsPath) (hr_um : I.IsUMWalk M r) : False := by
  have hnm := I.not_m_adj_of_isPlusPlusEdge he
  have hr_len : 2 ≤ r.length := by
    cases r with
    | @cons _ w _ hadj r' =>
      cases r' with
      | nil => exact absurd (hr_um.1.mpr trivial) hnm
      | cons _ _ => simp
  let c : (I.reducedGraph M).Walk (.inr e.1.2) (.inr e.1.2) := Walk.cons heb r
  have hc_cycle : c.IsCycle := isCycle_of_support_tail_nodup (by simp [c]; omega)
    (by simpa [c, Walk.support_cons] using hr_path.support_nodup)
  have hc_um : I.IsUMWalk M c :=
    ⟨⟨fun hm ↦ absurd hm.symm hnm, fun hf ↦ absurd hf (not_isLeftVert_inr _)⟩, hr_um⟩
  have hlast_lt : r.length - 1 < r.length := by omega
  have hlast_eq : r.getVert (r.length - 1 + 1) = .inr e.1.2 := by
    rw [show r.length - 1 + 1 = r.length by omega, Walk.getVert_length]
  have hlast_mem : s(r.getVert (r.length - 1), .inr e.1.2) ∈ r.edges := by
    have hmem0 := getVert_edge_mem_edgeSet r hlast_lt
    rwa [hlast_eq, Walk.mem_edgeSet] at hmem0
  have hlast_left : isLeftVert (r.getVert (r.length - 1)) :=
    (I.reducedGraph_isLeftVert_iff (r.adj_of_mem_edges hlast_mem)).mpr (not_isLeftVert_inr _)
  have hlast_m : M.Adj (r.getVert (r.length - 1)) (.inr e.1.2) := by
    have hm := (I.adj_getVert_iff_of_isUMWalk hr_um hlast_lt).mpr hlast_left; rwa [hlast_eq] at hm
  have hc_last : c.getVert (c.length - 1) = r.getVert (r.length - 1) := by
    change (Walk.cons heb r).getVert (r.length + 1 - 1) = r.getVert (r.length - 1)
    rw [show r.length + 1 - 1 = (r.length - 1) + 1 by omega, Walk.getVert_cons_succ]
  have hc_wrap : (I.liftMatching M).Adj (c.getVert (c.length - 1)) (.inr e.1.2) ↔
      ¬ (I.liftMatching M).Adj (.inr e.1.2) (c.getVert 1) := by
    rw [hc_last, show c.getVert 1 = .inl e.1.1 by simp [c], I.liftMatching_adj_iff,
      I.liftMatching_adj_iff]
    exact ⟨fun _ hm ↦ hnm hm.symm, fun _ ↦ hlast_m⟩
  have hc_altCycle : IsAlternatingCycle (I.liftMatching M) c :=
    isAlternatingCycle_iff.mpr ⟨hc_cycle, I.isAlternatingWalk_of_isUMWalk hc_um, hc_wrap⟩
  have hs_mem : s(.inl e.1.1, .inr e.1.2) ∈ c.edgeSet := by
    rw [Sym2.eq_swap, Walk.mem_edgeSet]; simp [c]
  exact (I.graphChar_iff.mp hG).2.1 _ c hc_altCycle _ hs_mem
    (I.isPlusPlusSym2_iff.mpr ⟨e, rfl, he⟩)

private lemma exists_first_hit {W : Type*} {H : SimpleGraph W} {a z : W}
    (q₁ : H.Walk a z) (S : Set W) (hz : z ∈ S) :
    ∃ (w : W) (q₁_pre : H.Walk a w) (q₁_rest : H.Walk w z),
      q₁ = q₁_pre.append q₁_rest ∧ w ∈ S ∧ ∀ x ∈ q₁_pre.support.dropLast, x ∉ S := by
  classical
  induction q₁ with
  | @nil a₀ => exact ⟨a₀, .nil, .nil, rfl, hz, by simp⟩
  | @cons a₀ a₁ z₀ hadj q' ih =>
    by_cases ha : a₀ ∈ S
    · exact ⟨a₀, .nil, Walk.cons hadj q', rfl, ha, by simp⟩
    · obtain ⟨w, q'_pre, q'_rest, rfl, hw, hdrop⟩ := ih hz
      refine ⟨w, Walk.cons hadj q'_pre, q'_rest, rfl, hw, fun x hx ↦ ?_⟩
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _),
        List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha
      · exact hdrop x hx'

private lemma isPath_append_singleton {W : Type*} {H : SimpleGraph W} {a b c : W}
    {p : H.Walk a b} {hbc : H.Adj b c} (hp : p.IsPath) (hc : c ∉ p.support) :
    (p.append (Walk.cons hbc Walk.nil)).IsPath :=
  Walk.IsPath.mk' ((Walk.support_append p _).symm ▸ List.nodup_append.mpr
    ⟨hp.support_nodup, by simp, fun x hx y hy hxy ↦ by
      simp only [Walk.support_cons, List.tail_cons, Walk.support_nil, List.mem_singleton] at hy
      subst hy; subst hxy; exact hc hx⟩)

private lemma isPath_cons_of_notMem {W : Type*} {H : SimpleGraph W} {a b c : W}
    {hab : H.Adj a b} {p : H.Walk b c} (hp : p.IsPath) (ha : a ∉ p.support) :
    (Walk.cons hab p).IsPath :=
  Walk.IsPath.mk' (List.nodup_cons.mpr ⟨ha, hp.support_nodup⟩)

private lemma not_both_witnesses {M : I.G.Subgraph} (hG : I.GraphChar M) {z : U ⊕ V}
    {e e' : BipartiteEdge I.G} (he : I.IsPlusPlusEdge M e) (he' : I.IsPlusPlusEdge M e')
    {heb : (I.reducedGraph M).Adj (.inr e.1.2) (.inl e.1.1)}
    {q₁ : (I.reducedGraph M).Walk (.inl e.1.1) z}
    (hq₁_path : (Walk.cons heb q₁).IsPath) (hq₁_um : I.IsUMWalk M q₁)
    {heb' : (I.reducedGraph M).Adj (.inr e'.1.2) (.inl e'.1.1)}
    {q₂ : (I.reducedGraph M).Walk z (.inr e'.1.2)}
    (hq₂_path : (q₂.append (Walk.cons heb' Walk.nil)).IsPath) (hq₂_um : I.IsUMWalk M q₂) :
    False := by
  obtain ⟨w, q₁_pre, _, hq₁_eq, hw_mem, hdrop⟩ :=
    exists_first_hit q₁ {x | x ∈ q₂.support} (Walk.start_mem_support q₂)
  obtain ⟨_, q₂_suf, hq₂_eq⟩ := Walk.mem_support_iff_exists_append.mp hw_mem
  have hpre_path : q₁_pre.IsPath := (hq₁_eq ▸ hq₁_path.of_cons).of_append_left
  have hsuf_path : q₂_suf.IsPath := (hq₂_eq ▸ hq₂_path.of_append_left).of_append_right
  let R_mid := q₁_pre.append q₂_suf
  have hR_path : R_mid.IsPath := Walk.IsPath.mk' <| by
    rw [Walk.support_append_eq_support_dropLast_append]
    refine List.nodup_append.mpr ⟨hpre_path.support_nodup.sublist (List.dropLast_sublist _),
      hsuf_path.support_nodup, fun x hx y hy hxy ↦ ?_⟩
    subst hxy; exact hdrop x hx (hq₂_eq ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inr hy))
  have hR_um : I.IsUMWalk M R_mid := (I.isUMWalk_append q₁_pre q₂_suf).mpr
    ⟨((I.isUMWalk_append _ _).mp (hq₁_eq ▸ hq₁_um)).1,
      ((I.isUMWalk_append _ _).mp (hq₂_eq ▸ hq₂_um)).2⟩
  by_cases h1 : Sum.inr e.1.2 ∈ R_mid.support
  · obtain ⟨rA, rB, hR_eq⟩ := Walk.mem_support_iff_exists_append.mp h1
    exact I.false_of_isUMWalk_plusPlus hG he heb ((hR_eq ▸ hR_path).of_append_left)
      (((I.isUMWalk_append rA rB).mp (hR_eq ▸ hR_um)).1)
  · by_cases h2 : Sum.inl e'.1.1 ∈ R_mid.support
    · obtain ⟨rA, rB, hR_eq⟩ := Walk.mem_support_iff_exists_append.mp h2
      exact I.false_of_isUMWalk_plusPlus hG he' heb' ((hR_eq ▸ hR_path).of_append_right)
        (((I.isUMWalk_append rA rB).mp (hR_eq ▸ hR_um)).2)
    · let P_full := Walk.cons heb (R_mid.append (Walk.cons heb' Walk.nil))
      have hP_path : P_full.IsPath := isPath_cons_of_notMem (hab := heb)
        (isPath_append_singleton (hbc := heb') hR_path h2) (by simp [Walk.support_append, h1])
      have hnm := I.not_m_adj_of_isPlusPlusEdge he
      have hnm' := I.not_m_adj_of_isPlusPlusEdge he'
      have hP_um : I.IsUMWalk M P_full := by
        simp only [P_full, isUMWalk_cons, isUMWalk_append, isUMWalk_nil, and_true]
        exact ⟨⟨fun hm ↦ absurd hm.symm hnm, fun hf ↦ absurd hf (not_isLeftVert_inr _)⟩,
          hR_um, ⟨fun hm ↦ absurd hm.symm hnm', fun hf ↦ absurd hf (not_isLeftVert_inr _)⟩⟩
      have hs₁ : s(.inl e.1.1, .inr e.1.2) ∈ P_full.edgeSet := by
        rw [Sym2.eq_swap, Walk.mem_edgeSet]; simp [P_full]
      have hs₂ : s(.inl e'.1.1, .inr e'.1.2) ∈ P_full.edgeSet := by
        rw [Sym2.eq_swap, Walk.mem_edgeSet]; simp [P_full, Walk.edges_append]
      have heq_sym := (I.graphChar_iff.mp hG).2.2.2 _ _ P_full hP_path
        (I.isAlternatingWalk_of_isUMWalk hP_um) _ hs₁ _ hs₂
        (I.isPlusPlusSym2_iff.mpr ⟨e, rfl, he⟩) (I.isPlusPlusSym2_iff.mpr ⟨e', rfl, he'⟩)
      rcases Sym2.eq_iff.mp heq_sym with ⟨_, hv⟩ | ⟨hfalse, _⟩
      · let L : List (U ⊕ V) := R_mid.support
        have hend : Sum.inr e'.1.2 ∈ L := Walk.end_mem_support R_mid
        rw [← hv] at hend; exact h1 hend
      · cases hfalse

/-- Under `GraphChar M`, the proximity sets `uOdd` and `uEven` are disjoint, and `vOdd` and
`vEven` are disjoint. -/
theorem lem_disjoint {M : I.G.Subgraph} (hG : I.GraphChar M) :
    Disjoint (I.uOdd M) (I.uEven M) ∧ Disjoint (I.vOdd M) (I.vEven M) := by
  refine ⟨Set.disjoint_left.mpr fun u huOdd huEven ↦ ?_,
    Set.disjoint_left.mpr fun v hvOdd hvEven ↦ ?_⟩
  · obtain ⟨_, _, _, _, hp₁, hs₁, he₁, hU⟩ := I.mem_uEven_iff.mp huEven
    obtain ⟨_, _, _, _, hp₂, hs₂, he₂, hV⟩ := I.mem_uOdd_iff.mp huOdd
    obtain ⟨_, _, hq₁_path, hq₁_um⟩ := I.exists_right_witness hp₁ hs₁ he₁ hU
    obtain ⟨_, _, hq₂_path, hq₂_um⟩ := I.exists_left_witness hp₂ hs₂ he₂ hV
    exact I.not_both_witnesses hG he₁ he₂ hq₁_path hq₁_um hq₂_path hq₂_um
  · obtain ⟨_, _, _, _, hp₁, hs₁, he₁, hU⟩ := I.mem_vOdd_iff.mp hvOdd
    obtain ⟨_, _, _, _, hp₂, hs₂, he₂, hV⟩ := I.mem_vEven_iff.mp hvEven
    obtain ⟨_, _, hq₁_path, hq₁_um⟩ := I.exists_right_witness hp₁ hs₁ he₁ hU
    obtain ⟨_, _, hq₂_path, hq₂_um⟩ := I.exists_left_witness hp₂ hs₂ he₂ hV
    exact I.not_both_witnesses hG he₁ he₂ hq₁_path hq₁_um hq₂_path hq₂_um

/-! ### 3. Explicit `{0, 1, 2}` Dual Potentials (`dualStarU`, `dualStarV`) -/

/-- Left dual potential `y^*(u) ∈ {0, 1, 2}` for SMI (`2` on `uEven`, `0` on `uOdd`, `1` if
matched outside `uEven ∪ uOdd`, and `0` otherwise). -/
noncomputable def dualStarU (M : I.G.Subgraph) (u : U) : ℝ := by
  classical
  exact if u ∈ I.uEven M then 2 else if u ∈ I.uOdd M then 0
    else if Sum.inl u ∈ M.verts then 1 else 0

/-- Right dual potential `y^*(v) ∈ {0, 1, 2}` for SMI (`2` on `vEven`, `0` on `vOdd`, `1` if
matched outside `vEven ∪ vOdd`, and `0` otherwise). -/
noncomputable def dualStarV (M : I.G.Subgraph) (v : V) : ℝ := by
  classical
  exact if v ∈ I.vEven M then 2 else if v ∈ I.vOdd M then 0
    else if Sum.inr v ∈ M.verts then 1 else 0

lemma dualStarU_of_mem_uEven {M : I.G.Subgraph} {u : U} (hu : u ∈ I.uEven M) :
    I.dualStarU M u = 2 := by rw [dualStarU]; simp [hu]
lemma dualStarU_of_mem_uOdd {M : I.G.Subgraph} (hG : I.GraphChar M) {u : U}
    (hu : u ∈ I.uOdd M) : I.dualStarU M u = 0 := by
  rw [dualStarU]; simp [Set.disjoint_left.mp (I.lem_disjoint hG).1 hu, hu]
lemma dualStarU_of_matched_notMem {M : I.G.Subgraph} {u : U} (hE : u ∉ I.uEven M)
    (hO : u ∉ I.uOdd M) (hm : Sum.inl u ∈ M.verts) : I.dualStarU M u = 1 := by
  rw [dualStarU]; simp [hE, hO, hm]
lemma dualStarU_of_unmatched_notMem {M : I.G.Subgraph} {u : U} (hE : u ∉ I.uEven M)
    (hO : u ∉ I.uOdd M) (hm : Sum.inl u ∉ M.verts) : I.dualStarU M u = 0 := by
  rw [dualStarU]; simp [hE, hO, hm]

lemma dualStarV_of_mem_vEven {M : I.G.Subgraph} {v : V} (hv : v ∈ I.vEven M) :
    I.dualStarV M v = 2 := by rw [dualStarV]; simp [hv]
lemma dualStarV_of_mem_vOdd {M : I.G.Subgraph} (hG : I.GraphChar M) {v : V}
    (hv : v ∈ I.vOdd M) : I.dualStarV M v = 0 := by
  rw [dualStarV]; simp [Set.disjoint_left.mp (I.lem_disjoint hG).2 hv, hv]
lemma dualStarV_of_matched_notMem {M : I.G.Subgraph} {v : V} (hE : v ∉ I.vEven M)
    (hO : v ∉ I.vOdd M) (hm : Sum.inr v ∈ M.verts) : I.dualStarV M v = 1 := by
  rw [dualStarV]; simp [hE, hO, hm]
lemma dualStarV_of_unmatched_notMem {M : I.G.Subgraph} {v : V} (hE : v ∉ I.vEven M)
    (hO : v ∉ I.vOdd M) (hm : Sum.inr v ∉ M.verts) : I.dualStarV M v = 0 := by
  rw [dualStarV]; simp [hE, hO, hm]

lemma dualStarU_nonneg (M : I.G.Subgraph) (u : U) : 0 ≤ I.dualStarU M u := by
  rw [dualStarU]; split_ifs <;> norm_num
lemma dualStarV_nonneg (M : I.G.Subgraph) (v : V) : 0 ≤ I.dualStarV M v := by
  rw [dualStarV]; split_ifs <;> norm_num

/-- The explicit dual potentials `(dualStarU M, dualStarV M)` take values in `{0, 1, 2}`. -/
theorem isZeroOneTwoPotentials_dualStar (M : I.G.Subgraph) :
    IsZeroOneTwoPotentials (I.dualStarU M) (I.dualStarV M) :=
  isZeroOneTwoPotentials_iff.mpr ⟨fun _ ↦ by rw [dualStarU]; split_ifs <;> simp,
    fun _ ↦ by rw [dualStarV]; split_ifs <;> simp⟩

/-! ### 4. Path Propagation, Dual Feasibility, and Dual Objective (`lem_dual_smi`) -/

private lemma walk_eq_nil_or_append_cons {W : Type*} {H : SimpleGraph W} {a b : W}
    (p : H.Walk a b) : (a = b ∧ p.Nil) ∨ ∃ (w : W) (p' : H.Walk a w) (hwb : H.Adj w b),
      p = p'.append (Walk.cons hwb .nil) := by
  induction p with
  | nil => exact Or.inl ⟨rfl, Walk.Nil.nil⟩
  | @cons a _ _ ha q ih =>
    rcases ih with ⟨rfl, hnil⟩ | ⟨w, q', hwb, rfl⟩
    · cases hnil; exact Or.inr ⟨a, .nil, ha, rfl⟩
    · exact Or.inr ⟨w, Walk.cons ha q', hwb, rfl⟩

private lemma closerToU_of_right_walk {M : I.G.Subgraph} {e : BipartiteEdge I.G}
    (he : I.IsPlusPlusEdge M e) {heb : (I.reducedGraph M).Adj (.inr e.1.2) (.inl e.1.1)}
    {z : U ⊕ V} {q₁ : (I.reducedGraph M).Walk (.inl e.1.1) z} (hpath : (Walk.cons heb q₁).IsPath)
    (hum : I.IsUMWalk M q₁) {w : U ⊕ V} (hw : w ∈ q₁.support) :
    I.IsPlusPlusAltPath M (Walk.cons heb q₁) ∧
      s(.inl e.1.1, .inr e.1.2) ∈ (Walk.cons heb q₁).edgeSet ∧
      I.CloserToU M e (Walk.cons heb q₁) w := by
  have hnm := I.not_m_adj_of_isPlusPlusEdge he
  have hum_full : I.IsUMWalk M (Walk.cons heb q₁) :=
    ⟨⟨fun hm ↦ absurd hm.symm hnm, fun hf ↦ absurd hf (not_isLeftVert_inr _)⟩, hum⟩
  have hs : s(.inl e.1.1, .inr e.1.2) ∈ (Walk.cons heb q₁).edgeSet := by
    rw [Sym2.eq_swap, Walk.mem_edgeSet]; simp
  exact ⟨I.isPlusPlusAltPath_iff.mpr ⟨hpath, I.isAlternatingWalk_of_isUMWalk hum_full, _, hs,
      I.isPlusPlusSym2_iff.mpr ⟨e, rfl, he⟩⟩, hs,
    (I.closerToU_oriented_iff (pL := .nil) (heb := heb) (pR := q₁) hpath).mpr hw⟩

private lemma closerToV_of_left_walk {M : I.G.Subgraph} {e : BipartiteEdge I.G}
    (he : I.IsPlusPlusEdge M e) {heb : (I.reducedGraph M).Adj (.inr e.1.2) (.inl e.1.1)}
    {z : U ⊕ V} {q₂ : (I.reducedGraph M).Walk z (.inr e.1.2)}
    (hpath : (q₂.append (Walk.cons heb Walk.nil)).IsPath) (hum : I.IsUMWalk M q₂)
    {w : U ⊕ V} (hw : w ∈ q₂.support) :
    I.IsPlusPlusAltPath M (q₂.append (Walk.cons heb Walk.nil)) ∧
      s(.inl e.1.1, .inr e.1.2) ∈ (q₂.append (Walk.cons heb Walk.nil)).edgeSet ∧
      I.CloserToV M e (q₂.append (Walk.cons heb Walk.nil)) w := by
  have hnm := I.not_m_adj_of_isPlusPlusEdge he
  have hum_full : I.IsUMWalk M (q₂.append (Walk.cons heb .nil)) := (I.isUMWalk_append q₂ _).mpr
    ⟨hum, ⟨fun hm ↦ absurd hm.symm hnm, fun hf ↦ absurd hf (not_isLeftVert_inr _)⟩, trivial⟩
  have hs : s(.inl e.1.1, .inr e.1.2) ∈ (q₂.append (Walk.cons heb .nil)).edgeSet := by
    rw [Sym2.eq_swap, Walk.mem_edgeSet]; simp [Walk.edges_append]
  exact ⟨I.isPlusPlusAltPath_iff.mpr ⟨hpath, I.isAlternatingWalk_of_isUMWalk hum_full, _, hs,
      I.isPlusPlusSym2_iff.mpr ⟨e, rfl, he⟩⟩, hs,
    (I.closerToV_oriented_iff (pL := q₂) (heb := heb) (pR := .nil) hpath).mpr hw⟩

private lemma mem_uEven_and_vEven_of_isPlusPlusEdge {M : I.G.Subgraph} {e : BipartiteEdge I.G}
    (he : I.IsPlusPlusEdge M e) : e.1.1 ∈ I.uEven M ∧ e.1.2 ∈ I.vEven M := by
  have heb := I.reducedGraph_adj_of_isPlusPlusEdge he
  have hpath : (Walk.cons heb .nil).IsPath := Walk.IsPath.mk' (by simp)
  obtain ⟨hp₁, hs₁, hU⟩ := I.closerToU_of_right_walk he hpath trivial (Walk.start_mem_support _)
  obtain ⟨hp₂, hs₂, hV⟩ := I.closerToV_of_left_walk he (q₂ := .nil) hpath trivial
    (Walk.start_mem_support _)
  exact ⟨I.mem_uEven_iff.mpr ⟨_, _, _, e, hp₁, hs₁, he, hU⟩,
    I.mem_vEven_iff.mpr ⟨_, _, _, e, hp₂, hs₂, he, hV⟩⟩

private lemma mem_uEven_of_mem_vOdd_adj_not_m {M : I.G.Subgraph} {u : U} {v : V}
    (hv : v ∈ I.vOdd M) (hadj : (I.reducedGraph M).Adj (.inl u) (.inr v))
    (hnm : ¬ M.Adj (.inl u) (.inr v)) : u ∈ I.uEven M := by
  obtain ⟨_, _, p, e, hp, hs, he, hU⟩ := I.mem_vOdd_iff.mp hv
  obtain ⟨heb, q₁, hq₁_path, hq₁_um⟩ := I.exists_right_witness hp hs he hU
  by_cases hmem : Sum.inl u ∈ q₁.support
  · obtain ⟨hp', hs', hU'⟩ := I.closerToU_of_right_walk he hq₁_path hq₁_um hmem
    exact I.mem_uEven_iff.mpr ⟨_, _, _, e, hp', hs', he, hU'⟩
  · let q₁' := q₁.append (Walk.cons hadj.symm .nil)
    have hpath' : (Walk.cons heb q₁').IsPath := Walk.cons_append heb q₁ _ ▸
      isPath_append_singleton (hbc := hadj.symm) hq₁_path (by simp [Walk.support_cons, hmem])
    have hum' : I.IsUMWalk M q₁' := (I.isUMWalk_append q₁ _).mpr
      ⟨hq₁_um, ⟨fun hm ↦ absurd hm.symm hnm, fun hf ↦ absurd hf (not_isLeftVert_inr _)⟩, trivial⟩
    obtain ⟨hp', hs', hU'⟩ := I.closerToU_of_right_walk he hpath' hum' (Walk.end_mem_support q₁')
    exact I.mem_uEven_iff.mpr ⟨_, _, _, e, hp', hs', he, hU'⟩

private lemma mem_vEven_of_mem_uOdd_adj_not_m {M : I.G.Subgraph} {u : U} {v : V}
    (hu : u ∈ I.uOdd M) (hadj : (I.reducedGraph M).Adj (.inl u) (.inr v))
    (hnm : ¬ M.Adj (.inl u) (.inr v)) : v ∈ I.vEven M := by
  obtain ⟨_, _, p, e, hp, hs, he, hV⟩ := I.mem_uOdd_iff.mp hu
  obtain ⟨heb, q₂, hq₂_path, hq₂_um⟩ := I.exists_left_witness hp hs he hV
  by_cases hmem : Sum.inr v ∈ q₂.support
  · obtain ⟨hp', hs', hV'⟩ := I.closerToV_of_left_walk he hq₂_path hq₂_um hmem
    exact I.mem_vEven_iff.mpr ⟨_, _, _, e, hp', hs', he, hV'⟩
  · let q₂' := Walk.cons hadj.symm q₂
    have hpath' : (q₂'.append (Walk.cons heb .nil)).IsPath :=
      (Walk.cons_append hadj.symm q₂ _).symm ▸
        isPath_cons_of_notMem (hab := hadj.symm) hq₂_path (by simp [Walk.support_append, hmem])
    have hum' : I.IsUMWalk M q₂' :=
      ⟨⟨fun hm ↦ absurd hm.symm hnm, fun hf ↦ absurd hf (not_isLeftVert_inr _)⟩, hq₂_um⟩
    obtain ⟨hp', hs', hV'⟩ := I.closerToV_of_left_walk he hpath' hum' (Walk.start_mem_support _)
    exact I.mem_vEven_iff.mpr ⟨_, _, _, e, hp', hs', he, hV'⟩

private lemma uEven_iff_vOdd_of_m_adj {M : I.G.Subgraph} (hG : I.GraphChar M) {u : U} {v : V}
    (hm : M.Adj (.inl u) (.inr v)) : u ∈ I.uEven M ↔ v ∈ I.vOdd M := by
  have hM := (I.graphChar_iff.mp hG).1
  have hadj := (I.liftMatching M).adj_sub (I.liftMatching_adj_iff.mpr hm)
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨_, _, p, e, hp, hs, he, hU⟩ := I.mem_uEven_iff.mp hu
    obtain ⟨heb, q₁, hq₁_path, hq₁_um⟩ := I.exists_right_witness hp hs he hU
    by_cases hmem : Sum.inr v ∈ q₁.support
    · obtain ⟨hp', hs', hU'⟩ := I.closerToU_of_right_walk he hq₁_path hq₁_um hmem
      exact I.mem_vOdd_iff.mpr ⟨_, _, _, e, hp', hs', he, hU'⟩
    · by_cases hve : v = e.1.2
      · subst hve
        exact False.elim (I.false_of_isUMWalk_plusPlus hG he heb
          (isPath_append_singleton (hbc := hadj) hq₁_path.of_cons hmem)
          ((I.isUMWalk_append q₁ _).mpr ⟨hq₁_um, ⟨fun _ ↦ trivial, fun _ ↦ hm⟩, trivial⟩))
      · let q₁' := q₁.append (Walk.cons hadj .nil)
        have hpath' : (Walk.cons heb q₁').IsPath := Walk.cons_append heb q₁ _ ▸
          isPath_append_singleton (hbc := hadj) hq₁_path (by simp [Walk.support_cons, hve, hmem])
        have hum' := (I.isUMWalk_append q₁ (Walk.cons hadj .nil)).mpr
          ⟨hq₁_um, ⟨fun _ ↦ trivial, fun _ ↦ hm⟩, trivial⟩
        obtain ⟨hp', hs', hU'⟩ :=
          I.closerToU_of_right_walk he hpath' hum' (Walk.end_mem_support _)
        exact I.mem_vOdd_iff.mpr ⟨_, _, _, e, hp', hs', he, hU'⟩
  · obtain ⟨_, _, p, e, hp, hs, he, hU⟩ := I.mem_vOdd_iff.mp hv
    obtain ⟨heb, q₁, hq₁_path, hq₁_um⟩ := I.exists_right_witness hp hs he hU
    rcases walk_eq_nil_or_append_cons q₁ with ⟨heq, _⟩ | ⟨w, q₁', hwv, hq₁_eq⟩
    · cases heq
    · have hw_left := (I.reducedGraph_isLeftVert_iff hwv).mpr (not_isLeftVert_inr v)
      have hw_um : M.Adj w (.inr v) := by
        rw [hq₁_eq, isUMWalk_append, isUMWalk_cons] at hq₁_um; exact hq₁_um.2.1.mpr hw_left
      have hu_mem : Sum.inl u ∈ q₁.support := by
        rw [hM.eq_of_adj_left hm.symm hw_um.symm, hq₁_eq, Walk.mem_support_append_iff]
        exact Or.inl (Walk.end_mem_support q₁')
      obtain ⟨hp', hs', hU'⟩ := I.closerToU_of_right_walk he hq₁_path hq₁_um hu_mem
      exact I.mem_uEven_iff.mpr ⟨_, _, _, e, hp', hs', he, hU'⟩

private lemma vEven_iff_uOdd_of_m_adj {M : I.G.Subgraph} (hG : I.GraphChar M) {u : U} {v : V}
    (hm : M.Adj (.inl u) (.inr v)) : v ∈ I.vEven M ↔ u ∈ I.uOdd M := by
  have hM := (I.graphChar_iff.mp hG).1
  have hadj := (I.liftMatching M).adj_sub (I.liftMatching_adj_iff.mpr hm)
  refine ⟨fun hv ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨_, _, p, e, hp, hs, he, hV⟩ := I.mem_vEven_iff.mp hv
    obtain ⟨heb, q₂, hq₂_path, hq₂_um⟩ := I.exists_left_witness hp hs he hV
    by_cases hmem : Sum.inl u ∈ q₂.support
    · obtain ⟨hp', hs', hV'⟩ := I.closerToV_of_left_walk he hq₂_path hq₂_um hmem
      exact I.mem_uOdd_iff.mpr ⟨_, _, _, e, hp', hs', he, hV'⟩
    · by_cases hue : u = e.1.1
      · subst hue
        exact False.elim (I.false_of_isUMWalk_plusPlus hG he heb
          (isPath_cons_of_notMem (hab := hadj) hq₂_path.of_append_left hmem)
          ⟨⟨fun _ ↦ trivial, fun _ ↦ hm⟩, hq₂_um⟩)
      · let q₂' := Walk.cons hadj q₂
        have hpath' : (q₂'.append (Walk.cons heb .nil)).IsPath :=
          (Walk.cons_append hadj q₂ _).symm ▸
            isPath_cons_of_notMem (hab := hadj) hq₂_path (by simp [Walk.support_append, hue, hmem])
        have hum' : I.IsUMWalk M q₂' := ⟨⟨fun _ ↦ trivial, fun _ ↦ hm⟩, hq₂_um⟩
        obtain ⟨hp', hs', hV'⟩ :=
          I.closerToV_of_left_walk he hpath' hum' (Walk.start_mem_support _)
        exact I.mem_uOdd_iff.mpr ⟨_, _, _, e, hp', hs', he, hV'⟩
  · obtain ⟨_, _, p, e, hp, hs, he, hV⟩ := I.mem_uOdd_iff.mp hu
    obtain ⟨heb, q₂, hq₂_path, hq₂_um⟩ := I.exists_left_witness hp hs he hV
    cases q₂ with
    | @cons _ w _ huw q₂' =>
      have hv_mem : Sum.inr v ∈ (Walk.cons huw q₂').support := by
        rw [hM.eq_of_adj_left hm (hq₂_um.1.mpr trivial), Walk.support_cons]
        exact List.mem_cons_of_mem _ (Walk.start_mem_support q₂')
      obtain ⟨hp', hs', hV'⟩ := I.closerToV_of_left_walk he hq₂_path hq₂_um hv_mem
      exact I.mem_vEven_iff.mpr ⟨_, _, _, e, hp', hs', he, hV'⟩

private lemma dualStar_add_of_m_adj {M : I.G.Subgraph} (hG : I.GraphChar M) {u : U} {v : V}
    (hm : M.Adj (.inl u) (.inr v)) : I.dualStarU M u + I.dualStarV M v = 2 := by
  by_cases huE : u ∈ I.uEven M
  · rw [I.dualStarU_of_mem_uEven huE,
      I.dualStarV_of_mem_vOdd hG ((I.uEven_iff_vOdd_of_m_adj hG hm).mp huE)]; ring
  · by_cases huO : u ∈ I.uOdd M
    · rw [I.dualStarU_of_mem_uOdd hG huO,
        I.dualStarV_of_mem_vEven ((I.vEven_iff_uOdd_of_m_adj hG hm).mpr huO)]; ring
    · have hvO : v ∉ I.vOdd M := fun h ↦ huE ((I.uEven_iff_vOdd_of_m_adj hG hm).mpr h)
      have hvE : v ∉ I.vEven M := fun h ↦ huO ((I.vEven_iff_uOdd_of_m_adj hG hm).mp h)
      rw [I.dualStarU_of_matched_notMem huE huO (M.edge_vert hm),
        I.dualStarV_of_matched_notMem hvE hvO (M.edge_vert hm.symm)]; ring

private lemma mem_verts_of_mem_support_isPlusPlusAltPath {M : I.G.Subgraph} (hG : I.GraphChar M)
    {x y z : U ⊕ V} {p : (I.reducedGraph M).Walk x y} (hp : I.IsPlusPlusAltPath M p)
    (hz : z ∈ p.support) : z ∈ M.verts := by
  rcases I.isPlusPlusAltPath_iff.mp hp with ⟨_, _, s₀, hs₀, hpp₀⟩
  rcases I.isPlusPlusSym2_iff.mp hpp₀ with ⟨e, rfl, he⟩
  obtain ⟨_, _, pL, heb, pR, hp₀, hum₀, hsup_or, _, _⟩ := I.exists_oriented_decomp hp hs₀ he
  let p₀ := pL.append (Walk.cons heb pR)
  change p₀.IsPath at hp₀; change I.IsUMWalk M p₀ at hum₀
  have hz₀ : z ∈ p₀.support := hsup_or.elim (· ▸ hz)
    (· ▸ (Walk.support_reverse p ▸ List.mem_reverse.mpr hz))
  have hs₀' : s(.inl e.1.1, .inr e.1.2) ∈ p₀.edgeSet := by
    rw [Sym2.eq_swap, Walk.mem_edgeSet]; simp [p₀, Walk.edges_append]
  have hpp' := I.isPlusPlusSym2_iff.mpr ⟨e, rfl, he⟩
  obtain ⟨r₁, r₂, hp₀_eq⟩ := Walk.mem_support_iff_exists_append.mp hz₀
  by_cases hleft : isLeftVert z
  · cases r₂ with
    | nil =>
      by_contra hunm
      exact (I.graphChar_iff.mp hG).2.2.1 _ _ p₀ hp₀ (I.isAlternatingWalk_of_isUMWalk hum₀)
        (Or.inr hunm) _ hs₀' hpp'
    | @cons _ w _ hzw r₂' =>
      rw [hp₀_eq, isUMWalk_append, isUMWalk_cons] at hum₀
      exact M.edge_vert (hum₀.2.1.mpr hleft)
  · rcases walk_eq_nil_or_append_cons r₁ with ⟨rfl, _⟩ | ⟨w, r₁', hwz, hr₁_eq⟩
    · by_contra hunm
      exact (I.graphChar_iff.mp hG).2.2.1 _ _ p₀ hp₀ (I.isAlternatingWalk_of_isUMWalk hum₀)
        (Or.inl hunm) _ hs₀' hpp'
    · rw [hp₀_eq, hr₁_eq, isUMWalk_append, isUMWalk_append, isUMWalk_cons] at hum₀
      exact M.edge_vert (hum₀.1.2.1.mpr ((I.reducedGraph_isLeftVert_iff hwz).mpr hleft)).symm

lemma dualStarU_of_unmatched {M : I.G.Subgraph} (hG : I.GraphChar M) {u : U}
    (hu : Sum.inl u ∉ M.verts) : I.dualStarU M u = 0 :=
  I.dualStarU_of_unmatched_notMem
    (fun h ↦ let ⟨_, _, _, _, hp, _, _, hU⟩ := I.mem_uEven_iff.mp h
      hu (I.mem_verts_of_mem_support_isPlusPlusAltPath hG hp hU.mem_support))
    (fun h ↦ let ⟨_, _, _, _, hp, _, _, hV⟩ := I.mem_uOdd_iff.mp h
      hu (I.mem_verts_of_mem_support_isPlusPlusAltPath hG hp (I.closerToV_iff.mp hV).1)) hu

lemma dualStarV_of_unmatched {M : I.G.Subgraph} (hG : I.GraphChar M) {v : V}
    (hv : Sum.inr v ∉ M.verts) : I.dualStarV M v = 0 :=
  I.dualStarV_of_unmatched_notMem
    (fun h ↦ let ⟨_, _, _, _, hp, _, _, hV⟩ := I.mem_vEven_iff.mp h
      hv (I.mem_verts_of_mem_support_isPlusPlusAltPath hG hp (I.closerToV_iff.mp hV).1))
    (fun h ↦ let ⟨_, _, _, _, hp, _, _, hU⟩ := I.mem_vOdd_iff.mp h
      hv (I.mem_verts_of_mem_support_isPlusPlusAltPath hG hp hU.mem_support)) hv

private lemma dualStar_feasible_edge {M : I.G.Subgraph} (hG : I.GraphChar M)
    (e : BipartiteEdge I.G) : I.weight M e ≤ I.dualStarU M e.1.1 + I.dualStarV M e.1.2 := by
  have hM := (I.graphChar_iff.mp hG).1
  let u := e.1.1; let v := e.1.2
  have hu_nn := I.dualStarU_nonneg M u; have hv_nn := I.dualStarV_nonneg M v
  have hφ_le : (I.phiLabel M e : ℝ) ≤ 2 := by
    rcases I.phiLabel_cases M e with h | h | h <;> (rw [h]; norm_num)
  have hψ_le : (I.psiLabel M e : ℝ) ≤ 2 := by
    rcases I.psiLabel_cases M e with h | h | h <;> (rw [h]; norm_num)
  rw [I.weight_eq_add]
  by_cases hm : M.Adj (.inl u) (.inr v)
  · rw [I.phiLabel_of_adj hm, I.psiLabel_of_adj hm, I.dualStar_add_of_m_adj hG hm]; norm_num
  · by_cases hφ0 : I.phiLabel M e = 0
    · by_cases hψ0 : I.psiLabel M e = 0
      · rw [hφ0, hψ0]; push_cast; linarith
      · have hred := I.reducedGraph_adj_inl_inr_iff.mpr ⟨e.2, fun ⟨_, hβ⟩ ↦
          hψ0 (I.betaLabel_eq_neg_iff_psiLabel_eq_zero.mp hβ)⟩
        have hu_m : Sum.inl u ∈ M.verts := by
          by_contra hunm; have := I.phiLabel_of_unmatched hM (e := e) hunm; omega
        by_cases huE : u ∈ I.uEven M
        · rw [hφ0, I.dualStarU_of_mem_uEven huE]; push_cast; linarith
        · by_cases huO : u ∈ I.uOdd M
          · rw [hφ0, I.dualStarV_of_mem_vEven (I.mem_vEven_of_mem_uOdd_adj_not_m huO hred hm)]
            push_cast; linarith
          · rw [I.dualStarU_of_matched_notMem huE huO hu_m]
            rcases I.psiLabel_cases M e with hψ | hψ | hψ
            · exact absurd hψ hψ0
            · rw [hφ0, hψ]; push_cast; linarith
            · have hv_m : Sum.inr v ∈ M.verts := by
                by_contra hv_unm; have := I.psiLabel_of_unmatched hM (e := e) hv_unm; omega
              by_cases hvE : v ∈ I.vEven M
              · rw [hφ0, hψ, I.dualStarV_of_mem_vEven hvE]; norm_num
              · rw [hφ0, hψ, I.dualStarV_of_matched_notMem hvE
                  (fun h ↦ huE (I.mem_uEven_of_mem_vOdd_adj_not_m h hred hm)) hv_m]; norm_num
    · by_cases hψ0 : I.psiLabel M e = 0
      · have hred := I.reducedGraph_adj_inl_inr_iff.mpr ⟨e.2, fun ⟨hα, _⟩ ↦
          hφ0 (I.alphaLabel_eq_neg_iff_phiLabel_eq_zero.mp hα)⟩
        have hv_m : Sum.inr v ∈ M.verts := by
          by_contra hv_unm; have := I.psiLabel_of_unmatched hM (e := e) hv_unm; omega
        by_cases hvE : v ∈ I.vEven M
        · rw [hψ0, I.dualStarV_of_mem_vEven hvE]; push_cast; linarith
        · by_cases hvO : v ∈ I.vOdd M
          · rw [hψ0, I.dualStarU_of_mem_uEven (I.mem_uEven_of_mem_vOdd_adj_not_m hvO hred hm)]
            push_cast; linarith
          · rw [I.dualStarV_of_matched_notMem hvE hvO hv_m]
            rcases I.phiLabel_cases M e with hφ | hφ | hφ
            · exact absurd hφ hφ0
            · rw [hφ, hψ0]; push_cast; linarith
            · have hu_m : Sum.inl u ∈ M.verts := by
                by_contra hu_unm; have := I.phiLabel_of_unmatched hM (e := e) hu_unm; omega
              by_cases huE : u ∈ I.uEven M
              · rw [hφ, hψ0, I.dualStarU_of_mem_uEven huE]; norm_num
              · rw [hφ, hψ0, I.dualStarU_of_matched_notMem huE
                  (fun h ↦ hvE (I.mem_vEven_of_mem_uOdd_adj_not_m h hred hm)) hu_m]; norm_num
      · obtain ⟨huE, hvE⟩ := I.mem_uEven_and_vEven_of_isPlusPlusEdge
          (I.isPlusPlusEdge_iff.mpr ⟨I.alphaLabel_eq_pos_iff_phiLabel.mpr ⟨hm, hφ0⟩,
            I.betaLabel_eq_pos_iff_psiLabel.mpr ⟨hm, hψ0⟩⟩)
        rw [I.dualStarU_of_mem_uEven huE, I.dualStarV_of_mem_vEven hvE]; linarith

end Disjointness

/-! ### 5. Sufficiency and Corollaries (`lem_dual_smi`, `graphChar_imp_optChar`, `cor_wcover_smi`,
`cor_smi`) -/

section DualAndSufficiency
variable {U V : Type*} [Fintype U] [Fintype V] (I : StableMatchingIncomplete U V)

/-- Every edge of a subgraph `M` has SMI weight `w_M(e) = 2`, so `w_M(M) = 2 |M|`. -/
theorem matchingEdgeWeight_self (M : I.G.Subgraph) :
    matchingEdgeWeight I.G (I.weight M) M = 2 * (M.edgeSet.ncard : ℝ) := by
  refine matchingEdgeWeight_eq_const_mul_ncard I.isBipartite M fun e hm ↦ ?_
  rw [I.weight_eq_add, I.phiLabel_of_adj hm, I.psiLabel_of_adj hm]; norm_num

/-- Under `GraphChar M`, the `{0, 1, 2}` vector `(dualStarU M, dualStarV M)` is feasible for the
general bipartite matching dual LP on `(G, w_M)` and achieves dual objective value `2 |M|`. -/
theorem lem_dual_smi {M : I.G.Subgraph} (hG : I.GraphChar M) :
    IsBipartiteMatchingLPDualFeasible I.G (I.weight M) (I.dualStarU M) (I.dualStarV M) ∧
      dualCoverObj (I.dualStarU M) (I.dualStarV M) = 2 * (M.edgeSet.ncard : ℝ) := by
  have hM := (I.graphChar_iff.mp hG).1
  refine ⟨isBipartiteMatchingLPDualFeasible_iff.mpr
    ⟨I.dualStarU_nonneg M, I.dualStarV_nonneg M, I.dualStar_feasible_edge hG⟩, ?_⟩
  let x := matchingIndicator I.G M
  have hsum_m : matchingWeight (fun e ↦ I.dualStarU M e.1.1 + I.dualStarV M e.1.2) x =
      2 * (M.edgeSet.ncard : ℝ) := by
    rw [← matchingEdgeWeight_def]
    exact matchingEdgeWeight_eq_const_mul_ncard I.isBipartite M fun e hm ↦
      I.dualStar_add_of_m_adj hG hm
  have hU : ∑ u : U, leftIncidentSum I.G x u * I.dualStarU M u = ∑ u : U, I.dualStarU M u :=
    Finset.sum_congr rfl fun u _ ↦ by
      by_cases hu : Sum.inl u ∈ M.verts
      · rw [(leftIncidentSum_matchingIndicator I.isBipartite hM u).1 hu, one_mul]
      · rw [I.dualStarU_of_unmatched hG hu, mul_zero]
  have hV : ∑ v : V, rightIncidentSum I.G x v * I.dualStarV M v = ∑ v : V, I.dualStarV M v :=
    Finset.sum_congr rfl fun v _ ↦ by
      by_cases hv : Sum.inr v ∈ M.verts
      · rw [(rightIncidentSum_matchingIndicator I.isBipartite hM v).1 hv, one_mul]
      · rw [I.dualStarV_of_unmatched hG hv, mul_zero]
  rw [dualCoverObj_def, ← hU, ← hV, ← matchingWeight_add_eq (I.dualStarU M) (I.dualStarV M) x,
    hsum_m]

/-- Direct LP-duality derivation for SMI: if `M` satisfies the graph-structural characterization
`GraphChar M`, then `M` satisfies the optimization-based characterization `OptChar M`. -/
theorem graphChar_imp_optChar {M : I.G.Subgraph} (hG : I.GraphChar M) : I.OptChar M := by
  have hM := (I.graphChar_iff.mp hG).1
  obtain ⟨hy_feas, hy_obj⟩ := I.lem_dual_smi hG
  have hx_obj : matchingWeight (I.weight M) (matchingIndicator I.G M) =
      2 * (M.edgeSet.ncard : ℝ) := by
    rw [← matchingEdgeWeight_def]; exact I.matchingEdgeWeight_self M
  exact I.optChar_iff.mpr (isMaxWeightMatching_iff_primalOptimal.mpr ⟨hM,
    isBipartiteMatchingLPPrimalOptimal_of_complementary_slackness
      (isBipartiteMatchingLPFeasible_matchingIndicator hM) hy_feas (hx_obj.trans hy_obj.symm)⟩)

/-- If `M` satisfies `GraphChar M`, then `(dualStarU M, dualStarV M)` is a `{0, 1, 2}` minimum
`w_M`-vertex cover in `(G, w_M)`. -/
theorem cor_wcover_smi {M : I.G.Subgraph} (hG : I.GraphChar M) :
    IsMinWVertexCover I.G (I.weight M) (I.dualStarU M) (I.dualStarV M) ∧
      IsZeroOneTwoPotentials (I.dualStarU M) (I.dualStarV M) := by
  have hM := (I.graphChar_iff.mp hG).1
  obtain ⟨hy_feas, hy_obj⟩ := I.lem_dual_smi hG
  have hx_obj : matchingWeight (I.weight M) (matchingIndicator I.G M) =
      2 * (M.edgeSet.ncard : ℝ) := by
    rw [← matchingEdgeWeight_def]; exact I.matchingEdgeWeight_self M
  exact ⟨isMinWVertexCover_iff.mpr (isBipartiteMatchingLPDualOptimal_of_complementary_slackness
    (isBipartiteMatchingLPFeasible_matchingIndicator hM) hy_feas (hx_obj.trans hy_obj.symm)),
    I.isZeroOneTwoPotentials_dualStar M⟩

/-- If `M` satisfies `GraphChar M`, then the dual bipartite matching LP for `(G, w_M)` admits a
`{0, 1, 2}` optimal solution. -/
theorem cor_smi {M : I.G.Subgraph} (hG : I.GraphChar M) :
    ∃ (yU : U → ℝ) (yV : V → ℝ),
      IsBipartiteMatchingLPDualOptimal I.G (I.weight M) yU yV ∧
        IsZeroOneTwoPotentials yU yV := by
  obtain ⟨hmin, h012⟩ := I.cor_wcover_smi hG
  exact ⟨I.dualStarU M, I.dualStarV M, isMinWVertexCover_iff.mp hmin, h012⟩

end DualAndSufficiency

end StableMatchingIncomplete
end Papers.arxiv_2508_00349
