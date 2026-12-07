module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   common independent set", arXiv:2501.04342v3, https://arxiv.org/abs/2501.04342v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04342.Popularity

/-!
# Bad Edges and Popularity Obstruction

This module formalizes Section 4.3 of Attila Joó, *Hindrance from a wasteful common independent set*
(`arXiv:2501.04342v3`):

* **Bad edges sequence**: `badEdgesStep`, the recursive sequence `badEdgesSeq`, and its limit
  `badEdges := ⋃ n, badEdgesSeq ... n`.
* **Spanning properties**: `L`-spanning of uncompromised `M`-out-neighbors
  (`closure_popularity_outNeighbors_sdiff_badEdges`), `N`-spanning of bad edges by `A ∩ B_N`
  (`badEdges_subset_closure_right`), and `isBase_contract_badEdges`.
* **Popularity obstruction**: nonexistence of a `b`-path-system terminating in `badEdges`
  (`not_exists_bPathSystem_pathTer_subset_badEdges`), small intersection of `B_N \ B_M` with
  `badEdges` (`card_inter_badEdges_lt_of_sdiff`), and petal avoidance
  (`card_petals_inter_badEdges_lt`).

## Main declarations

* `Papers.arxiv_2501_04342.badEdgesStep`
* `Papers.arxiv_2501_04342.badEdgesSeq`
* `Papers.arxiv_2501_04342.badEdges`
* `Papers.arxiv_2501_04342.closure_popularity_outNeighbors_sdiff_badEdges`
* `Papers.arxiv_2501_04342.badEdges_subset_closure_right`
* `Papers.arxiv_2501_04342.isBase_contract_badEdges`
* `Papers.arxiv_2501_04342.not_exists_bPathSystem_pathTer_subset_badEdges`
* `Papers.arxiv_2501_04342.card_bPathSystem_meet_badEdges_lt`
* `Papers.arxiv_2501_04342.card_inter_badEdges_lt_of_sdiff`
* `Papers.arxiv_2501_04342.card_petals_inter_badEdges_lt`

## Source correspondence

* `quasi_hindrance.tex`:
  * Section 4.3 (`Bad edges`, definitions of `A_n` and `A`): `badEdgesStep`, `badEdgesSeq`,
    `badEdges`.
  * Observation 4.5:
    `closure_popularity_outNeighbors_sdiff_badEdges`.
  * Observation 4.6: `badEdges_subset_closure_right`,
    `isBasis_right_inter_badEdges`, `isBase_contract_badEdges`.
  * Lemma 4.7 and Claim 4.8:
    `not_exists_bPathSystem_pathTer_subset_badEdges`, `card_bPathSystem_meet_badEdges_lt`,
    `card_inter_badEdges_lt_of_sdiff`.
  * Lemma 4.9 and Claim 4.10:
    `card_petals_inter_badEdges_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open Cardinal Ordinal Order Set
open scoped Matroid

universe u

namespace Papers.arxiv_2501_04342

section BadEdges

variable {α : Type u} {M N L : Matroid α} {I B_M B_N : Set α} {κ : Cardinal.{u}}

/-- At stage `n`, `badEdgesStep M B_M L A_n` consists of those `e ∈ M.E \ B_M` whose
uncompromised `M`-out-neighborhood `out_{D_M(B_M)}(e) \ A_n` does not span `e` in `L`. -/
def badEdgesStep (M : Matroid α) (B_M : Set α) (L : Matroid α) (S : Set α) : Set α :=
  {e ∈ M.E \ B_M | e ∉ L.closure (outNeighbors (auxDigraph M B_M) {e} \ S)}

lemma badEdgesStep_def (M : Matroid α) (B_M : Set α) (L : Matroid α) (S : Set α) :
    badEdgesStep M B_M L S =
      {e ∈ M.E \ B_M | e ∉ L.closure (outNeighbors (auxDigraph M B_M) {e} \ S)} := rfl

/-- Recursive sequence `A_n` of bad edges for `(M, N, B_M, B_N, L)`. -/
def badEdgesSeq (M N : Matroid α) (B_M B_N : Set α) (L : Matroid α) : ℕ → Set α
  | 0 => (B_M \ B_N) ∪ outNeighbors (auxDigraph N B_N) (B_M \ B_N)
  | n + 1 =>
    let A_n := badEdgesSeq M N B_M B_N L n; let S_n := badEdgesStep M B_M L A_n
    A_n ∪ S_n ∪ outNeighbors (auxDigraph N B_N) S_n

lemma badEdgesSeq_zero (M N : Matroid α) (B_M B_N : Set α) (L : Matroid α) :
    badEdgesSeq M N B_M B_N L 0 = (B_M \ B_N) ∪ outNeighbors (auxDigraph N B_N) (B_M \ B_N) := rfl

lemma badEdgesSeq_succ (M N : Matroid α) (B_M B_N : Set α) (L : Matroid α) (n : ℕ) :
    badEdgesSeq M N B_M B_N L (n + 1) =
      badEdgesSeq M N B_M B_N L n ∪ badEdgesStep M B_M L (badEdgesSeq M N B_M B_N L n) ∪
        outNeighbors (auxDigraph N B_N) (badEdgesStep M B_M L (badEdgesSeq M N B_M B_N L n)) := rfl

lemma mem_badEdges_succ_iff (M N : Matroid α) (B_M B_N : Set α) (L : Matroid α) (n : ℕ) (e : α) :
    e ∈ badEdgesSeq M N B_M B_N L (n + 1) ↔
      e ∈ badEdgesSeq M N B_M B_N L n ∨
        (e ∈ M.E \ B_M ∧
          e ∉ L.closure (outNeighbors (auxDigraph M B_M) {e} \ badEdgesSeq M N B_M B_N L n)) ∨
        e ∈ outNeighbors (auxDigraph N B_N) {x ∈ M.E \ B_M |
          x ∉ L.closure (outNeighbors (auxDigraph M B_M) {x} \ badEdgesSeq M N B_M B_N L n)} := by
  rw [badEdgesSeq_succ, union_assoc]; rfl

/-- The set `A := ⋃ n, A_n` of all bad edges. -/
def badEdges (M N : Matroid α) (B_M B_N : Set α) (L : Matroid α) : Set α :=
  ⋃ n, badEdgesSeq M N B_M B_N L n

lemma badEdges_def (M N : Matroid α) (B_M B_N : Set α) (L : Matroid α) :
    badEdges M N B_M B_N L = ⋃ n, badEdgesSeq M N B_M B_N L n := rfl

lemma badEdgesSeq_mono (M N : Matroid α) (B_M B_N : Set α) (L : Matroid α) :
    Monotone (badEdgesSeq M N B_M B_N L) :=
  monotone_nat_of_le_succ fun n ↦ by rw [badEdgesSeq_succ, union_assoc]; exact subset_union_left

lemma badEdgesSeq_subset_badEdges (M N : Matroid α) (B_M B_N : Set α) (L : Matroid α) (n : ℕ) :
    badEdgesSeq M N B_M B_N L n ⊆ badEdges M N B_M B_N L :=
  subset_iUnion (badEdgesSeq M N B_M B_N L) n

lemma sdiff_right_subset_badEdgesSeq_zero (M N : Matroid α) (B_M B_N : Set α) (L : Matroid α) :
    B_M \ B_N ⊆ badEdgesSeq M N B_M B_N L 0 := by rw [badEdgesSeq_zero]; exact subset_union_left

lemma sdiff_right_subset_badEdges (M N : Matroid α) (B_M B_N : Set α) (L : Matroid α) :
    B_M \ B_N ⊆ badEdges M N B_M B_N L :=
  (sdiff_right_subset_badEdgesSeq_zero M N B_M B_N L).trans
    (badEdgesSeq_subset_badEdges M N B_M B_N L 0)

lemma badEdgesSeq_subset_ground (hE : M.E = N.E) (hBM : B_M ⊆ M.E) (hBN : B_N ⊆ N.E)
    (L : Matroid α) (n : ℕ) : badEdgesSeq M N B_M B_N L n ⊆ M.E := by
  induction n with
  | zero =>
    rw [badEdgesSeq_zero]; refine union_subset (sdiff_subset.trans hBM) fun x hx ↦ ?_
    obtain ⟨_, _, _, _, hxC, hne⟩ := mem_outNeighbors_iff.mp hx
    exact hE ▸ hBN ((N.fundCircuit_subset_insert _ B_N hxC).resolve_left hne)
  | succ n ih =>
    rw [badEdgesSeq_succ]; refine union_subset (union_subset ih fun _ hx ↦ hx.1.1) fun x hx ↦ ?_
    obtain ⟨_, _, _, _, hxC, hne⟩ := mem_outNeighbors_iff.mp hx
    exact hE ▸ hBN ((N.fundCircuit_subset_insert _ B_N hxC).resolve_left hne)

lemma badEdges_subset_ground (hE : M.E = N.E) (hBM : B_M ⊆ M.E) (hBN : B_N ⊆ N.E)
    (L : Matroid α) : badEdges M N B_M B_N L ⊆ M.E :=
  iUnion_subset (badEdgesSeq_subset_ground hE hBM hBN L)

private lemma outNeighbors_auxDigraph_badEdgesSeq_subset (M N : Matroid α)
    (B_M B_N : Set α) (L : Matroid α) (n : ℕ) :
    outNeighbors (auxDigraph N B_N) (badEdgesSeq M N B_M B_N L n) ⊆
      badEdgesSeq M N B_M B_N L n := by
  induction n with
  | zero =>
    intro x hx; obtain ⟨hx_not, y, hy0, hyN, hxC, hxy⟩ := mem_outNeighbors_iff.mp hx
    rw [badEdgesSeq_zero] at hy0 ⊢
    rcases hy0 with hy | hy
    · exact Or.inr (mem_outNeighbors_iff.mpr ⟨fun h ↦ hx_not (Or.inl h), y, hy, hyN, hxC, hxy⟩)
    · obtain ⟨_, _, _, _, hyC, hyz⟩ := mem_outNeighbors_iff.mp hy
      exact False.elim (hyN.2 ((N.fundCircuit_subset_insert _ B_N hyC).resolve_left hyz))
  | succ n ih =>
    intro x hx; obtain ⟨hx_not, y, hyn1, hyN, hxC, hxy⟩ := mem_outNeighbors_iff.mp hx
    rw [badEdgesSeq_succ] at hyn1 ⊢
    rcases hyn1 with (hyn | hySn) | hyOut
    · exact Or.inl (Or.inl (ih (mem_outNeighbors_iff.mpr
        ⟨fun h ↦ hx_not (Or.inl (Or.inl h)), y, hyn, hyN, hxC, hxy⟩)))
    · by_cases hxSn : x ∈ badEdgesStep M B_M L (badEdgesSeq M N B_M B_N L n)
      · exact Or.inl (Or.inr hxSn)
      · exact Or.inr (mem_outNeighbors_iff.mpr ⟨hxSn, y, hySn, hyN, hxC, hxy⟩)
    · obtain ⟨_, _, _, _, hyC, hyz⟩ := mem_outNeighbors_iff.mp hyOut
      exact False.elim (hyN.2 ((N.fundCircuit_subset_insert _ B_N hyC).resolve_left hyz))

private lemma outNeighbors_auxDigraph_badEdges_subset (M N : Matroid α)
    (B_M B_N : Set α) (L : Matroid α) :
    outNeighbors (auxDigraph N B_N) (badEdges M N B_M B_N L) ⊆ badEdges M N B_M B_N L := by
  intro x hx; obtain ⟨hx_not, y, hyA, harc⟩ := mem_outNeighbors_iff.mp hx
  obtain ⟨n, hyn⟩ := mem_iUnion.mp hyA
  exact mem_iUnion.mpr ⟨n, outNeighbors_auxDigraph_badEdgesSeq_subset M N B_M B_N L n
    (mem_outNeighbors_iff.mpr ⟨fun h ↦ hx_not (mem_iUnion.mpr ⟨n, h⟩), y, hyn, harc⟩)⟩

/-- Every edge `e ∈ M.E \ (B_M ∪ A)` is spanned in `L` by its uncompromised `M`-out-neighbors
`out_{D_M(B_M)}(e) \ A`. -/
theorem closure_popularity_outNeighbors_sdiff_badEdges [M.Finitary] (hBM : M.IsBase B_M)
    {e : α} (he : e ∈ M.E \ (B_M ∪ badEdges M N B_M B_N L)) :
    e ∈ L.closure (outNeighbors (auxDigraph M B_M) {e} \ badEdges M N B_M B_N L) := by
  let F : Set α := outNeighbors (auxDigraph M B_M) {e}; let A : Set α := badEdges M N B_M B_N L
  have hex_n : ∀ S ⊆ A, S.Finite → ∃ n : ℕ, S ⊆ badEdgesSeq M N B_M B_N L n := by
    intro S hSA hSfin; induction S, hSfin using Set.Finite.induction_on with
    | empty => exact ⟨0, empty_subset _⟩
    | @insert x T _ _ ih =>
      obtain ⟨n₁, hn₁⟩ := ih (subset_trans (subset_insert x T) hSA)
      obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp (hSA (mem_insert x T))
      exact ⟨max n₁ n₂, insert_subset (badEdgesSeq_mono M N B_M B_N L (le_max_right n₁ n₂) hn₂)
        (hn₁.trans (badEdgesSeq_mono M N B_M B_N L (le_max_left n₁ n₂)))⟩
  obtain ⟨n, hn⟩ := hex_n (F ∩ A) inter_subset_right
    ((outNeighbors_auxDigraph_finite hBM (finite_singleton e)).inter_of_left A)
  have hsdiff : F \ badEdgesSeq M N B_M B_N L n = F \ A := by
    ext x; simp only [mem_sdiff]
    exact ⟨fun ⟨hxF, hxn⟩ ↦ ⟨hxF, fun hxA ↦ hxn (hn ⟨hxF, hxA⟩)⟩,
      fun ⟨hxF, hxA⟩ ↦ ⟨hxF, fun hxn ↦ hxA (badEdgesSeq_subset_badEdges M N B_M B_N L n hxn)⟩⟩
  by_contra hnot; rw [← hsdiff] at hnot
  exact he.2 (Or.inr (badEdgesSeq_subset_badEdges M N B_M B_N L (n + 1)
    (by rw [badEdgesSeq_succ]; exact Or.inl (Or.inr ⟨⟨he.1, fun h ↦ he.2 (Or.inl h)⟩, hnot⟩))))

/-- Every bad edge is `N`-spanned by `A ∩ B_N`. -/
theorem badEdges_subset_closure_right (hE : M.E = N.E) (hBM : B_M ⊆ M.E) (hBN : N.IsBase B_N) :
    badEdges M N B_M B_N L ⊆ N.closure (badEdges M N B_M B_N L ∩ B_N) := by
  let A := badEdges M N B_M B_N L; intro e heA
  by_cases heBN : e ∈ B_N
  · exact N.mem_closure_of_mem' ⟨heA, heBN⟩ (hBN.subset_ground heBN)
  · have heN : e ∈ N.E := hE ▸ badEdges_subset_ground hE hBM hBN.subset_ground L heA
    have hcirc : N.IsCircuit (N.fundCircuit e B_N) := hBN.fundCircuit_isCircuit heN heBN
    have hsub : N.fundCircuit e B_N \ {e} ⊆ A ∩ B_N := fun x hx ↦ by
      have hxBN : x ∈ B_N := (N.fundCircuit_subset_insert e B_N hx.1).resolve_left hx.2
      by_cases hxA : x ∈ A
      · exact ⟨hxA, hxBN⟩
      · exact ⟨outNeighbors_auxDigraph_badEdges_subset M N B_M B_N L
          (mem_outNeighbors_iff.mpr ⟨hxA, e, heA, ⟨heN, heBN⟩, hx.1, hx.2⟩), hxBN⟩
    exact N.closure_subset_closure hsub
      (hcirc.mem_closure_sdiff_singleton_of_mem (N.mem_fundCircuit e B_N))

/-- `B_N ∩ A` is a basis of `A` in `N`. -/
theorem isBasis_right_inter_badEdges (hE : M.E = N.E) (hBM : B_M ⊆ M.E) (hBN : N.IsBase B_N) :
    N.IsBasis (B_N ∩ badEdges M N B_M B_N L) (badEdges M N B_M B_N L) :=
  (hBN.indep.subset inter_subset_left).isBasis_of_subset_of_subset_closure inter_subset_right
    (inter_comm _ _ ▸ badEdges_subset_closure_right hE hBM hBN)

/-- `B_N \ A` is a base of `N ／ A`. -/
theorem isBase_contract_badEdges (hE : M.E = N.E) (hBM : B_M ⊆ M.E) (hBN : N.IsBase B_N) :
    (N ／ badEdges M N B_M B_N L).IsBase (B_N \ badEdges M N B_M B_N L) := by
  have hcon := hBN.isBasis_ground.contract_isBasis
    (isBasis_right_inter_badEdges (L := L) hE hBM hBN) (by rw [sdiff_union_inter]; exact hBN.indep)
  rwa [← Matroid.contract_ground, Matroid.isBasis_ground_iff] at hcon

private lemma getLast?_take_succ {P : List α} {k : ℕ} (hk : k < P.length) :
    (P.take (k + 1)).getLast? = some P[k] := by
  have hlen : (P.take (k + 1)).length = k + 1 := List.length_take_of_le (Nat.succ_le_of_lt hk)
  have hne : P.take (k + 1) ≠ [] := by rw [← List.length_pos_iff_ne_nil, hlen]; omega
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]; congr 1
  rw [List.getElem_take]; congr 1; omega

private lemma le_card_range_of_lt_fibers {X Y : Type u} {κ : Cardinal.{u}} (hκ_reg : κ.IsRegular)
    (hX : κ ≤ #X) (f : X → Y) (hfib : ∀ y ∈ Set.range f, #{x : X | f x = y} < κ) :
    κ ≤ #(Set.range f) := by
  by_contra! hlt
  have hcov : (univ : Set X) ⊆ ⋃ y ∈ Set.range f, {x : X | f x = y} :=
    fun x _ ↦ mem_biUnion ⟨x, rfl⟩ rfl
  exact ((card_biUnion_lt_iff_forall_of_isRegular hκ_reg hlt).mpr hfib).not_ge
    ((mk_univ.symm ▸ hX).trans (mk_le_mk_of_subset hcov))

private lemma le_card_range_of_outNeighbors_finite {X Y : Type u} {κ : Cardinal.{u}}
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ) {S : Set X} (hS : κ ≤ #S)
    {D : Set (α × α)} (φ : Y → α) (hfin : ∀ y : Y, (outNeighbors D {φ y}).Finite)
    (fn : S → Y) (g : S → α) (hginj : Function.Injective g)
    (hmem : ∀ x : S, g x ∈ outNeighbors D {φ (fn x)}) : κ ≤ #(Set.range fn) := by
  refine le_card_range_of_lt_fibers hκ_reg hS fn fun y _ ↦ ?_
  let h : {x : S | fn x = y} → outNeighbors D {φ y} := fun x ↦
    ⟨g x.1, by have hm := hmem x.1; rw [show fn x.1 = y from x.2] at hm; exact hm⟩
  have hle : #{x : S | fn x = y} ≤ #(outNeighbors D {φ y}) :=
    mk_le_of_injective (f := h) fun _ _ heq ↦ Subtype.ext (hginj (congrArg Subtype.val heq))
  exact hle.trans_lt ((hfin y).lt_aleph0.trans hκ_unc)

private lemma exists_bPathSystem_take_of_meet {Ps Ps' : Set (List α)} {S : Set α}
    (hPs : IsBPathSystem M N B_M B_N κ Ps) (hsub : Ps' ⊆ Ps) (hcard : #Ps' = κ)
    (hmeet : ∀ P ∈ Ps', ¬ Disjoint (listVertices P) S) :
    ∃ Qs : Set (List α), IsBPathSystem M N B_M B_N κ Qs ∧ pathTer Qs ⊆ S ∧
      ∀ Q ∈ Qs, ∃ P ∈ Ps', listVertices Q ⊆ listVertices P := by
  classical
  have hex : ∀ P ∈ Ps', ∃ k : {k : ℕ // k < P.length}, P[k.1] ∈ S := fun P hP ↦ by
    obtain ⟨x, hxP, hxS⟩ := Set.not_disjoint_iff.mp (hmeet P hP)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (mem_listVertices_iff.mp hxP)
    exact ⟨⟨k, hk⟩, hxS⟩
  choose idx hidx using hex; let pref : Ps' → List α := fun P ↦ P.1.take ((idx P.1 P.2).1 + 1)
  have hinj : Function.Injective pref := fun ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ heq ↦ by
    by_contra hne
    have hmem₁ : P₁[(idx P₁ h₁).1]'(idx P₁ h₁).2 ∈ listVertices (pref ⟨P₁, h₁⟩) :=
      mem_listVertices_iff.mpr (List.mem_of_getLast? (getLast?_take_succ (idx P₁ h₁).2))
    exact (hPs.pairwiseDisjoint (hsub h₁) (hsub h₂) (fun h ↦ hne (Subtype.ext h))).le_bot
      ⟨listVertices_take_subset P₁ _ hmem₁, listVertices_take_subset P₂ _ (heq ▸ hmem₁)⟩
  have hcard_eq : #(Set.range pref) = #Ps' := by simpa using Cardinal.mk_range_eq_of_injective hinj
  refine ⟨Set.range pref, ⟨?_, ?_, hcard_eq.trans hcard⟩, ?_, ?_⟩
  · rintro _ ⟨⟨P, hP⟩, rfl⟩; exact (hPs.isBPath (hsub hP)).take_succ _
  · rintro _ ⟨⟨P₁, h₁⟩, rfl⟩ _ ⟨⟨P₂, h₂⟩, rfl⟩ hne
    exact (hPs.pairwiseDisjoint (hsub h₁) (hsub h₂)
      (fun h ↦ hne (congrArg pref (Subtype.ext h)))).mono
      (listVertices_take_subset P₁ _) (listVertices_take_subset P₂ _)
  · intro x hx; obtain ⟨_, ⟨⟨P, hP⟩, rfl⟩, hlast⟩ := mem_pathTer_iff.mp hx
    have heq := (getLast?_take_succ (idx P hP).2).symm.trans hlast
    rw [Option.some.injEq] at heq; exact heq ▸ hidx P hP
  · rintro _ ⟨⟨P, hP⟩, rfl⟩; exact ⟨P, hP, listVertices_take_subset P _⟩

private lemma exists_bPathSystem_append_of_inj {Ps : Set (List α)} {V_avoid : Set α}
    (hPs : IsBPathSystem M N B_M B_N κ Ps) (havoid : ∀ P ∈ Ps, Disjoint (listVertices P) V_avoid)
    {ι : Type u} {T : Set ι} (hT_card : #T = κ) (pof : T → List α) (vof : T → α)
    (hpof_mem : ∀ t : T, pof t ∈ Ps) (hpof_inj : Function.Injective pof)
    (hvof_mem : ∀ t : T, vof t ∈ V_avoid) (hvof_inj : Function.Injective vof)
    (harc : ∀ t : T, ((pof t).getLast (hPs.isBPath (hpof_mem t)).nonempty, vof t) ∈
      pairDigraph M N B_M B_N) :
    IsBPathSystem M N B_M B_N κ (Set.range (fun t : T ↦ pof t ++ [vof t])) ∧
      pathTer (Set.range (fun t : T ↦ pof t ++ [vof t])) ⊆ Set.range vof := by
  let extP : T → List α := fun t ↦ pof t ++ [vof t]
  have hinj : Function.Injective extP := fun t₁ t₂ heq ↦ by
    have h1 : (pof t₁ ++ [vof t₁]).getLast? = some (vof t₁) := by simp
    have h2 : (pof t₂ ++ [vof t₂]).getLast? = some (vof t₂) := by simp
    dsimp only [extP] at heq; rw [heq] at h1
    exact hvof_inj (Option.some.inj (h1.symm.trans h2))
  have hcard_eq : #(Set.range extP) = #T := by simpa using Cardinal.mk_range_eq_of_injective hinj
  refine ⟨⟨?_, ?_, hcard_eq.trans hT_card⟩, fun x hx ↦ ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (hPs.isBPath (hpof_mem t)).append_singleton
      ((havoid _ (hpof_mem t)).notMem_of_mem_right (hvof_mem t)) (harc t)
  · rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ hne
    have ht_ne : t₁ ≠ t₂ := fun h ↦ hne (congrArg extP h)
    rw [Function.onFun, listVertices_append_singleton, listVertices_append_singleton,
      Set.disjoint_insert_left, Set.disjoint_insert_right, mem_insert_iff, not_or]
    exact ⟨⟨fun h ↦ ht_ne (hvof_inj h), (havoid _ (hpof_mem t₂)).notMem_of_mem_right (hvof_mem t₁)⟩,
      (havoid _ (hpof_mem t₁)).notMem_of_mem_right (hvof_mem t₂),
      hPs.pairwiseDisjoint (hpof_mem t₁) (hpof_mem t₂) (fun h ↦ ht_ne (hpof_inj h))⟩
  · obtain ⟨_, ⟨t, rfl⟩, hlast⟩ := mem_pathTer_iff.mp hx
    have h1 : (pof t ++ [vof t]).getLast? = some (vof t) := by simp
    exact ⟨t, Option.some.inj (h1.symm.trans hlast)⟩

/-- If no `b`-path-system terminates inside `S`, then any `b`-path-system meets `S` in strictly
fewer than `κ` paths. -/
lemma card_bPathSystem_meet_lt_of_not_exists {S : Set α}
    (hno : ¬ ∃ Qs : Set (List α), IsBPathSystem M N B_M B_N κ Qs ∧ pathTer Qs ⊆ S)
    {Ps : Set (List α)} (hPs : IsBPathSystem M N B_M B_N κ Ps) :
    #{P ∈ Ps | ¬ Disjoint (listVertices P) S} < κ := by
  by_contra! hge
  obtain ⟨Qs, hQs, hQs_ter, _⟩ := exists_bPathSystem_take_of_meet hPs (sep_subset _ _)
    (le_antisymm ((mk_le_mk_of_subset (sep_subset _ _)).trans_eq hPs.card) hge) (fun _ hP ↦ hP.2)
  exact hno ⟨Qs, hQs, hQs_ter⟩

/-- No `b`-path-system terminates in `badEdges`. -/
theorem not_exists_bPathSystem_pathTer_subset_badEdges [M.Finitary] [N.Finitary]
    (hBM : M.IsBase B_M) (hBN : N.IsBase B_N) (hBNI : B_M ∩ B_N ⊆ I)
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hJ_lt : #(B_M \ B_N : Set α) < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α)) :
    ¬ ∃ Ps : Set (List α), IsBPathSystem M N B_M B_N κ Ps ∧
      pathTer Ps ⊆ badEdges M N B_M B_N
        (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card) := by
  classical
  let L := popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card
  let A_seq := badEdgesSeq M N B_M B_N L
  have hno_seq : ∀ n : ℕ, ¬ ∃ Ps : Set (List α), IsBPathSystem M N B_M B_N κ Ps ∧
      pathTer Ps ⊆ A_seq n := by
    intro n; induction n with
    | zero =>
      rintro ⟨Ps, hPs, hsub⟩
      have hOut_sub : outNeighbors (auxDigraph N B_N) (B_M \ B_N) ⊆
          ⋃ e ∈ (B_M \ B_N), outNeighbors (auxDigraph N B_N) {e} := fun x hx ↦ by
        obtain ⟨_, e, he, harc⟩ := mem_outNeighbors_iff.mp hx
        exact mem_biUnion he (mem_outNeighbors_iff.mpr
          ⟨fun h ↦ harc.2.2 (mem_singleton_iff.mp h), e, rfl, harc⟩)
      have hOut_lt : #(outNeighbors (auxDigraph N B_N) (B_M \ B_N)) < κ :=
        (mk_le_mk_of_subset hOut_sub).trans_lt
          ((card_biUnion_lt_iff_forall_of_isRegular hκ_reg hJ_lt).mpr fun e _ ↦
            (outNeighbors_auxDigraph_finite hBN (finite_singleton e)).lt_aleph0.trans hκ_unc)
      have hA0_lt : #(A_seq 0) < κ := by
        dsimp only [A_seq]; rw [badEdgesSeq_zero]
        exact (mk_union_le _ _).trans_lt (add_lt_of_lt hκ_unc.le hJ_lt hOut_lt)
      exact hA0_lt.not_ge (hPs.card_pathTer_eq.symm.trans_le (mk_le_mk_of_subset hsub))
    | succ n ih =>
      rintro ⟨Ps, hPs, hsub⟩
      let Ps₁ := Ps \ {P ∈ Ps | ¬ Disjoint (listVertices P) (A_seq n)}
      have hPs₁ : IsBPathSystem M N B_M B_N κ Ps₁ :=
        hPs.sdiff_of_card_lt hκ_unc.le (card_bPathSystem_meet_lt_of_not_exists ih hPs)
      have hPs₁_avoids : ∀ P ∈ Ps₁, Disjoint (listVertices P) (A_seq n) :=
        fun _ hP ↦ not_not.mp fun h ↦ hP.2 ⟨hP.1, h⟩
      let S_n := badEdgesStep M B_M L (A_seq n)
      have hex_Sn_sys : ∃ Ps₂ : Set (List α), IsBPathSystem M N B_M B_N κ Ps₂ ∧
          (∀ P ∈ Ps₂, Disjoint (listVertices P) (A_seq n)) ∧ pathTer Ps₂ ⊆ S_n := by
        let Ps_hitSn := {P ∈ Ps₁ | ¬ Disjoint (listVertices P) S_n}
        by_cases hcase : κ ≤ #Ps_hitSn
        · obtain ⟨Ps₂, hPs₂, hPs₂_ter, hPs₂_sub⟩ := exists_bPathSystem_take_of_meet hPs₁
            (sep_subset _ _) (le_antisymm ((mk_le_mk_of_subset (sep_subset _ _)).trans_eq hPs₁.card)
              hcase) (fun _ h ↦ h.2)
          exact ⟨Ps₂, hPs₂, fun Q hQ ↦
            let ⟨P, hP, hQP⟩ := hPs₂_sub Q hQ; (hPs₁_avoids P hP.1).mono_left hQP, hPs₂_ter⟩
        · rw [not_le] at hcase; let Ps₁' := Ps₁ \ Ps_hitSn
          have hPs₁' : IsBPathSystem M N B_M B_N κ Ps₁' := hPs₁.sdiff_of_card_lt hκ_unc.le hcase
          have hPs₁'_avoids_Sn : ∀ P ∈ Ps₁', Disjoint (listVertices P) S_n :=
            fun _ hP ↦ not_not.mp fun h ↦ hP.2 ⟨hP.1, h⟩
          have hext : ∀ P : Ps₁', ∃ f ∈ S_n,
              (P.1.getLast (hPs₁'.isBPath P.2).nonempty, f) ∈ revDigraph (auxDigraph N B_N) ∧
                f ∉ A_seq n := by
            intro ⟨P, hP⟩; let e := P.getLast (hPs₁'.isBPath hP).nonempty
            have he_mem_V : e ∈ listVertices P :=
              mem_listVertices_iff.mpr (List.getLast_mem (hPs₁'.isBPath hP).nonempty)
            have he_not_An : e ∉ A_seq n := (hPs₁_avoids P hP.1).notMem_of_mem_left he_mem_V
            have he_not_Sn : e ∉ S_n := (hPs₁'_avoids_Sn P hP).notMem_of_mem_left he_mem_V
            have he_An1 : e ∈ A_seq (n + 1) := hsub (mem_pathTer_iff.mpr
              ⟨P, hP.1.1, List.getLast?_eq_some_getLast (hPs₁'.isBPath hP).nonempty⟩)
            have he_out : e ∈ outNeighbors (auxDigraph N B_N) S_n := by
              change e ∈ badEdgesSeq M N B_M B_N L (n + 1) at he_An1
              rw [badEdgesSeq_succ] at he_An1
              exact he_An1.elim (fun h ↦ (h.elim he_not_An he_not_Sn).elim) id
            obtain ⟨_, f, hfSn, harc⟩ := mem_outNeighbors_iff.mp he_out
            refine ⟨f, hfSn, mem_revDigraph_iff.mpr harc, fun hfAn ↦ ?_⟩
            by_cases hef : f = e
            · exact he_not_An (hef ▸ hfAn)
            · exact he_not_An (outNeighbors_auxDigraph_badEdgesSeq_subset M N B_M B_N L n
                (mem_outNeighbors_iff.mpr ⟨he_not_An, f, hfAn, harc⟩))
          choose fn hfn_Sn hfn_arc hfn_not_An using hext; let T := Set.range fn
          have hT_card : #T = κ := le_antisymm (mk_range_le.trans_eq hPs₁'.card)
            (le_card_range_of_outNeighbors_finite hκ_reg hκ_unc hPs₁'.card.ge id
              (fun y ↦ outNeighbors_auxDigraph_finite hBN (finite_singleton y)) fn
              (fun P ↦ P.1.getLast (hPs₁'.isBPath P.2).nonempty)
              (fun ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ heq ↦ Subtype.ext (hPs₁'.getLast_injOn h₁ h₂ (by
                rw [List.getLast?_eq_some_getLast (hPs₁'.isBPath h₁).nonempty,
                  List.getLast?_eq_some_getLast (hPs₁'.isBPath h₂).nonempty]
                exact congrArg some heq)))
              fun P ↦ by
                have hrev := hfn_arc P; rw [mem_revDigraph_iff, Prod.swap_prod_mk] at hrev
                exact mem_outNeighbors_iff.mpr
                  ⟨fun h ↦ hrev.2.2 (mem_singleton_iff.mp h), fn P, rfl, hrev⟩)
          choose pick hpick using (fun f (hf : f ∈ T) ↦ mem_range.mp hf : ∀ f ∈ T, ∃ P, fn P = f)
          have hpick_inj : Function.Injective (fun f : T ↦ (pick f.1 f.2).1) :=
            fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq ↦ Subtype.ext
              ((hpick f₁ hf₁).symm.trans ((Subtype.ext heq : pick f₁ hf₁ = pick f₂ hf₂) ▸
                hpick f₂ hf₂))
          obtain ⟨hPs₂, hPs₂_ter⟩ := exists_bPathSystem_append_of_inj hPs₁' hPs₁'_avoids_Sn
            hT_card (fun f ↦ (pick f.1 f.2).1) (fun f ↦ f.1) (fun f ↦ (pick f.1 f.2).2)
            hpick_inj (fun f ↦ by have h := hfn_Sn (pick f.1 f.2); rwa [hpick f.1 f.2] at h)
            Subtype.val_injective fun f ↦ by
              have harc := hfn_arc (pick f.1 f.2); rw [hpick f.1 f.2] at harc
              exact mem_pairDigraph_iff_mem.mpr (Or.inr harc)
          refine ⟨_, hPs₂, ?_, hPs₂_ter.trans ?_⟩
          · rintro _ ⟨f, rfl⟩; rw [listVertices_append_singleton, Set.disjoint_insert_left]
            have hnot := hfn_not_An (pick f.1 f.2); rw [hpick f.1 f.2] at hnot
            exact ⟨hnot, hPs₁_avoids _ (pick f.1 f.2).2.1⟩
          · rintro _ ⟨f, rfl⟩; have hSn := hfn_Sn (pick f.1 f.2); rwa [hpick f.1 f.2] at hSn
      obtain ⟨Ps₂, hPs₂, hPs₂_avoids, hPs₂_ter⟩ := hex_Sn_sys
      let H := pathTer Ps₂; have hH_sub : H ⊆ M.E \ B_M := fun e he ↦ (hPs₂_ter he).1
      have hmeet_An : ∀ e ∈ H, (outNeighbors (auxDigraph M B_M) {e} ∩ A_seq n).Nonempty := by
        intro e he; by_contra! hem
        have hsdiff : outNeighbors (auxDigraph M B_M) {e} \ A_seq n =
            outNeighbors (auxDigraph M B_M) {e} :=
          (disjoint_iff_inter_eq_empty.mpr hem).sdiff_eq_left
        have he_cl : e ∈ L.closure (outNeighbors (auxDigraph M B_M) {e}) := by
          rw [outNeighbors_auxDigraph_singleton (hH_sub he)]
          exact mem_popularityMatroid_closure_of_isCircuit hκ_reg hκ_unc hBN_card
            (hBM.fundCircuit_isCircuit (hH_sub he).1 (hH_sub he).2) (M.mem_fundCircuit e B_M)
        exact (hPs₂_ter he).2 (hsdiff.symm ▸ he_cl)
      let B' : Set α := outNeighbors (auxDigraph M B_M) H ∩ A_seq n
      have hB'_card : #B' < κ := by
        by_contra! hge
        have hex_P : ∀ f ∈ B', ∃ P : Ps₂,
            (P.1.getLast (hPs₂.isBPath P.2).nonempty, f) ∈ auxDigraph M B_M := fun f hf ↦ by
          obtain ⟨_, e, heH, harc⟩ := mem_outNeighbors_iff.mp hf.1
          obtain ⟨P, hP, hlast⟩ := mem_pathTer_iff.mp heH
          have heq : P.getLast (hPs₂.isBPath hP).nonempty = e := by
            rw [List.getLast?_eq_some_getLast (hPs₂.isBPath hP).nonempty,
              Option.some.injEq] at hlast
            exact hlast
          exact ⟨⟨P, hP⟩, heq.symm ▸ harc⟩
        choose Pof hPof_arc using hex_P
        let fn : B' → Ps₂ := fun f ↦ Pof f.1 f.2; let T : Set Ps₂ := Set.range fn
        have hT_card : #T = κ := le_antisymm ((mk_set_le T).trans_eq hPs₂.card)
          (le_card_range_of_outNeighbors_finite hκ_reg hκ_unc hge
            (fun P : Ps₂ ↦ P.1.getLast (hPs₂.isBPath P.2).nonempty)
            (fun P ↦ outNeighbors_auxDigraph_finite hBM
              (finite_singleton (P.1.getLast (hPs₂.isBPath P.2).nonempty)))
            fn (fun f ↦ f.1) (fun _ _ heq ↦ Subtype.ext heq) fun f ↦ by
              have harc := hPof_arc f.1 f.2
              exact mem_outNeighbors_iff.mpr
                ⟨fun h ↦ harc.2.2 (mem_singleton_iff.mp h), _, rfl, harc⟩)
        choose fof hfof using (fun P (hP : P ∈ T) ↦ mem_range.mp hP : ∀ P ∈ T, ∃ f, fn f = P)
        have hfof_inj : Function.Injective (fun P : T ↦ (fof P.1 P.2).1) :=
          fun ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ heq ↦ Subtype.ext
            ((hfof P₁ h₁).symm.trans ((Subtype.ext heq : fof P₁ h₁ = fof P₂ h₂) ▸ hfof P₂ h₂))
        obtain ⟨hQs, hQs_ter⟩ := exists_bPathSystem_append_of_inj hPs₂ hPs₂_avoids hT_card
          (fun P ↦ P.1.1) (fun P ↦ (fof P.1 P.2).1) (fun P ↦ P.1.2)
          (fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ Subtype.ext (Subtype.ext heq))
          (fun P ↦ (fof P.1 P.2).2.2) hfof_inj fun P ↦ by
            have hlast_eq : P.1.1.getLast (hPs₂.isBPath P.1.2).nonempty =
                (fn (fof P.1 P.2)).1.getLast (hPs₂.isBPath (fn (fof P.1 P.2)).2).nonempty := by
              congr 1; exact (congrArg Subtype.val (hfof P.1 P.2)).symm
            rw [hlast_eq]; exact mem_pairDigraph_iff_mem.mpr (Or.inl (hPof_arc _ (fof P.1 P.2).2))
        exact ih ⟨_, hQs, hQs_ter.trans (by rintro _ ⟨P, rfl⟩; exact (fof P.1 P.2).2.2)⟩
      have hmeet_fund : ∀ e ∈ H, (M.fundCircuit e B_M ∩ B').Nonempty := fun e he ↦ by
        obtain ⟨x, hxOut, hxAn⟩ := hmeet_An e he
        rw [outNeighbors_auxDigraph_singleton (hH_sub he)] at hxOut
        refine ⟨x, hxOut.1, mem_outNeighbors_iff.mpr ⟨fun hxH ↦ ?_, e, he, hH_sub he, hxOut⟩, hxAn⟩
        exact (hH_sub hxH).2 ((M.fundCircuit_subset_insert e B_M hxOut.1).resolve_left hxOut.2)
      obtain ⟨eStar, Ds, K, heStarH, hDs, hDs_card, hDs_circ, hDs_sub, heStarK, hK_sub⟩ :=
        exists_deltaSystem_isCircuit_of_inter_lt hκ_reg hκ_unc hBM hH_sub hPs₂.card_pathTer_eq
          hB'_card hmeet_fund
      have hDs' := hDs.sdiff_of_card_lt hκ_unc.le hDs_card
        (card_petals_inter_lt_of_isDeltaSystem hDs hB'_card)
      let Ds' := Ds \ {C ∈ Ds | ((C \ K) ∩ B').Nonempty}
      have hDs'_sub : ∀ C ∈ Ds', C \ K ⊆ I ∪ H := fun C hC x hx ↦ by
        obtain ⟨e, heH, hxC⟩ := mem_iUnion₂.mp (hDs_sub (subset_sUnion_of_mem hC.1 hx.1))
        by_cases hxe : x = e
        · exact Or.inr (hxe ▸ heH)
        · have hxBM : x ∈ B_M := (M.fundCircuit_subset_insert e B_M hxC).resolve_left hxe
          by_cases hxI : x ∈ I
          · exact Or.inl hxI
          · have hxAn : x ∈ A_seq n := badEdgesSeq_mono M N B_M B_N L (Nat.zero_le n)
              (sdiff_right_subset_badEdgesSeq_zero M N B_M B_N L
                ⟨hxBM, fun hxBN ↦ hxI (hBNI ⟨hxBM, hxBN⟩)⟩)
            exact False.elim (hC.2 ⟨hC.1, x, hx, mem_outNeighbors_iff.mpr
              ⟨fun hxH ↦ (hH_sub hxH).2 hxBM, e, heH, hH_sub heH, hxC, hxe⟩, hxAn⟩)
      have hK_pop : IsPopular M N I B_M B_N κ K :=
        ⟨⟨eStar, heStarK⟩, Ps₂, Ds', hPs₂, hDs'.1, hDs'.2, fun C hC ↦ hDs_circ C hC.1, hDs'_sub⟩
      have hK_sdiff_sub : K \ {eStar} ⊆ outNeighbors (auxDigraph M B_M) {eStar} \ A_seq n := by
        intro x ⟨hxK, hxe⟩; have hxF := hK_sub hxK
        refine ⟨by rw [outNeighbors_auxDigraph_singleton (hH_sub heStarH)]; exact ⟨hxF.1, hxe⟩,
          fun hxAn ↦ hxF.2 ⟨mem_outNeighbors_iff.mpr ⟨fun hxH ↦ ?_,
            eStar, heStarH, hH_sub heStarH, hxF.1, hxe⟩, hxAn⟩⟩
        exact (hH_sub hxH).2 ((M.fundCircuit_subset_insert eStar B_M hxF.1).resolve_left hxe)
      exact (hPs₂_ter heStarH).2 (L.closure_subset_closure hK_sdiff_sub
        (mem_popularityMatroid_closure_of_isPopular hκ_reg hκ_unc hBN_card hK_pop heStarK))
  rintro ⟨Ps, hPs, hsub⟩
  have hcov : Ps ⊆ ⋃ n : ULift.{u} ℕ, {P ∈ Ps | ∃ e ∈ A_seq n.down, P.getLast? = some e} := by
    intro P hP
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hsub (mem_pathTer_iff.mpr
      ⟨P, hP, List.getLast?_eq_some_getLast (hPs.isBPath hP).nonempty⟩))
    exact mem_iUnion.mpr ⟨⟨n⟩, hP, _, hn, List.getLast?_eq_some_getLast (hPs.isBPath hP).nonempty⟩
  have hex_n : ∃ n : ULift.{u} ℕ,
      κ ≤ #{P ∈ Ps | ∃ e ∈ A_seq n.down, P.getLast? = some e} := by
    by_contra! hlt
    exact ((card_iUnion_lt_iff_forall_of_isRegular hκ_reg
      (by simpa [mk_nat] using hκ_unc)).mpr hlt).not_ge
      (hPs.card.symm.trans_le (mk_le_mk_of_subset hcov))
  obtain ⟨⟨n⟩, hn⟩ := hex_n
  refine hno_seq n ⟨_, hPs.subset_card_eq (sep_subset _ _) hn, fun x hx ↦ ?_⟩
  obtain ⟨P, hP, hlast⟩ := mem_pathTer_iff.mp hx; obtain ⟨e, he, hlast'⟩ := hP.2
  rw [hlast, Option.some.injEq] at hlast'; exact hlast' ▸ he

/-- Every `b`-path-system meets `badEdges` in strictly fewer than `κ` paths. -/
theorem card_bPathSystem_meet_badEdges_lt [M.Finitary] [N.Finitary]
    (hBM : M.IsBase B_M) (hBN : N.IsBase B_N) (hBNI : B_M ∩ B_N ⊆ I)
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hJ_lt : #(B_M \ B_N : Set α) < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α))
    {Ps : Set (List α)} (hPs : IsBPathSystem M N B_M B_N κ Ps) :
    #{P ∈ Ps | ¬ Disjoint (listVertices P)
      (badEdges M N B_M B_N (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card))} < κ :=
  card_bPathSystem_meet_lt_of_not_exists
    (not_exists_bPathSystem_pathTer_subset_badEdges hBM hBN hBNI hκ_reg hκ_unc hJ_lt hBN_card) hPs

/-- Fewer than `κ` edges in `B_N \ B_M` belong to `badEdges`. -/
theorem card_inter_badEdges_lt_of_sdiff [M.Finitary] [N.Finitary]
    (hBM : M.IsBase B_M) (hBN : N.IsBase B_N) (hBNI : B_M ∩ B_N ⊆ I)
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hJ_lt : #(B_M \ B_N : Set α) < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α)) :
    #((B_N \ B_M) ∩
      badEdges M N B_M B_N (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card) : Set α) <
        κ := by
  let A := badEdges M N B_M B_N (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card)
  by_contra! hge
  obtain ⟨S, hS_card⟩ := Cardinal.le_mk_iff_exists_set.mp hge; let T : Set α := Subtype.val '' S
  have hT_sub : T ⊆ (B_N \ B_M) ∩ A := Subtype.coe_image_subset _ S
  refine not_exists_bPathSystem_pathTer_subset_badEdges hBM hBN hBNI hκ_reg hκ_unc hJ_lt
    hBN_card ⟨(fun e ↦ [e]) '' T, ⟨?_, ?_, ?_⟩, fun x hx ↦ ?_⟩
  · rintro _ ⟨e, heT, rfl⟩; exact IsBPath.singleton (hT_sub heT).1
  · rintro _ ⟨e₁, _, rfl⟩ _ ⟨e₂, _, rfl⟩ hne
    rw [Function.onFun, listVertices_singleton, listVertices_singleton, disjoint_singleton]
    exact fun h ↦ hne (congrArg (fun x ↦ [x]) h)
  · rw [Cardinal.mk_image_eq (fun _ _ h ↦ List.singleton_inj.mp h),
      Cardinal.mk_image_eq Subtype.val_injective, hS_card]
  · obtain ⟨_, ⟨e, heT, rfl⟩, hlast⟩ := mem_pathTer_iff.mp hx
    rw [List.getLast?_singleton, Option.some.injEq] at hlast; exact hlast ▸ (hT_sub heT).2

/-- For any popular set `K` witnessed by `Ps` and `Ds`, strictly fewer than `κ` petals of `Ds` meet
`badEdges`. -/
theorem card_petals_inter_badEdges_lt [M.Finitary] [N.Finitary]
    (hBM : M.IsBase B_M) (hBN : N.IsBase B_N) (hIBM : I ⊆ B_M) (hBNI : B_M ∩ B_N ⊆ I)
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hJ_lt : #(B_M \ B_N : Set α) < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α))
    {K : Set α} (hK_ne : K.Nonempty) {Ps : Set (List α)} {Ds : Set (Set α)}
    (hPs : IsBPathSystem M N B_M B_N κ Ps) (hDs : IsDeltaSystem Ds K) (hDs_card : #Ds = κ)
    (hDs_circ : ∀ C ∈ Ds, M.IsCircuit C) (hDs_sub : ∀ C ∈ Ds, C \ K ⊆ I ∪ pathTer Ps) :
    #{C ∈ Ds | ((C \ K) ∩ badEdges M N B_M B_N
      (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card)).Nonempty} < κ := by
  classical
  let A := badEdges M N B_M B_N (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card)
  let Ps_bad := {P ∈ Ps | ¬ Disjoint (listVertices P) A}
  have hPs_bad_lt : #Ps_bad < κ :=
    card_bPathSystem_meet_badEdges_lt hBM hBN hBNI hκ_reg hκ_unc hJ_lt hBN_card hPs
  have hBadTer_lt : #(pathTer Ps_bad) < κ := card_pathTer_meet_lt hPs_bad_lt
  have hsub_ter : pathTer Ps ∩ A ⊆ pathTer Ps_bad := fun x ⟨hx, hxA⟩ ↦ by
    obtain ⟨P, hP, hlast⟩ := mem_pathTer_iff.mp hx
    exact mem_pathTer_iff.mpr ⟨P, ⟨hP, Set.not_disjoint_iff.mpr
      ⟨x, mem_listVertices_iff.mpr (List.mem_of_getLast? hlast), hxA⟩⟩, hlast⟩
  have hBadTer_A_lt : #(pathTer Ps ∩ A : Set α) < κ :=
    (mk_le_mk_of_subset hsub_ter).trans_lt hBadTer_lt
  let D₁ := {C ∈ Ds | ((C \ K) ∩ (pathTer Ps ∩ A)).Nonempty}
  let D₂ := {C ∈ Ds | ((C \ K) ∩ pathTer Ps_bad).Nonempty}
  by_contra! hge
  let D_hit := {C ∈ Ds | ((C \ K) ∩ A).Nonempty}; let D₃ := D_hit \ (D₁ ∪ D₂)
  have hD₃_card : #D₃ = κ := by
    have h_eq : #D_hit = κ :=
      le_antisymm ((mk_le_mk_of_subset (sep_subset _ _)).trans_eq hDs_card) hge
    have h12_lt : #(D₁ ∪ D₂ : Set (Set α)) < κ := (mk_union_le D₁ D₂).trans_lt (add_lt_of_lt
      hκ_unc.le (card_petals_inter_lt_of_isDeltaSystem hDs hBadTer_A_lt)
      (card_petals_inter_lt_of_isDeltaSystem hDs hBadTer_lt))
    exact (Cardinal.mk_sdiff_eq_left (Cardinal.aleph0_le_mk_set.mp (h_eq ▸ hκ_unc.le))
      (h_eq.symm ▸ h12_lt)).trans h_eq
  have hf_ex : ∀ C ∈ D₃, ∃ f, f ∈ (C \ K) ∩ I ∩ A := fun C hC ↦ by
    obtain ⟨f, hfCK, hfA⟩ := hC.1.2; refine ⟨f, ⟨hfCK, ?_⟩, hfA⟩; by_contra hfI
    exact hC.2 (Or.inl ⟨hC.1.1, f, hfCK, (hDs_sub C hC.1.1 hfCK).resolve_left hfI, hfA⟩)
  choose fof hfof using hf_ex
  choose eof heof_sdiff heof_fund using fun C : D₃ ↦ exists_mem_fundCircuit_of_isCircuit
    (hDs_circ C.1 C.2.1.1) hBM (hfof C.1 C.2).1.1.1 (hIBM (hfof C.1 C.2).1.2)
  have hK_fin : K.Finite := IsPopular.finite ⟨hK_ne, Ps, Ds, hPs, hDs, hDs_card, hDs_circ, hDs_sub⟩
    hκ_reg.pos
  let D_K : Set D₃ := {C | eof C ∈ K}
  have hD_K_fin : D_K.Finite := by
    let g : D_K → outNeighbors (auxDigraph M B_M) K := fun C ↦
      ⟨fof C.1.1 C.1.2, mem_outNeighbors_iff.mpr ⟨(hfof C.1.1 C.1.2).1.1.2, eof C.1, C.2,
        mem_auxDigraph_iff.mpr ⟨⟨(hDs_circ C.1.1 C.1.2.1.1).subset_ground (heof_sdiff C.1).1,
          (heof_sdiff C.1).2⟩, heof_fund C.1, fun heq ↦ by
            have hfe : fof C.1.1 C.1.2 = eof C.1 := mem_singleton_iff.mp heq
            exact (heof_sdiff C.1).2 (hfe ▸ hIBM (hfof C.1.1 C.1.2).1.2)⟩⟩⟩
    have hg_inj : Function.Injective g := fun ⟨C₁, _⟩ ⟨C₂, _⟩ heq ↦ by
      by_contra hne
      have hCne : C₁.1 ≠ C₂.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
      have hfeq : fof C₁.1 C₁.2 = fof C₂.1 C₂.2 := congrArg Subtype.val heq
      exact ((isDeltaSystem_iff_pairwiseDisjoint.mp hDs).2 C₁.2.1.1 C₂.2.1.1 hCne).le_bot
        ⟨(hfof C₁.1 C₁.2).1.1, by rw [hfeq]; exact (hfof C₂.1 C₂.2).1.1⟩
    have _ : Finite (outNeighbors (auxDigraph M B_M) K) :=
      (outNeighbors_auxDigraph_finite hBM hK_fin).to_subtype
    exact Finite.of_injective g hg_inj
  let D₄ : Set D₃ := (univ : Set D₃) \ D_K
  have hD₄_card : #D₄ = κ := by
    have hinf : (univ : Set D₃).Infinite :=
      Cardinal.aleph0_le_mk_set.mp (by rw [mk_univ, hD₃_card]; exact hκ_unc.le)
    rw [Cardinal.mk_sdiff_eq_left_of_finite hinf hD_K_fin, mk_univ, hD₃_card]
  have he_good : ∀ C : D₄, ∃ P ∈ Ps \ Ps_bad, P.getLast? = some (eof C.1) := by
    intro ⟨⟨C, hC⟩, hCK⟩; have heC := heof_sdiff ⟨C, hC⟩
    have he_ter : eof ⟨C, hC⟩ ∈ pathTer Ps :=
      (hDs_sub C hC.1.1 ⟨heC.1, fun h ↦ hCK.2 h⟩).resolve_left fun h ↦ heC.2 (hIBM h)
    obtain ⟨P, hP, hlast⟩ := mem_pathTer_iff.mp he_ter
    exact ⟨P, ⟨hP, fun hPbad ↦ hC.2 (Or.inr ⟨hC.1.1, eof ⟨C, hC⟩, ⟨heC.1, fun h ↦ hCK.2 h⟩,
      mem_pathTer_iff.mpr ⟨P, hPbad, hlast⟩⟩)⟩, hlast⟩
  choose pof hpof_mem hpof_last using he_good
  let Ps_good := Ps \ Ps_bad
  have hPs_good : IsBPathSystem M N B_M B_N κ Ps_good := hPs.sdiff_of_card_lt hκ_unc.le hPs_bad_lt
  have hPs_good_avoids : ∀ P ∈ Ps_good, Disjoint (listVertices P) A :=
    fun _ hP ↦ not_not.mp fun h ↦ hP.2 ⟨hP.1, h⟩
  have hpof_inj : Function.Injective pof := fun C₁ C₂ heqp ↦ by
    by_contra hne
    have hCne : C₁.1.1 ≠ C₂.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have h1 := hpof_last C₁; rw [heqp] at h1
    have heeq : eof C₁.1 = eof C₂.1 := Option.some.inj (h1.symm.trans (hpof_last C₂))
    exact ((isDeltaSystem_iff_pairwiseDisjoint.mp hDs).2 C₁.1.2.1.1 C₂.1.2.1.1 hCne).le_bot
      ⟨⟨(heof_sdiff C₁.1).1, fun h ↦ C₁.2.2 h⟩,
        by rw [heeq]; exact ⟨(heof_sdiff C₂.1).1, fun h ↦ C₂.2.2 h⟩⟩
  have hfof_inj : Function.Injective (fun C : D₄ ↦ fof C.1.1 C.1.2) := fun C₁ C₂ heqf ↦ by
    by_contra hne
    have hCne : C₁.1.1 ≠ C₂.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have hfeq : fof C₁.1.1 C₁.1.2 = fof C₂.1.1 C₂.1.2 := heqf
    exact ((isDeltaSystem_iff_pairwiseDisjoint.mp hDs).2 C₁.1.2.1.1 C₂.1.2.1.1 hCne).le_bot
      ⟨(hfof C₁.1.1 C₁.1.2).1.1, by rw [hfeq]; exact (hfof C₂.1.1 C₂.1.2).1.1⟩
  obtain ⟨hQs, hQs_ter⟩ := exists_bPathSystem_append_of_inj hPs_good hPs_good_avoids hD₄_card
    pof (fun C ↦ fof C.1.1 C.1.2) hpof_mem hpof_inj
    (fun C ↦ (hfof C.1.1 C.1.2).2) hfof_inj fun C ↦ by
      have harc : (eof C.1, fof C.1.1 C.1.2) ∈ auxDigraph M B_M :=
        mem_auxDigraph_iff.mpr ⟨⟨(hDs_circ C.1.1 C.1.2.1.1).subset_ground
          (heof_sdiff C.1).1, (heof_sdiff C.1).2⟩, heof_fund C.1, fun h ↦ by
            have hfe : fof C.1.1 C.1.2 = eof C.1 := mem_singleton_iff.mp h
            exact (heof_sdiff C.1).2 (hfe ▸ hIBM (hfof C.1.1 C.1.2).1.2)⟩
      have hlast : (pof C).getLast (hPs_good.isBPath (hpof_mem C)).nonempty = eof C.1 := by
        have h1 := List.getLast?_eq_some_getLast (hPs_good.isBPath (hpof_mem C)).nonempty
        rw [hpof_last C, Option.some.injEq] at h1; exact h1.symm
      exact mem_pairDigraph_iff_mem.mpr (Or.inl (hlast ▸ harc))
  exact not_exists_bPathSystem_pathTer_subset_badEdges hBM hBN hBNI hκ_reg hκ_unc hJ_lt
    hBN_card ⟨_, hQs, hQs_ter.trans (by rintro _ ⟨C, rfl⟩; exact (hfof C.1.1 C.1.2).2)⟩

end BadEdges

end Papers.arxiv_2501_04342
