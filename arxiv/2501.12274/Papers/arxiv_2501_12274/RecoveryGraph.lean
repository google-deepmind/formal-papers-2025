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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2501_12274.GkConstruction

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

/-!
# Graph Characterization of Recovery Sets for `G_k(x, y)`

Formalizes Claim 3 characterizing recovery subsets of `G_k(x, y)` via
connected components containing collected vertices, double edges, or simple cycles in
`colSubsetGraph`, together with all 12 recovery configurations of Figures 2 and 3
from Section 4.2 of Boruchovsky et al., "Making It to First: The Random Access Problem in DNA
Storage" (`arXiv:2501.12274v2`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_12274.colSubsetGraph`,
  `Papers.arxiv_2501_12274.hasVertexInSubset`,
  `Papers.arxiv_2501_12274.hasDoubleEdge`,
  `Papers.arxiv_2501_12274.HasRecoveryCycle`: graph-theoretic predicates on subsets `S` of
  columns of `gkRepMatrix`.
* `Papers.arxiv_2501_12274.mem_recoveryFamilyMatrix_gkRepMatrix_iff`,
  `Papers.arxiv_2501_12274.mem_recoveryFamilyMatrix_gkRepMatrix_iff_units`: Claim 3.
* `Papers.arxiv_2501_12274.figK3_case1` .. `Papers.arxiv_2501_12274.figK3_case6`,
  `Papers.arxiv_2501_12274.figK4_case1` .. `Papers.arxiv_2501_12274.figK4_case6`:
  explicit verification of the 12 configurations from Figures 2 and 3.
-/

public section

namespace Papers.arxiv_2501_12274

open Finset

/-! ### Claim 3: Graph characterization of recovery sets -/

/-- Simple graph on `Fin k` whose edges are pairs `{u, v}` represented by at least one edge
column in `S`. -/
noncomputable def colSubsetGraph {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) : SimpleGraph (Fin k) where
  Adj u v := u ≠ v ∧ ∃ p : PairIdx k,
    ((p.1.1 = u ∧ p.1.2 = v) ∨ (p.1.1 = v ∧ p.1.2 = u)) ∧
    ∃ r : Fin x, gkColEquiv k x y (Sum.inl (p, r)) ∈ S
  symm := ⟨fun _ _ ⟨hne, p, hp, r, hr⟩ ↦ ⟨hne.symm, p, hp.elim Or.inr Or.inl, r, hr⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem colSubsetGraph_def {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) :
    (colSubsetGraph S).Adj = fun u v ↦ u ≠ v ∧ ∃ p : PairIdx k,
      ((p.1.1 = u ∧ p.1.2 = v) ∨ (p.1.1 = v ∧ p.1.2 = u)) ∧
      ∃ r : Fin x, gkColEquiv k x y (Sum.inl (p, r)) ∈ S := by rfl

@[simp]
theorem colSubsetGraph_adj {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (u v : Fin k) :
    (colSubsetGraph S).Adj u v ↔
      ∃ (huv : u ≠ v) (r : Fin x),
        gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r)) ∈ S := by
  rw [colSubsetGraph_def]
  constructor
  · rintro ⟨huv, p, hp, r, hr⟩
    refine ⟨huv, r, ?_⟩
    rwa [(PairIdx.pair_eq_iff huv p).mpr hp]
  · rintro ⟨huv, r, hr⟩
    exact ⟨huv, PairIdx.pair u v huv, (PairIdx.pair_eq_iff huv _).mp rfl, r, hr⟩

theorem colSubsetGraph_adj_iff {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (u v : Fin k) :
    (colSubsetGraph S).Adj u v ↔
      u ≠ v ∧ ∃ p : PairIdx k,
        ((p.1.1 = u ∧ p.1.2 = v) ∨ (p.1.1 = v ∧ p.1.2 = u)) ∧
        ∃ r : Fin x, gkColEquiv k x y (Sum.inl (p, r)) ∈ S := by rw [colSubsetGraph_def]

theorem colSubsetGraph_mono {k x y : ℕ}
    {S₁ S₂ : Finset (Fin (k * y + k.choose 2 * x))} (hsub : S₁ ⊆ S₂) :
    colSubsetGraph S₁ ≤ colSubsetGraph S₂ := by
  intro u v huv
  rw [colSubsetGraph_adj] at huv ⊢
  rcases huv with ⟨huv, r, hr⟩
  exact ⟨huv, r, hsub hr⟩

/-- Predicate asserting that `S` contains at least one standard-basis vertex column `e_i`. -/
noncomputable def hasVertexInSubset {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (i : Fin k) : Prop :=
  ∃ r : Fin y, gkColEquiv k x y (Sum.inr (i, r)) ∈ S

theorem hasVertexInSubset_def {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (i : Fin k) :
    hasVertexInSubset S i = ∃ r : Fin y, gkColEquiv k x y (Sum.inr (i, r)) ∈ S := by rfl

@[simp]
theorem hasVertexInSubset_iff {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (i : Fin k) :
    hasVertexInSubset S i ↔ ∃ r : Fin y, gkColEquiv k x y (Sum.inr (i, r)) ∈ S := by rfl

theorem hasVertexInSubset_mono {k x y : ℕ}
    {S₁ S₂ : Finset (Fin (k * y + k.choose 2 * x))} (hsub : S₁ ⊆ S₂) {i : Fin k} :
    hasVertexInSubset S₁ i → hasVertexInSubset S₂ i := fun ⟨r, hr⟩ ↦ ⟨r, hsub hr⟩

/-- Predicate asserting that `S` contains at least two distinct edge columns on `{u, v}`. -/
noncomputable def hasDoubleEdge {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (u v : Fin k) : Prop :=
  ∃ (huv : u ≠ v) (r₁ r₂ : Fin x), r₁ ≠ r₂ ∧
    gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r₁)) ∈ S ∧
    gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r₂)) ∈ S

theorem hasDoubleEdge_def {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (u v : Fin k) :
    hasDoubleEdge S u v =
      ∃ (huv : u ≠ v) (r₁ r₂ : Fin x), r₁ ≠ r₂ ∧
        gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r₁)) ∈ S ∧
        gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r₂)) ∈ S := by rfl

theorem hasDoubleEdge_iff {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (u v : Fin k) :
    hasDoubleEdge S u v ↔
      ∃ (huv : u ≠ v) (r₁ r₂ : Fin x), r₁ ≠ r₂ ∧
        gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r₁)) ∈ S ∧
        gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r₂)) ∈ S := by rfl

theorem hasDoubleEdge_symm {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (u v : Fin k) :
    hasDoubleEdge S u v ↔ hasDoubleEdge S v u := by
  constructor <;> rintro ⟨huv, r₁, r₂, hr, h1, h2⟩ <;>
    exact ⟨huv.symm, r₁, r₂, hr, by rwa [PairIdx.pair_comm], by rwa [PairIdx.pair_comm]⟩

theorem hasDoubleEdge.ne {k x y : ℕ}
    {S : Finset (Fin (k * y + k.choose 2 * x))} {u v : Fin k} (h : hasDoubleEdge S u v) :
    u ≠ v := h.1

theorem hasDoubleEdge.adj {k x y : ℕ}
    {S : Finset (Fin (k * y + k.choose 2 * x))} {u v : Fin k} (h : hasDoubleEdge S u v) :
    (colSubsetGraph S).Adj u v := by
  rcases h with ⟨huv, r₁, _, _, h1, _⟩
  exact (colSubsetGraph_adj S u v).mpr ⟨huv, r₁, h1⟩

theorem hasDoubleEdge_iff_two_le_card {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (u v : Fin k) :
    hasDoubleEdge S u v ↔
      ∃ huv : u ≠ v, 2 ≤ ((Finset.univ : Finset (Fin x)).filter fun r ↦
        gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r)) ∈ S).card := by
  constructor
  · rintro ⟨huv, r₁, r₂, hne, h1, h2⟩
    refine ⟨huv, Finset.one_lt_card.mpr ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hne⟩⟩
  · rintro ⟨huv, hcard⟩
    obtain ⟨r₁, h1, r₂, h2, hne⟩ := Finset.one_lt_card.mp hcard
    rw [Finset.mem_filter] at h1 h2
    exact ⟨huv, r₁, r₂, hne, h1.2, h2.2⟩

theorem hasDoubleEdge_mono {k x y : ℕ}
    {S₁ S₂ : Finset (Fin (k * y + k.choose 2 * x))} (hsub : S₁ ⊆ S₂) {u v : Fin k} :
    hasDoubleEdge S₁ u v → hasDoubleEdge S₂ u v :=
  fun ⟨huv, r₁, r₂, hne, h1, h2⟩ ↦ ⟨huv, r₁, r₂, hne, hsub h1, hsub h2⟩

/-- Graph-theoretic characterization of recovery (Claim 3, `main.tex:755`): vertex `i` lies in a
connected component of `colSubsetGraph S` containing a collected vertex (`1`-cycle), a double edge
(`2`-cycle), or a simple graph cycle (`≥ 3`-cycle). -/
noncomputable def HasRecoveryCycle {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (i : Fin k) : Prop :=
  (∃ w : Fin k, (colSubsetGraph S).Reachable i w ∧ hasVertexInSubset S w) ∨
  (∃ u v : Fin k, (colSubsetGraph S).Reachable i u ∧
    (colSubsetGraph S).Reachable i v ∧ hasDoubleEdge S u v) ∨
  (∃ u : Fin k, ∃ c : (colSubsetGraph S).Walk u u,
    (colSubsetGraph S).Reachable i u ∧ c.IsCycle)

theorem hasRecoveryCycle_def {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (i : Fin k) :
    HasRecoveryCycle S i =
      ((∃ w : Fin k, (colSubsetGraph S).Reachable i w ∧ hasVertexInSubset S w) ∨
       (∃ u v : Fin k, (colSubsetGraph S).Reachable i u ∧
         (colSubsetGraph S).Reachable i v ∧ hasDoubleEdge S u v) ∨
       (∃ u : Fin k, ∃ c : (colSubsetGraph S).Walk u u,
         (colSubsetGraph S).Reachable i u ∧ c.IsCycle)) := by rfl

theorem hasRecoveryCycle_iff {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (i : Fin k) :
    HasRecoveryCycle S i ↔
      (∃ w : Fin k, (colSubsetGraph S).Reachable i w ∧ hasVertexInSubset S w) ∨
      (∃ u v : Fin k, (colSubsetGraph S).Reachable i u ∧
        (colSubsetGraph S).Reachable i v ∧ hasDoubleEdge S u v) ∨
      (∃ u : Fin k, ∃ c : (colSubsetGraph S).Walk u u,
        (colSubsetGraph S).Reachable i u ∧ c.IsCycle) := by rfl

theorem hasRecoveryCycle_of_reachable {k x y : ℕ}
    {S : Finset (Fin (k * y + k.choose 2 * x))} {i j : Fin k}
    (hij : (colSubsetGraph S).Reachable i j) (hj : HasRecoveryCycle S j) :
    HasRecoveryCycle S i := by
  rcases hj with ⟨w, hw, hvert⟩ | ⟨u, v, hu, hv, hdouble⟩ | ⟨u, c, hu, hc⟩
  · exact Or.inl ⟨w, hij.trans hw, hvert⟩
  · exact Or.inr (Or.inl ⟨u, v, hij.trans hu, hij.trans hv, hdouble⟩)
  · exact Or.inr (Or.inr ⟨u, c, hij.trans hu, hc⟩)

theorem hasRecoveryCycle_congr_reachable {k x y : ℕ}
    {S : Finset (Fin (k * y + k.choose 2 * x))} {i j : Fin k}
    (hij : (colSubsetGraph S).Reachable i j) :
    HasRecoveryCycle S i ↔ HasRecoveryCycle S j :=
  ⟨hasRecoveryCycle_of_reachable hij.symm, hasRecoveryCycle_of_reachable hij⟩

theorem hasRecoveryCycle_mono {k x y : ℕ}
    {S₁ S₂ : Finset (Fin (k * y + k.choose 2 * x))} (hsub : S₁ ⊆ S₂) {i : Fin k} :
    HasRecoveryCycle S₁ i → HasRecoveryCycle S₂ i := by
  have hle : colSubsetGraph S₁ ≤ colSubsetGraph S₂ := colSubsetGraph_mono hsub
  rintro (⟨w, hw, hv⟩ | ⟨u, v, hu, hv, hd⟩ | ⟨u, c, hu, hc⟩)
  · exact Or.inl ⟨w, hw.mono hle, hasVertexInSubset_mono hsub hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu.mono hle, hv.mono hle, hasDoubleEdge_mono hsub hd⟩)
  · exact Or.inr (Or.inr ⟨u, c.mapLe hle, hu.mono hle, hc.mapLe hle⟩)

private def walkInduce {V : Type*} {Γ : SimpleGraph V} (C : Set V) :
    ∀ {a b : V} (p : Γ.Walk a b), (∀ z ∈ p.support, z ∈ C) →
      (ha : a ∈ C) → (hb : b ∈ C) → (Γ.induce C).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := c) hadj q, hp, _, hb =>
    have hc : c ∈ C := hp c (List.mem_cons_of_mem _ q.start_mem_support)
    .cons (v := (⟨c, hc⟩ : C)) hadj
      (walkInduce C q (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)) hc hb)

private def treeWalkRatio {V F : Type*} [Field F] {Γ : SimpleGraph V}
    (edgeRatio : ∀ {u v : V}, Γ.Adj u v → F) :
    ∀ {u v : V}, Γ.Walk u v → F
  | _, _, .nil => 1
  | _, _, .cons hadj w => treeWalkRatio edgeRatio w * edgeRatio hadj

private lemma treeWalkRatio_concat {V F : Type*} [Field F] {Γ : SimpleGraph V}
    (edgeRatio : ∀ {u v : V}, Γ.Adj u v → F) {u v w : V}
    (p : Γ.Walk u v) (hadj : Γ.Adj v w) :
    treeWalkRatio edgeRatio (p.concat hadj) =
      treeWalkRatio edgeRatio p * edgeRatio hadj := by
  induction p with
  | nil => simp [SimpleGraph.Walk.concat_nil, treeWalkRatio]
  | @cons a b c hab q ih =>
    simp only [SimpleGraph.Walk.concat_cons, treeWalkRatio, ih]
    ring

private lemma single_mem_span_of_walk {F : Type*} [Field F] {k x y : ℕ}
    {β : F} (hβ : β ≠ 0) {exps : PairIdx k × Fin x → ℕ}
    {S : Finset (Fin (k * y + k.choose 2 * x))} {a b : Fin k}
    (p : (colSubsetGraph S).Walk a b)
    (hb : (Pi.single b (1 : F) : Fin k → F) ∈
      Submodule.span F ((gkRepMatrix β exps y).col '' (S : Set _))) :
    (Pi.single a (1 : F) : Fin k → F) ∈
      Submodule.span F ((gkRepMatrix β exps y).col '' (S : Set _)) := by
  induction p with
  | nil => exact hb
  | @cons u v _ hadj q ih =>
    have hv_mem := ih hb
    rw [colSubsetGraph_adj] at hadj
    rcases hadj with ⟨huv, r, hr⟩
    have hcol_mem : (gkRepMatrix β exps y).col (gkColEquiv k x y
        (Sum.inl (PairIdx.pair u v huv, r))) ∈
        Submodule.span F ((gkRepMatrix β exps y).col '' (S : Set _)) :=
      Submodule.subset_span ⟨_, hr, rfl⟩
    rw [gkRepMatrix_col_inl] at hcol_mem
    let p' := PairIdx.pair u v huv
    rcases (PairIdx.pair_eq_iff huv p').mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq : (Pi.single u (1 : F) : Fin k → F) =
          (Pi.single p'.1.1 (1 : F) + Pi.single p'.1.2 (β ^ exps (p', r))) -
            (β ^ exps (p', r)) • (Pi.single v (1 : F) : Fin k → F) := by
        rw [h1, h2]
        ext z
        simp [Pi.single_apply]
      rw [heq]
      exact Submodule.sub_mem _ hcol_mem (Submodule.smul_mem _ _ hv_mem)
    · have hpow : β ^ exps (p', r) ≠ 0 := pow_ne_zero _ hβ
      have heq : (Pi.single u (1 : F) : Fin k → F) =
          (β ^ exps (p', r))⁻¹ •
            ((Pi.single p'.1.1 (1 : F) + Pi.single p'.1.2 (β ^ exps (p', r))) -
              (Pi.single v (1 : F) : Fin k → F)) := by
        rw [h1, h2]
        ext z
        by_cases hzu : z = u
        · subst hzu; simp [hpow]
        · simp [hzu]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hcol_mem hv_mem)

private lemma notMem_span_of_not_hasRecoveryCycle {F : Type*} [Field F] {k x y : ℕ}
    {β : F} (hβ : β ≠ 0) (exps : PairIdx k × Fin x → ℕ)
    {S : Finset (Fin (k * y + k.choose 2 * x))} {i : Fin k}
    (hnot : ¬ HasRecoveryCycle S i) :
    (Pi.single i (1 : F) : Fin k → F) ∉
      Submodule.span F ((gkRepMatrix β exps y).col '' (S : Set _)) := by
  classical
  let G := gkRepMatrix β exps y
  let Γ := colSubsetGraph S
  let C : Set (Fin k) := {w | Γ.Reachable i w}
  let H := Γ.induce C
  have hH_acyc : H.IsAcyclic := by
    intro u c hc
    apply hnot
    refine Or.inr (Or.inr ⟨u.1, c.map (SimpleGraph.Embedding.induce (G := Γ) C).toHom, u.2, ?_⟩)
    exact hc.map (SimpleGraph.Embedding.induce (G := Γ) C).injective
  have : Nonempty C := ⟨⟨i, SimpleGraph.Reachable.refl i⟩⟩
  have hH_conn : H.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨pu⟩ := u.2
    obtain ⟨pv⟩ := v.2
    have hp_supp : ∀ z ∈ (pu.reverse.append pv).support, z ∈ C := by
      intro z hz
      rw [SimpleGraph.Walk.mem_support_append_iff] at hz
      rcases hz with h1 | h2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
        exact ⟨pu.takeUntil z h1⟩
      · exact ⟨pv.takeUntil z h2⟩
    exact ⟨walkInduce C (pu.reverse.append pv) hp_supp u.2 v.2⟩
  have hnot_vert : ∀ w : Fin k, Γ.Reachable i w → ¬ hasVertexInSubset S w := fun w hw hvw ↦
    hnot (Or.inl ⟨w, hw, hvw⟩)
  have hnot_double : ∀ u v : Fin k, Γ.Reachable i u → Γ.Reachable i v → ¬ hasDoubleEdge S u v :=
    fun u v hu hv hdv ↦ hnot (Or.inr (Or.inl ⟨u, v, hu, hv, hdv⟩))
  let edgeIdx : ∀ {u v : Fin k}, Γ.Adj u v → Fin x := fun {u v} hadj ↦
    Classical.choose ((colSubsetGraph_adj S u v).mp hadj).2
  have hedgeIdx_mem : ∀ {u v : Fin k} (hadj : Γ.Adj u v),
      gkColEquiv k x y (Sum.inl (PairIdx.pair u v hadj.ne, edgeIdx hadj)) ∈ S :=
    fun hadj ↦ Classical.choose_spec ((colSubsetGraph_adj S _ _).mp hadj).2
  have hedgeIdx_uniq : ∀ {u v : Fin k} (hadj : Γ.Adj u v) (r : Fin x),
      Γ.Reachable i u →
      gkColEquiv k x y (Sum.inl (PairIdx.pair u v hadj.ne, r)) ∈ S →
      r = edgeIdx hadj := by
    intro u v hadj r hu hr
    by_contra hne
    exact hnot_double u v hu (hu.trans hadj.reachable)
      ⟨hadj.ne, r, edgeIdx hadj, hne, hr, hedgeIdx_mem hadj⟩
  let edgeRatio : ∀ {u v : Fin k}, Γ.Adj u v → F := fun {u v} hadj ↦
    if _ : u < v then - (β ^ exps (PairIdx.pair u v hadj.ne, edgeIdx hadj))⁻¹
    else - (β ^ exps (PairIdx.pair u v hadj.ne, edgeIdx hadj))
  have hedgeRatio_spec : ∀ {u v : Fin k} (hadj : Γ.Adj u v) (r : Fin x),
      Γ.Reachable i u →
      gkColEquiv k x y (Sum.inl (PairIdx.pair u v hadj.ne, r)) ∈ S →
      G u (gkColEquiv k x y (Sum.inl (PairIdx.pair u v hadj.ne, r))) +
        edgeRatio hadj * G v (gkColEquiv k x y (Sum.inl (PairIdx.pair u v hadj.ne, r))) = 0 := by
    intro u v hadj r hu hr
    have hreq : r = edgeIdx hadj := hedgeIdx_uniq hadj r hu hr
    subst hreq
    dsimp only [edgeRatio, G]
    have hpow : β ^ exps (PairIdx.pair u v hadj.ne, edgeIdx hadj) ≠ 0 := pow_ne_zero _ hβ
    split_ifs with hlt
    · have hp : PairIdx.pair u v hadj.ne = ⟨(u, v), hlt⟩ := PairIdx.pair_of_lt hlt hadj.ne
      rw [hp] at hpow
      simp only [gkRepMatrix_apply_inl, hp, hadj.ne.symm, ↓reduceIte, neg_mul]
      rw [inv_mul_cancel₀ hpow, add_neg_cancel]
    · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) hadj.ne.symm
      have hp : PairIdx.pair u v hadj.ne = ⟨(v, u), hgt⟩ := PairIdx.pair_of_gt hgt hadj.ne
      simp [hp, hadj.ne]
  have hedgeRatio_inv : ∀ {u v : Fin k} (hadj : Γ.Adj u v) (r : Fin x),
      Γ.Reachable i u →
      gkColEquiv k x y (Sum.inl (PairIdx.pair u v hadj.ne, r)) ∈ S →
      edgeRatio hadj.symm * G u (gkColEquiv k x y (Sum.inl (PairIdx.pair u v hadj.ne, r))) +
        G v (gkColEquiv k x y (Sum.inl (PairIdx.pair u v hadj.ne, r))) = 0 := by
    intro u v hadj r hu hr
    have hr' : gkColEquiv k x y (Sum.inl (PairIdx.pair v u hadj.symm.ne, r)) ∈ S := by
      rwa [PairIdx.pair_comm hadj.symm.ne]
    have h := hedgeRatio_spec hadj.symm r (hu.trans hadj.reachable) hr'
    have hpair : PairIdx.pair v u hadj.symm.ne = PairIdx.pair u v hadj.ne :=
      PairIdx.pair_comm hadj.symm.ne
    rw [hpair, add_comm] at h
    exact h
  let edgeRatioH : ∀ {u v : C}, H.Adj u v → F := fun hadj ↦ edgeRatio hadj
  let root : C := ⟨i, SimpleGraph.Reachable.refl i⟩
  let hTree : H.IsTree := ⟨hH_conn, hH_acyc⟩
  let wt : Fin k → F := fun w ↦
    if hw : w ∈ C then
      treeWalkRatio edgeRatioH (Classical.choose (hTree.existsUnique_path root ⟨w, hw⟩))
    else 0
  have hwt_root : wt i = 1 := by
    have hmem : i ∈ C := SimpleGraph.Reachable.refl i
    have hwt_i : wt i =
        treeWalkRatio edgeRatioH (Classical.choose (hTree.existsUnique_path root ⟨i, hmem⟩)) :=
      dite_eq_left hmem
    have huniq := (hTree.existsUnique_path root ⟨i, hmem⟩).unique
      (Classical.choose_spec (hTree.existsUnique_path root ⟨i, hmem⟩)).1
      (SimpleGraph.Walk.IsPath.nil : (SimpleGraph.Walk.nil : H.Walk root root).IsPath)
    rw [hwt_i, huniq]
    rfl
  have hwt_edge : ∀ {u v : Fin k} (hadj : Γ.Adj u v) (hu : u ∈ C) (hv : v ∈ C)
      (r : Fin x) (hr : gkColEquiv k x y (Sum.inl (PairIdx.pair u v hadj.ne, r)) ∈ S),
      wt u * G u (gkColEquiv k x y (Sum.inl (PairIdx.pair u v hadj.ne, r))) +
        wt v * G v (gkColEquiv k x y (Sum.inl (PairIdx.pair u v hadj.ne, r))) = 0 := by
    intro u v hadj hu hv r hr
    let pu := Classical.choose (hTree.existsUnique_path root ⟨u, hu⟩)
    let hpu : pu.IsPath :=
      (Classical.choose_spec (hTree.existsUnique_path root ⟨u, hu⟩)).1
    let pv := Classical.choose (hTree.existsUnique_path root ⟨v, hv⟩)
    let hpv : pv.IsPath :=
      (Classical.choose_spec (hTree.existsUnique_path root ⟨v, hv⟩)).1
    have hadjH : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    have hER : edgeRatioH hadjH = edgeRatio hadj := rfl
    have hER_symm : edgeRatioH hadjH.symm = edgeRatio hadj.symm := rfl
    by_cases hv_mem : (⟨v, hv⟩ : C) ∈ pu.support
    · have hpu_eq : pu = pv.concat hadjH.symm := hH_acyc.path_concat hpv hpu hadjH.symm hv_mem
      have hwt_u : wt u = treeWalkRatio edgeRatioH pu := dite_eq_left hu
      have hwt_v : wt v = treeWalkRatio edgeRatioH pv := dite_eq_left hv
      rw [hwt_u, hwt_v, hpu_eq, treeWalkRatio_concat, mul_assoc, hER_symm, ← mul_add,
        hedgeRatio_inv hadj r hu hr, mul_zero]
    · have hpv_eq : pv = pu.concat hadjH :=
        (hTree.existsUnique_path root ⟨v, hv⟩).unique hpv (hpu.concat hv_mem hadjH)
      have hwt_u : wt u = treeWalkRatio edgeRatioH pu := dite_eq_left hu
      have hwt_v : wt v = treeWalkRatio edgeRatioH pv := dite_eq_left hv
      rw [hwt_u, hwt_v, hpv_eq, treeWalkRatio_concat, mul_assoc, hER, ← mul_add,
        hedgeRatio_spec hadj r hu hr, mul_zero]
  let φ : (Fin k → F) →ₗ[F] F :=
    { toFun := fun v ↦ ∑ w : Fin k, wt w * v w
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ ↦ by ring }
  have hφ_col : ∀ c ∈ S, φ (G.col c) = 0 := by
    intro c hc
    obtain ⟨a, rfl⟩ := (gkColEquiv k x y).surjective c
    cases a with
    | inr ir =>
      rcases ir with ⟨w, r⟩
      have hnot_w : w ∉ C := fun hw ↦ hnot_vert w hw ⟨r, hc⟩
      have hwt_w : wt w = 0 := dite_eq_right hnot_w
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply, G, gkRepMatrix_apply_inr]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hzw : z = w
      · subst hzw; simp [hwt_w]
      · simp [hzw]
    | inl pr =>
      rcases pr with ⟨p, r⟩
      let u := p.1.1
      let v := p.1.2
      have huv : u ≠ v := p.2.ne
      have hadj : Γ.Adj u v := (colSubsetGraph_adj S u v).mpr
        ⟨huv, r, by dsimp only [u, v]; rw [PairIdx.pair_fst_snd]; exact hc⟩
      by_cases hu : u ∈ C
      · have hv : v ∈ C := hu.trans hadj.reachable
        have hcol_sum : φ (G.col (gkColEquiv k x y (Sum.inl (p, r)))) =
            wt u * G u (gkColEquiv k x y (Sum.inl (p, r))) +
              wt v * G v (gkColEquiv k x y (Sum.inl (p, r))) := by
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply, G]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
            ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)]
          have hrest : ∑ z ∈ (Finset.univ.erase v).erase u,
              wt z * gkRepMatrix β exps y z (gkColEquiv k x y (Sum.inl (p, r))) = 0 := by
            refine Finset.sum_eq_zero fun z hz ↦ ?_
            have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
            have hzv : z ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            simp [u, v, hzu, hzv]
          rw [hrest, zero_add]
        rw [hcol_sum]
        have hc' : gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r)) ∈ S := by
          dsimp only [u, v]
          rw [PairIdx.pair_fst_snd]
          exact hc
        have hwt_uv := hwt_edge hadj hu hv r hc'
        dsimp only [u, v] at hwt_uv
        rw [PairIdx.pair_fst_snd] at hwt_uv
        exact hwt_uv
      · have hv : v ∉ C := fun hvC ↦ hu (hvC.trans hadj.symm.reachable)
        have hwt_u : wt u = 0 := dite_eq_right hu
        have hwt_v : wt v = 0 := dite_eq_right hv
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply, G, gkRepMatrix_apply_inl]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hzu : z = u
        · subst hzu
          simp [hwt_u]
        · by_cases hzv : z = v
          · subst hzv
            simp [hwt_v]
          · simp [u, v, hzu, hzv]
  have hφ_span : ∀ v ∈ Submodule.span F (G.col '' (S : Set _)), φ v = 0 := fun v hv ↦ by
    refine Submodule.span_induction ?_ (map_zero φ) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
      (fun c _ _ hx ↦ by simp [hx]) hv
    rintro _ ⟨c, hc, rfl⟩
    exact hφ_col c (Finset.mem_coe.mp hc)
  intro hmem
  have h0 := hφ_span _ hmem
  have h1 : φ (Pi.single i (1 : F) : Fin k → F) = wt i := by
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro z _ hzi
      simp [Pi.single_eq_of_ne hzi]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i))
  rw [h1, hwt_root] at h0
  exact one_ne_zero h0

/-- Claim 3: For any `β ≠ 0` such that `gkRepMatrix β exps y` is
recovery complete, a column subset `S` recovers standard basis vector `e_i` if and only if
`HasRecoveryCycle S i` holds. -/
theorem mem_recoveryFamilyMatrix_gkRepMatrix_iff {F : Type*} [Field F] {k x y : ℕ}
    {β : F} (hβ : β ≠ 0) {exps : PairIdx k × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (S : Finset (Fin (k * y + k.choose 2 * x))) (i : Fin k) :
    S ∈ recoveryFamilyMatrix (gkRepMatrix β exps y) i ↔ HasRecoveryCycle S i := by
  rw [mem_recoveryFamilyMatrix]
  constructor
  · intro hmem
    by_contra hnot
    exact notMem_span_of_not_hasRecoveryCycle hβ exps hnot hmem
  · intro hrec
    rcases hrec with ⟨w, hw, ⟨r, hr⟩⟩ | ⟨u, v, hu, hv, ⟨huv, r₁, r₂, hne, h1, h2⟩⟩ |
        ⟨u, c, hu, hc⟩
    · obtain ⟨p⟩ := hw
      refine single_mem_span_of_walk hβ p ?_
      rw [← gkRepMatrix_col_inr β exps y w r]
      exact Submodule.subset_span ⟨_, hr, rfl⟩
    · obtain ⟨p⟩ := hu
      refine single_mem_span_of_walk hβ p ?_
      have hc1 : gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r₁)) ∈
          weightTwoColSet (gkRepMatrix β exps y) u v :=
        (mem_weightTwoColSet_gkRepMatrix_iff hβ exps y huv).mpr ⟨r₁, rfl⟩
      have hc2 : gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r₂)) ∈
          weightTwoColSet (gkRepMatrix β exps y) u v :=
        (mem_weightTwoColSet_gkRepMatrix_iff hβ exps y huv).mpr ⟨r₂, rfl⟩
      have hcol_ne : gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r₁)) ≠
          gkColEquiv k x y (Sum.inl (PairIdx.pair u v huv, r₂)) := by simp [hne]
      refine Submodule.span_mono ?_ (hrc.pair_recovers huv hcol_ne hc1 hc2).1
      rintro _ (rfl | rfl)
      · exact ⟨_, h1, rfl⟩
      · exact ⟨_, h2, rfl⟩
    · obtain ⟨p⟩ := hu
      refine single_mem_span_of_walk hβ p ?_
      let m := c.length
      have hm3 : 3 ≤ m := hc.three_le_length
      let v : Fin m → Fin k := fun t ↦ c.getVert t.1
      have hv_inj : Function.Injective v := fun a b hab ↦
        Fin.ext (hc.getVert_injOn' (Nat.le_sub_one_of_lt a.2) (Nat.le_sub_one_of_lt b.2) hab)
      have hmk : m ≤ k := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective v hv_inj
      let next : Fin m → Fin m := fun t ↦ ⟨(t.1 + 1) % m, Nat.mod_lt _ (Fin.pos t)⟩
      have hadj_next : ∀ t : Fin m, (colSubsetGraph S).Adj (v t) (v (next t)) := fun t ↦ by
        have hadj := c.adj_getVert_succ t.2
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt t.2) with htop | hlt
        · have hnext0 : next t = ⟨0, by omega⟩ := by
            ext
            dsimp [next]
            rw [show t.1 + 1 = m by omega, Nat.mod_self]
          have hv0 : v ⟨0, by omega⟩ = c.getVert m := by
            dsimp [v]
            rw [c.getVert_zero, c.getVert_length]
          rw [hnext0, hv0]
          have htm : t.1 + 1 = m := htop
          simpa [v, htm] using hadj
        · have hnext_succ : (next t).1 = t.1 + 1 := Nat.mod_eq_of_lt hlt
          dsimp [v] at hadj ⊢
          rw [hnext_succ]
          exact hadj
      choose r_edge hr_edge using fun t : Fin m ↦
        ((colSubsetGraph_adj S (v t) (v (next t))).mp (hadj_next t)).2
      let cols : Fin m → Fin (k * y + k.choose 2 * x) := fun t ↦
        gkColEquiv k x y (Sum.inl (PairIdx.pair (v t) (v (next t)) (hadj_next t).ne, r_edge t))
      have hcols_wt : ∀ t : Fin m, cols t ∈
          weightTwoColSet (gkRepMatrix β exps y) (v t) (v (next t)) := fun t ↦
        (mem_weightTwoColSet_gkRepMatrix_iff hβ exps y (hadj_next t).ne).mpr ⟨r_edge t, rfl⟩
      have hspan := hrc.cycle_recovers hm3 hmk v hv_inj cols hcols_wt ⟨0, by omega⟩
      have hv0 : v ⟨0, by omega⟩ = u := by simp [v]
      rw [hv0] at hspan
      refine Submodule.span_mono ?_ hspan
      rintro _ ⟨s, rfl⟩
      exact ⟨cols s, hr_edge s, rfl⟩

/-- Unit-parameterized variant of `mem_recoveryFamilyMatrix_gkRepMatrix_iff`. -/
theorem mem_recoveryFamilyMatrix_gkRepMatrix_iff_units {F : Type*} [Field F] {k x y : ℕ}
    (β : Fˣ) {exps : PairIdx k × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix (β : F) exps y))
    (S : Finset (Fin (k * y + k.choose 2 * x))) (i : Fin k) :
    S ∈ recoveryFamilyMatrix (gkRepMatrix (β : F) exps y) i ↔ HasRecoveryCycle S i :=
  mem_recoveryFamilyMatrix_gkRepMatrix_iff β.ne_zero hrc S i

/-! ### Concrete recovery-set configurations from Figure `fig:k3` and Figure `fig:k4` -/

section FigureK3

variable {F : Type*} [Field F] {x y : ℕ} {β : F} {exps : PairIdx 3 × Fin x → ℕ}

/-- `FigureForK=3.pdf` (top-left): `{V₁}` recovers strand `1` (`0 : Fin 3`). -/
theorem figK3_case1 (hβ : β ≠ 0) (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (r : Fin y) :
    ({gkColEquiv 3 x y (Sum.inr (0, r))} : Finset _) ∈
      recoveryFamilyMatrix (gkRepMatrix β exps y) 0 := by
  rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
  exact Or.inl ⟨0, SimpleGraph.Reachable.refl 0, r, Finset.mem_singleton_self _⟩

/-- `FigureForK=3.pdf` (top-middle): two distinct columns from `E₁,₂` recover strand `1`. -/
theorem figK3_case2 (hβ : β ≠ 0) (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    {r₁ r₂ : Fin x} (hne : r₁ ≠ r₂) :
    ({gkColEquiv 3 x y (Sum.inl (⟨(0, 1), by decide⟩, r₁)),
      gkColEquiv 3 x y (Sum.inl (⟨(0, 1), by decide⟩, r₂))} : Finset _) ∈
      recoveryFamilyMatrix (gkRepMatrix β exps y) 0 := by
  rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
  refine Or.inr (Or.inl ⟨0, 1, SimpleGraph.Reachable.refl 0, ?_, ?_⟩)
  · refine SimpleGraph.Adj.reachable ?_
    rw [colSubsetGraph_adj]
    exact ⟨by decide, r₁, by simp [PairIdx.pair_of_lt (by decide : (0 : Fin 3) < 1)]⟩
  · refine ⟨by decide, r₁, r₂, hne, ?_, ?_⟩ <;>
      simp [PairIdx.pair_of_lt (by decide : (0 : Fin 3) < 1)]

/-- `FigureForK=3.pdf` (top-right): `{V₂, E₁,₂}` recovers strand `1`. -/
theorem figK3_case3 (hβ : β ≠ 0) (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (rV : Fin y) (rE : Fin x) :
    ({gkColEquiv 3 x y (Sum.inr (1, rV)),
      gkColEquiv 3 x y (Sum.inl (⟨(0, 1), by decide⟩, rE))} : Finset _) ∈
      recoveryFamilyMatrix (gkRepMatrix β exps y) 0 := by
  rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
  refine Or.inl ⟨1, SimpleGraph.Adj.reachable ?_, rV, by simp⟩
  rw [colSubsetGraph_adj]
  exact ⟨by decide, rE, by simp [PairIdx.pair_of_lt (by decide : (0 : Fin 3) < 1)]⟩

/-- `FigureForK=3.pdf` (bottom-left): triangle `{E₁,₂, E₁,₃, E₂,₃}` recovers strand `1`. -/
theorem figK3_case4 (hβ : β ≠ 0) (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (r₁₂ r₁₃ r₂₃ : Fin x) :
    ({gkColEquiv 3 x y (Sum.inl (⟨(0, 1), by decide⟩, r₁₂)),
      gkColEquiv 3 x y (Sum.inl (⟨(0, 2), by decide⟩, r₁₃)),
      gkColEquiv 3 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃))} : Finset _) ∈
      recoveryFamilyMatrix (gkRepMatrix β exps y) 0 := by
  rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
  let S : Finset (Fin (3 * y + Nat.choose 3 2 * x)) :=
    {gkColEquiv 3 x y (Sum.inl (⟨(0, 1), by decide⟩, r₁₂)),
     gkColEquiv 3 x y (Sum.inl (⟨(0, 2), by decide⟩, r₁₃)),
     gkColEquiv 3 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃))}
  have h01 : (colSubsetGraph S).Adj 0 1 := (colSubsetGraph_adj S 0 1).mpr
    ⟨by decide, r₁₂, by simp [S, PairIdx.pair_of_lt (by decide : (0 : Fin 3) < 1)]⟩
  have h12 : (colSubsetGraph S).Adj 1 2 := (colSubsetGraph_adj S 1 2).mpr
    ⟨by decide, r₂₃, by simp [S, PairIdx.pair_of_lt (by decide : (1 : Fin 3) < 2)]⟩
  have h20 : (colSubsetGraph S).Adj 2 0 := (colSubsetGraph_adj S 2 0).mpr
    ⟨by decide, r₁₃, by simp [S, PairIdx.pair_of_gt (by decide : (0 : Fin 3) < 2)]⟩
  let c : (colSubsetGraph S).Walk 0 0 :=
    SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h20 .nil))
  refine Or.inr (Or.inr ⟨0, c, SimpleGraph.Reachable.refl 0, ?_⟩)
  exact ⟨⟨⟨by simp [c, SimpleGraph.Walk.edges]⟩, by simp [c]⟩, by simp [c]⟩

/-- `FigureForK=3.pdf` (bottom-middle): `{E₁,₃}` with two distinct columns from `E₂,₃` recovers
strand `1`. -/
theorem figK3_case5 (hβ : β ≠ 0) (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (r₁₃ : Fin x) {r₂₃ r₂₃' : Fin x} (hne : r₂₃ ≠ r₂₃') :
    ({gkColEquiv 3 x y (Sum.inl (⟨(0, 2), by decide⟩, r₁₃)),
      gkColEquiv 3 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃)),
      gkColEquiv 3 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃'))} : Finset _) ∈
      recoveryFamilyMatrix (gkRepMatrix β exps y) 0 := by
  rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
  let S : Finset (Fin (3 * y + Nat.choose 3 2 * x)) :=
    {gkColEquiv 3 x y (Sum.inl (⟨(0, 2), by decide⟩, r₁₃)),
     gkColEquiv 3 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃)),
     gkColEquiv 3 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃'))}
  have h02 : (colSubsetGraph S).Adj 0 2 := (colSubsetGraph_adj S 0 2).mpr
    ⟨by decide, r₁₃, by simp [S, PairIdx.pair_of_lt (by decide : (0 : Fin 3) < 2)]⟩
  have h21 : (colSubsetGraph S).Adj 2 1 := (colSubsetGraph_adj S 2 1).mpr
    ⟨by decide, r₂₃, by simp [S, PairIdx.pair_of_gt (by decide : (1 : Fin 3) < 2)]⟩
  refine Or.inr (Or.inl ⟨1, 2, h02.reachable.trans h21.reachable, h02.reachable, ?_⟩)
  refine ⟨by decide, r₂₃, r₂₃', hne, ?_, ?_⟩ <;>
    simp [PairIdx.pair_of_lt (by decide : (1 : Fin 3) < 2)]

/-- `FigureForK=3.pdf` (bottom-right): `{V₂, E₁,₃, E₂,₃}` recovers strand `1`. -/
theorem figK3_case6 (hβ : β ≠ 0) (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (rV : Fin y) (r₁₃ r₂₃ : Fin x) :
    ({gkColEquiv 3 x y (Sum.inr (1, rV)),
      gkColEquiv 3 x y (Sum.inl (⟨(0, 2), by decide⟩, r₁₃)),
      gkColEquiv 3 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃))} : Finset _) ∈
      recoveryFamilyMatrix (gkRepMatrix β exps y) 0 := by
  rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
  let S : Finset (Fin (3 * y + Nat.choose 3 2 * x)) :=
    {gkColEquiv 3 x y (Sum.inr (1, rV)),
     gkColEquiv 3 x y (Sum.inl (⟨(0, 2), by decide⟩, r₁₃)),
     gkColEquiv 3 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃))}
  have h02 : (colSubsetGraph S).Adj 0 2 := (colSubsetGraph_adj S 0 2).mpr
    ⟨by decide, r₁₃, by simp [S, PairIdx.pair_of_lt (by decide : (0 : Fin 3) < 2)]⟩
  have h21 : (colSubsetGraph S).Adj 2 1 := (colSubsetGraph_adj S 2 1).mpr
    ⟨by decide, r₂₃, by simp [S, PairIdx.pair_of_gt (by decide : (1 : Fin 3) < 2)]⟩
  exact Or.inl ⟨1, h02.reachable.trans h21.reachable, rV, by simp⟩

end FigureK3

section FigureK4

variable {F : Type*} [Field F] {x y : ℕ} {β : F} {exps : PairIdx 4 × Fin x → ℕ}

/-- `FigureForK=4.pdf` (top-left): `{V₁}` recovers strand `1` (`0 : Fin 4`). -/
theorem figK4_case1 (hβ : β ≠ 0) (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (r : Fin y) :
    ({gkColEquiv 4 x y (Sum.inr (0, r))} : Finset _) ∈
      recoveryFamilyMatrix (gkRepMatrix β exps y) 0 := by
  rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
  exact Or.inl ⟨0, SimpleGraph.Reachable.refl 0, r, Finset.mem_singleton_self _⟩

/-- `FigureForK=4.pdf` (top-middle): two distinct columns from `E₁,₂` recover strand `1`. -/
theorem figK4_case2 (hβ : β ≠ 0) (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    {r₁ r₂ : Fin x} (hne : r₁ ≠ r₂) :
    ({gkColEquiv 4 x y (Sum.inl (⟨(0, 1), by decide⟩, r₁)),
      gkColEquiv 4 x y (Sum.inl (⟨(0, 1), by decide⟩, r₂))} : Finset _) ∈
      recoveryFamilyMatrix (gkRepMatrix β exps y) 0 := by
  rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
  refine Or.inr (Or.inl ⟨0, 1, SimpleGraph.Reachable.refl 0, ?_, ?_⟩)
  · refine SimpleGraph.Adj.reachable ?_
    rw [colSubsetGraph_adj]
    exact ⟨by decide, r₁, by simp [PairIdx.pair_of_lt (by decide : (0 : Fin 4) < 1)]⟩
  · refine ⟨by decide, r₁, r₂, hne, ?_, ?_⟩ <;>
      simp [PairIdx.pair_of_lt (by decide : (0 : Fin 4) < 1)]

/-- `FigureForK=4.pdf` (top-right): triangle `{E₁,₂, E₂,₃, E₁,₃}` recovers strand `1`. -/
theorem figK4_case3 (hβ : β ≠ 0) (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (r₁₂ r₂₃ r₁₃ : Fin x) :
    ({gkColEquiv 4 x y (Sum.inl (⟨(0, 1), by decide⟩, r₁₂)),
      gkColEquiv 4 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃)),
      gkColEquiv 4 x y (Sum.inl (⟨(0, 2), by decide⟩, r₁₃))} : Finset _) ∈
      recoveryFamilyMatrix (gkRepMatrix β exps y) 0 := by
  rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
  let S : Finset (Fin (4 * y + Nat.choose 4 2 * x)) :=
    {gkColEquiv 4 x y (Sum.inl (⟨(0, 1), by decide⟩, r₁₂)),
     gkColEquiv 4 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃)),
     gkColEquiv 4 x y (Sum.inl (⟨(0, 2), by decide⟩, r₁₃))}
  have h01 : (colSubsetGraph S).Adj 0 1 := (colSubsetGraph_adj S 0 1).mpr
    ⟨by decide, r₁₂, by simp [S, PairIdx.pair_of_lt (by decide : (0 : Fin 4) < 1)]⟩
  have h12 : (colSubsetGraph S).Adj 1 2 := (colSubsetGraph_adj S 1 2).mpr
    ⟨by decide, r₂₃, by simp [S, PairIdx.pair_of_lt (by decide : (1 : Fin 4) < 2)]⟩
  have h20 : (colSubsetGraph S).Adj 2 0 := (colSubsetGraph_adj S 2 0).mpr
    ⟨by decide, r₁₃, by simp [S, PairIdx.pair_of_gt (by decide : (0 : Fin 4) < 2)]⟩
  let c : (colSubsetGraph S).Walk 0 0 :=
    SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h20 .nil))
  refine Or.inr (Or.inr ⟨0, c, SimpleGraph.Reachable.refl 0, ?_⟩)
  exact ⟨⟨⟨by simp [c, SimpleGraph.Walk.edges]⟩, by simp [c]⟩, by simp [c]⟩

/-- `FigureForK=4.pdf` (bottom-left): `{V₄, E₁,₄}` recovers strand `1`. -/
theorem figK4_case4 (hβ : β ≠ 0) (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (rV : Fin y) (r₁₄ : Fin x) :
    ({gkColEquiv 4 x y (Sum.inr (3, rV)),
      gkColEquiv 4 x y (Sum.inl (⟨(0, 3), by decide⟩, r₁₄))} : Finset _) ∈
      recoveryFamilyMatrix (gkRepMatrix β exps y) 0 := by
  rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
  refine Or.inl ⟨3, SimpleGraph.Adj.reachable ?_, rV, by simp⟩
  rw [colSubsetGraph_adj]
  exact ⟨by decide, r₁₄, by simp [PairIdx.pair_of_lt (by decide : (0 : Fin 4) < 3)]⟩

/-- `FigureForK=4.pdf` (bottom-middle): `{V₄, E₁,₂, E₂,₃, E₃,₄}` recovers strand `1`. -/
theorem figK4_case5 (hβ : β ≠ 0) (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (rV : Fin y) (r₁₂ r₂₃ r₃₄ : Fin x) :
    ({gkColEquiv 4 x y (Sum.inr (3, rV)),
      gkColEquiv 4 x y (Sum.inl (⟨(0, 1), by decide⟩, r₁₂)),
      gkColEquiv 4 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃)),
      gkColEquiv 4 x y (Sum.inl (⟨(2, 3), by decide⟩, r₃₄))} : Finset _) ∈
      recoveryFamilyMatrix (gkRepMatrix β exps y) 0 := by
  rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
  let S : Finset (Fin (4 * y + Nat.choose 4 2 * x)) :=
    {gkColEquiv 4 x y (Sum.inr (3, rV)),
     gkColEquiv 4 x y (Sum.inl (⟨(0, 1), by decide⟩, r₁₂)),
     gkColEquiv 4 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃)),
     gkColEquiv 4 x y (Sum.inl (⟨(2, 3), by decide⟩, r₃₄))}
  have h01 : (colSubsetGraph S).Adj 0 1 := (colSubsetGraph_adj S 0 1).mpr
    ⟨by decide, r₁₂, by simp [S, PairIdx.pair_of_lt (by decide : (0 : Fin 4) < 1)]⟩
  have h12 : (colSubsetGraph S).Adj 1 2 := (colSubsetGraph_adj S 1 2).mpr
    ⟨by decide, r₂₃, by simp [S, PairIdx.pair_of_lt (by decide : (1 : Fin 4) < 2)]⟩
  have h23 : (colSubsetGraph S).Adj 2 3 := (colSubsetGraph_adj S 2 3).mpr
    ⟨by decide, r₃₄, by simp [S, PairIdx.pair_of_lt (by decide : (2 : Fin 4) < 3)]⟩
  exact Or.inl ⟨3, h01.reachable.trans (h12.reachable.trans h23.reachable), rV, by simp⟩

/-- `FigureForK=4.pdf` (bottom-right): 4-cycle `{E₁,₂, E₂,₃, E₃,₄, E₁,₄}` recovers strand `1`. -/
theorem figK4_case6 (hβ : β ≠ 0) (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (r₁₂ r₂₃ r₃₄ r₁₄ : Fin x) :
    ({gkColEquiv 4 x y (Sum.inl (⟨(0, 1), by decide⟩, r₁₂)),
      gkColEquiv 4 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃)),
      gkColEquiv 4 x y (Sum.inl (⟨(2, 3), by decide⟩, r₃₄)),
      gkColEquiv 4 x y (Sum.inl (⟨(0, 3), by decide⟩, r₁₄))} : Finset _) ∈
      recoveryFamilyMatrix (gkRepMatrix β exps y) 0 := by
  rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
  let S : Finset (Fin (4 * y + Nat.choose 4 2 * x)) :=
    {gkColEquiv 4 x y (Sum.inl (⟨(0, 1), by decide⟩, r₁₂)),
     gkColEquiv 4 x y (Sum.inl (⟨(1, 2), by decide⟩, r₂₃)),
     gkColEquiv 4 x y (Sum.inl (⟨(2, 3), by decide⟩, r₃₄)),
     gkColEquiv 4 x y (Sum.inl (⟨(0, 3), by decide⟩, r₁₄))}
  have h01 : (colSubsetGraph S).Adj 0 1 := (colSubsetGraph_adj S 0 1).mpr
    ⟨by decide, r₁₂, by simp [S, PairIdx.pair_of_lt (by decide : (0 : Fin 4) < 1)]⟩
  have h12 : (colSubsetGraph S).Adj 1 2 := (colSubsetGraph_adj S 1 2).mpr
    ⟨by decide, r₂₃, by simp [S, PairIdx.pair_of_lt (by decide : (1 : Fin 4) < 2)]⟩
  have h23 : (colSubsetGraph S).Adj 2 3 := (colSubsetGraph_adj S 2 3).mpr
    ⟨by decide, r₃₄, by simp [S, PairIdx.pair_of_lt (by decide : (2 : Fin 4) < 3)]⟩
  have h30 : (colSubsetGraph S).Adj 3 0 := (colSubsetGraph_adj S 3 0).mpr
    ⟨by decide, r₁₄, by simp [S, PairIdx.pair_of_gt (by decide : (0 : Fin 4) < 3)]⟩
  let c : (colSubsetGraph S).Walk 0 0 :=
    SimpleGraph.Walk.cons h01
      (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h30 .nil)))
  refine Or.inr (Or.inr ⟨0, c, SimpleGraph.Reachable.refl 0, ?_⟩)
  exact ⟨⟨⟨by simp [c, SimpleGraph.Walk.edges]⟩, by simp [c]⟩, by simp [c]⟩

end FigureK4

end Papers.arxiv_2501_12274
