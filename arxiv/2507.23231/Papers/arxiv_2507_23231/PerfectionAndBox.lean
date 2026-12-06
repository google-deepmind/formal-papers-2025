module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, "Perfecting the Line
   Graph", arXiv:2507.23231, https://arxiv.org/abs/2507.23231. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
public import PaperLib.Combinatorics.SimpleGraph.LineGraph.ForbiddenSubgraphs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectPolytope
public import PaperLib.Optimization.LinearProgramming.Canonical.VerticesTotalUnimod
public import Papers.arxiv_2507_23231.ConnectivityAndQuotient

/-!
# Perfection, Claw-Freeness, Box-Perfection, Clique Number, and Chromatic Number

This module formalizes Section 2.3 of *Perfecting the Line Graph* (`arXiv:2507.23231`):
- **Theorem 4 (`thm:lifts-perfect-clawfree`)**: for any finite graph $G$, both $\mathrm{HL}_2(G)$
  and $\mathrm{HL}'_2(G)$ are perfect (`SimpleGraph.IsPerfect`), claw-free
  (`SimpleGraph.IsClawFree`), and odd-hole-free (`¬ SimpleGraph.HasOddHole`).
- **Theorem 5 (`thm:lifts-box-perfect`)**: for any finite graph $G$, both $\mathrm{HL}_2(G)$ and
  $\mathrm{HL}'_2(G)$ are box-perfect (`IsBoxPerfect`, Schrijver 2003 §65.6 box-total dual
  integrality of the stable-set clique/nonnegativity system), together with an explicit chordal
  perfect graph (`hajosGraph`, the $6$-vertex $3$-sun) that is not box-perfect.
- **Theorem 6 (`thm:clique-number`)**: if $G$ is a nonempty finite $d$-regular graph, then
  $\omega(\mathrm{HL}'_2(G)) = d$.
- **Corollary 2 (`Corollary 2`)**: if $G$ is a nonempty finite $d$-regular graph, then
  $\chi(\mathrm{HL}'_2(G)) = d$.
-/

@[expose] public section

namespace Papers.arxiv_2507_23231

open SimpleGraph
open PaperLib.SimpleGraph (HasOddHole isLineGraph_lineGraph fractionalStableSetPolytope
  mem_fractionalStableSetPolytope_iff le_one_of_mem_fractionalStableSetPolytope)
open scoped Matrix

/-! ### 1. Bipartite Line Graphs: Star Cliques, Perfection, Claw-Freeness, and Theorem 4 -/

section BipartiteLineGraphPerfection

variable {W : Type*}

/-- The star clique in `B.lineGraph` consisting of all edges of `B` incident to vertex `v : W`. -/
noncomputable def starClique [Fintype W] (B : SimpleGraph W) (v : W) : Finset B.edgeSet := by
  classical
  exact Finset.univ.filter fun e : B.edgeSet ↦ v ∈ (e : Sym2 W)

@[simp]
theorem mem_starClique_iff [Fintype W] (B : SimpleGraph W) (v : W) (e : B.edgeSet) :
    e ∈ starClique B v ↔ v ∈ (e : Sym2 W) := by
  classical
  change e ∈ Finset.univ.filter (fun e : B.edgeSet ↦ v ∈ (e : Sym2 W)) ↔ _
  simp

/-- `starClique B v` is a clique in `B.lineGraph`. -/
theorem isClique_starClique [Fintype W] (B : SimpleGraph W) (v : W) :
    B.lineGraph.IsClique (starClique B v : Set B.edgeSet) := by
  intro e₁ he₁ e₂ he₂ hne
  rw [Finset.mem_coe, mem_starClique_iff] at he₁ he₂
  exact lineGraph_adj_iff_exists.mpr ⟨hne, v, he₁, he₂⟩

/-- The cardinality of `starClique B v` equals `B.degree v`. -/
theorem card_starClique_eq_degree [Fintype W] (B : SimpleGraph W) [DecidableRel B.Adj] (v : W) :
    (starClique B v).card = B.degree v := by
  classical
  rw [← B.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (e : B.edgeSet) (he : e ∈ starClique B v) ↦
      Classical.choose (Sym2.mem_iff_exists.mp ((mem_starClique_iff B v e).mp he)))
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_) (fun u hu ↦ ?_)
  · let w := Classical.choose (Sym2.mem_iff_exists.mp ((mem_starClique_iff B v e).mp he))
    have hw : (e : Sym2 W) = s(v, w) :=
      Classical.choose_spec (Sym2.mem_iff_exists.mp ((mem_starClique_iff B v e).mp he))
    have hadj : B.Adj v w := by
      rw [← B.mem_edgeSet, ← hw]
      exact e.2
    exact (B.mem_neighborFinset v w).mpr hadj
  · have hw₁ := Classical.choose_spec (Sym2.mem_iff_exists.mp ((mem_starClique_iff B v e₁).mp he₁))
    have hw₂ := Classical.choose_spec (Sym2.mem_iff_exists.mp ((mem_starClique_iff B v e₂).mp he₂))
    exact Subtype.ext (hw₁.trans (hEq ▸ hw₂.symm))
  · have hadj : B.Adj v u := (B.mem_neighborFinset v u).mp hu
    let e : B.edgeSet := ⟨s(v, u), hadj⟩
    have he : e ∈ starClique B v := (mem_starClique_iff B v e).mpr (Sym2.mem_mk_left v u)
    refine ⟨e, he, ?_⟩
    let w := Classical.choose (Sym2.mem_iff_exists.mp ((mem_starClique_iff B v e).mp he))
    have hw : s(v, u) = s(v, w) :=
      Classical.choose_spec (Sym2.mem_iff_exists.mp ((mem_starClique_iff B v e).mp he))
    rcases Sym2.eq_iff.mp hw with ⟨-, h⟩ | ⟨-, huv⟩
    · exact h.symm
    · exact False.elim (B.ne_of_adj hadj huv.symm)

/-- In a bipartite graph `B`, every nonempty finite clique of `B.lineGraph` is contained in a
single vertex star `starClique B v` (since `B` is triangle-free). -/
theorem exists_subset_starClique_of_isBipartite [Fintype W] {B : SimpleGraph W}
    (hB : B.IsBipartite) {K : Finset B.edgeSet} (hKne : K.Nonempty)
    (hK : B.lineGraph.IsClique (K : Set B.edgeSet)) :
    ∃ v : W, K ⊆ starClique B v := by
  classical
  obtain ⟨c⟩ := hB
  have htri : ∀ x y z : W, B.Adj x y → B.Adj y z → B.Adj x z → False := by
    intro x y z hxy hyz hxz
    have htri_fin : ∀ a b d : Fin 2, a ≠ b → b ≠ d → a ≠ d → False := by decide
    exact htri_fin (c x) (c y) (c z) (c.valid hxy) (c.valid hyz) (c.valid hxz)
  obtain ⟨e₁, he₁⟩ := hKne
  rcases (K.erase e₁).eq_empty_or_nonempty with hemp | ⟨e₂, he₂_er⟩
  · rcases e₁ with ⟨s₁, hs₁⟩
    induction s₁ using Sym2.ind with
    | _ u v =>
      refine ⟨u, fun e he ↦ ?_⟩
      have he_eq : e = ⟨s(u, v), hs₁⟩ := by
        by_contra hne
        have hmem : e ∈ K.erase ⟨s(u, v), hs₁⟩ := Finset.mem_erase.mpr ⟨hne, he⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty e hmem
      rw [he_eq, mem_starClique_iff]
      exact Sym2.mem_mk_left u v
  · have h21 : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂_er).1
    have he₂ : e₂ ∈ K := (Finset.mem_erase.mp he₂_er).2
    obtain ⟨-, v₀, hv₀₁, hv₀₂⟩ := lineGraph_adj_iff_exists.mp (hK he₁ he₂ h21.symm)
    obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hv₀₁
    obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hv₀₂
    have hva : B.Adj v₀ a := by rw [← B.mem_edgeSet, ← ha]; exact e₁.2
    have hvb : B.Adj v₀ b := by rw [← B.mem_edgeSet, ← hb]; exact e₂.2
    have hab_ne : a ≠ b := fun h ↦ h21.symm (Subtype.ext (ha.trans (h ▸ hb.symm)))
    refine ⟨v₀, fun e₃ he₃ ↦ ?_⟩
    rw [mem_starClique_iff]
    by_contra hv₀₃
    have h31 : e₁ ≠ e₃ := fun h ↦ hv₀₃ (h ▸ hv₀₁)
    have h32 : e₂ ≠ e₃ := fun h ↦ hv₀₃ (h ▸ hv₀₂)
    obtain ⟨-, z₁, hz₁₁, hz₁₃⟩ := lineGraph_adj_iff_exists.mp (hK he₁ he₃ h31)
    obtain ⟨-, z₂, hz₂₂, hz₂₃⟩ := lineGraph_adj_iff_exists.mp (hK he₂ he₃ h32)
    have ha₃ : a ∈ (e₃ : Sym2 W) := by
      rw [ha, Sym2.mem_iff] at hz₁₁
      rcases hz₁₁ with rfl | rfl
      · exact False.elim (hv₀₃ hz₁₃)
      · exact hz₁₃
    have hb₃ : b ∈ (e₃ : Sym2 W) := by
      rw [hb, Sym2.mem_iff] at hz₂₂
      rcases hz₂₂ with rfl | rfl
      · exact False.elim (hv₀₃ hz₂₃)
      · exact hz₂₃
    rcases e₃ with ⟨s₃, hs₃⟩
    induction s₃ using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at hs₃
      change a ∈ s(x, y) at ha₃
      change b ∈ s(x, y) at hb₃
      rw [Sym2.mem_iff] at ha₃ hb₃
      have hab : B.Adj a b := by
        rcases ha₃ with rfl | rfl <;> rcases hb₃ with rfl | rfl
        · exact False.elim (hab_ne rfl)
        · exact hs₃
        · exact hs₃.symm
        · exact False.elim (hab_ne rfl)
      exact htri v₀ a b hva hab hvb

/-- For every finite bipartite simple graph `B`, the clique number of `B.lineGraph` equals
`B.maxDegree`. -/
theorem cliqueNum_lineGraph_of_isBipartite [Fintype W] {B : SimpleGraph W} [DecidableRel B.Adj]
    (hB : B.IsBipartite) : B.lineGraph.cliqueNum = B.maxDegree := by
  classical
  apply le_antisymm
  · obtain ⟨K, hK⟩ := B.lineGraph.exists_isNClique_cliqueNum
    rw [← hK.card_eq]
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Nat.zero_le _
    · obtain ⟨v, hv⟩ := exists_subset_starClique_of_isBipartite hB hKne hK.isClique
      calc
        K.card ≤ (starClique B v).card := Finset.card_le_card hv
        _ = B.degree v := card_starClique_eq_degree B v
        _ ≤ B.maxDegree := B.degree_le_maxDegree v
  · cases isEmpty_or_nonempty W with
    | inl => simp
    | inr =>
      obtain ⟨v, hv⟩ := B.exists_maximal_degree_vertex
      rw [hv, ← card_starClique_eq_degree B v]
      exact (isClique_starClique B v).card_le_cliqueNum

/-- Induced subgraphs of `B.lineGraph` are canonically isomorphic to line graphs of edge-subsets of
`B`. -/
noncomputable def lineGraphInduceIsoFromEdgeSet (B : SimpleGraph W) (S : Set B.edgeSet) :
    B.lineGraph.induce S ≃g (fromEdgeSet (Subtype.val '' S)).lineGraph := by
  let BS : SimpleGraph W := fromEdgeSet (Subtype.val '' S)
  have hmem : ∀ e : S, e.1.1 ∈ BS.edgeSet := by
    rintro ⟨⟨d, hd⟩, heS⟩
    induction d using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at hd ⊢
      rw [fromEdgeSet_adj]
      exact ⟨⟨⟨s(u, v), hd⟩, heS, rfl⟩, B.ne_of_adj hd⟩
  let toBS : S → BS.edgeSet := fun e ↦ ⟨e.1.1, hmem e⟩
  have hbij : Function.Bijective toBS := by
    refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
    · have hval : (toBS e₁).1 = (toBS e₂).1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hval)
    · induction d using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet, fromEdgeSet_adj] at hd
        obtain ⟨⟨e₀, he₀S, he₀_eq⟩, -⟩ := hd
        exact ⟨⟨e₀, he₀S⟩, Subtype.ext he₀_eq⟩
  refine
    { toEquiv := Equiv.ofBijective toBS hbij
      map_rel_iff' := fun {e₁ e₂} ↦ ?_ }
  simp only [Equiv.ofBijective_apply, comap_adj, Function.Embedding.coe_subtype,
    lineGraph_adj_iff_exists, ne_eq, hbij.1.eq_iff]
  exact and_congr_left fun _ ↦ Subtype.ext_iff.not

/-- Every finite bipartite graph has a perfect line graph. -/
theorem isPerfect_lineGraph_of_isBipartite [Finite W] {B : SimpleGraph W} (hB : B.IsBipartite) :
    B.lineGraph.IsPerfect := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype B.edgeSet := Fintype.ofFinite B.edgeSet
  rw [isPerfect_iff_forall_set]
  intro S
  let BS : SimpleGraph W := fromEdgeSet (Subtype.val '' S)
  have hle : BS ≤ B := by
    intro u v huv
    rw [fromEdgeSet_adj] at huv
    obtain ⟨⟨e, -, heq⟩, -⟩ := huv
    rw [← B.mem_edgeSet, ← heq]
    exact e.2
  have hBS_bip : BS.IsBipartite := Colorable.mono_left hle hB
  let iso := lineGraphInduceIsoFromEdgeSet B S
  rw [chromaticNumber_congr iso, cliqueNum_congr iso,
    hBS_bip.chromaticNumber_lineGraph_eq_maxDegree, cliqueNum_lineGraph_of_isBipartite hBS_bip]

/-- Every bipartite line graph on a finite vertex type is odd-hole-free. -/
theorem not_hasOddHole_lineGraph_of_isBipartite [Finite W] {B : SimpleGraph W}
    (hB : B.IsBipartite) : ¬ HasOddHole B.lineGraph :=
  (PaperLib.SimpleGraph.IsPerfect.isBerge (isPerfect_lineGraph_of_isBipartite hB)).not_hasOddHole

/-- Every line graph is claw-free. -/
theorem isClawFree_lineGraph (B : SimpleGraph W) : B.lineGraph.IsClawFree :=
  (isLineGraph_lineGraph B).isClawFree

/-- **Theorem 4 (`\label{thm:lifts-perfect-clawfree}`, ordered lift)**:
For any finite graph `G` and labeling `φ : V → ℕ`, the ordered lift `orderedLift G φ` is perfect,
claw-free, and odd-hole-free. -/
theorem orderedLift_perfect_clawFree_oddHoleFree {V : Type*} [Finite V] (G : SimpleGraph V)
    (φ : V → ℕ) :
    (orderedLift G φ).IsPerfect ∧
      (orderedLift G φ).IsClawFree ∧
      ¬ HasOddHole (orderedLift G φ) := by
  rw [orderedLift_def]
  have hbip := isBipartite_orderedBipartiteCover G φ
  exact ⟨isPerfect_lineGraph_of_isBipartite hbip,
    isClawFree_lineGraph _,
    not_hasOddHole_lineGraph_of_isBipartite hbip⟩

/-- **Theorem 4 (`\label{thm:lifts-perfect-clawfree}`, symmetric lift)**:
For any finite graph `G`, the symmetric lift `symmetricLift G` is perfect, claw-free, and
odd-hole-free. -/
theorem symmetricLift_perfect_clawFree_oddHoleFree {V : Type*} [Finite V] (G : SimpleGraph V) :
    (symmetricLift G).IsPerfect ∧
      (symmetricLift G).IsClawFree ∧
      ¬ HasOddHole (symmetricLift G) := by
  rw [symmetricLift_def]
  have hbip := G.isBipartiteWith_bipartiteDoubleCover.isBipartite
  exact ⟨isPerfect_lineGraph_of_isBipartite hbip,
    isClawFree_lineGraph _,
    not_hasOddHole_lineGraph_of_isBipartite hbip⟩

end BipartiteLineGraphPerfection

/-! ### 2. Clique Number and Chromatic Number of Regular Symmetric Lifts (Thm. 6 & Cor. 2) -/

section RegularCliqueAndChromatic

variable {V : Type*}

/-- If `G` is `d`-regular, then `G.bipartiteDoubleCover` is `d`-regular. -/
theorem isRegularOfDegree_bipartiteDoubleCover [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.bipartiteDoubleCover.IsRegularOfDegree d := by
  classical
  intro x
  cases x with
  | inl u =>
    rw [← G.bipartiteDoubleCover.card_neighborFinset_eq_degree, ← hreg u,
      ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ match y with
        | .inl _ => u
        | .inr w => w)
      (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ h ↦ ?_) (fun w hw ↦ ?_)
    · rw [mem_neighborFinset] at hy
      cases y with
      | inl _ => exact False.elim hy
      | inr w => exact (G.mem_neighborFinset u w).mpr hy
    · rw [mem_neighborFinset] at hy₁ hy₂
      cases y₁ <;> cases y₂
      · exact False.elim hy₁
      · exact False.elim hy₁
      · exact False.elim hy₂
      · exact congrArg Sum.inr h
    · exact ⟨.inr w,
        (G.bipartiteDoubleCover.mem_neighborFinset (.inl u) (.inr w)).mpr
          ((G.mem_neighborFinset u w).mp hw),
        rfl⟩
  | inr v =>
    rw [← G.bipartiteDoubleCover.card_neighborFinset_eq_degree, ← hreg v,
      ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ match y with
        | .inl w => w
        | .inr _ => v)
      (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ h ↦ ?_) (fun w hw ↦ ?_)
    · rw [mem_neighborFinset] at hy
      cases y with
      | inl w => exact (G.mem_neighborFinset v w).mpr hy
      | inr _ => exact False.elim hy
    · rw [mem_neighborFinset] at hy₁ hy₂
      cases y₁ <;> cases y₂
      · exact congrArg Sum.inl h
      · exact False.elim hy₂
      · exact False.elim hy₁
      · exact False.elim hy₁
    · exact ⟨.inl w,
        (G.bipartiteDoubleCover.mem_neighborFinset (.inr v) (.inl w)).mpr
          ((G.mem_neighborFinset v w).mp hw),
        rfl⟩

/-- Maximum degree of `G.bipartiteDoubleCover` on a nonempty `d`-regular graph `G`. -/
theorem maxDegree_bipartiteDoubleCover_of_isRegularOfDegree [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.bipartiteDoubleCover.maxDegree = d := by
  classical
  have hcov := isRegularOfDegree_bipartiteDoubleCover G hreg
  obtain ⟨u₀⟩ := ‹Nonempty V›
  refine le_antisymm
    (G.bipartiteDoubleCover.maxDegree_le_of_forall_degree_le d fun x ↦ (hcov x).le) ?_
  calc
    d = G.bipartiteDoubleCover.degree (.inl u₀) := (hcov (.inl u₀)).symm
    _ ≤ G.bipartiteDoubleCover.maxDegree := G.bipartiteDoubleCover.degree_le_maxDegree (.inl u₀)

/-- **Theorem 6 (`\label{thm:clique-number}`, Clique Number of Symmetric Lifts)**:
Let `G` be a nonempty finite `d`-regular simple graph. Then $\omega(\mathrm{HL}'_2(G)) = d$. -/
theorem cliqueNum_symmetricLift_of_isRegularOfDegree [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (symmetricLift G).cliqueNum = d := by
  classical
  rw [symmetricLift_def,
    cliqueNum_lineGraph_of_isBipartite G.isBipartiteWith_bipartiteDoubleCover.isBipartite,
    maxDegree_bipartiteDoubleCover_of_isRegularOfDegree G hreg]

/-- **Corollary 2 (`Corollary 2`, `perfect_anew__18_.tex:L521-L526`, Chromatic Number of Symmetric
Lifts)**:
Let `G` be a nonempty finite `d`-regular simple graph. Then $\chi(\mathrm{HL}'_2(G)) = d$. -/
theorem chromaticNumber_symmetricLift_of_isRegularOfDegree [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (symmetricLift G).chromaticNumber = d := by
  classical
  rw [symmetricLift_def, G.isBipartiteWith_bipartiteDoubleCover.isBipartite
      |>.chromaticNumber_lineGraph_eq_maxDegree,
    maxDegree_bipartiteDoubleCover_of_isRegularOfDegree G hreg]

end RegularCliqueAndChromatic

/-! ### 3. Box-Perfect Graphs, Theorem 5, and Separation on the Hajós Graph -/

section BoxPerfection

/-- The box-constrained fractional stable-set region
$\{x \in \mathrm{QSTAB}(G) \mid \forall v,\; \ell(v) \le x(v) \le u(v)\}$. -/
def boxStableSetRegion {V : Type*} (G : SimpleGraph V) (ℓ u : V → ℝ) : Set (V → ℝ) :=
  {x : V → ℝ | x ∈ fractionalStableSetPolytope G ∧ ∀ v : V, ℓ v ≤ x v ∧ x v ≤ u v}

@[simp]
theorem mem_boxStableSetRegion_iff {V : Type*} (G : SimpleGraph V) (ℓ u : V → ℝ) (x : V → ℝ) :
    x ∈ boxStableSetRegion G ℓ u ↔
      x ∈ fractionalStableSetPolytope G ∧ ∀ v : V, ℓ v ≤ x v ∧ x v ≤ u v :=
  Iff.rfl

/-- Dual feasibility of nonnegative **integer** multipliers `(yClique, yNonneg, zUpper, zLower)`
for maximizing `∑ v, w v * x v` over `boxStableSetRegion G ℓ u`. -/
def IsBoxDualIntegralFeasible {V : Type*} (G : SimpleGraph V) (w : V → ℤ)
    (yClique : Finset V →₀ ℤ) (yNonneg zUpper zLower : V → ℤ) : Prop :=
  (∀ K ∈ yClique.support, G.IsClique (K : Set V)) ∧
    (∀ K, 0 ≤ yClique K) ∧
    (∀ v, 0 ≤ yNonneg v ∧ 0 ≤ zUpper v ∧ 0 ≤ zLower v) ∧
    ∀ v : V,
      (yClique.sum fun K c ↦ (K : Set V).indicator (fun _ ↦ c) v) -
        yNonneg v + zUpper v - zLower v = w v

/-- Every nonnegative integer objective `w : V → ℤ` (`∀ v, 0 ≤ w v`) admits an explicit integral
box-dual feasible multiplier `(0, 0, w, 0)` on any graph `G`. -/
theorem isBoxDualIntegralFeasible_of_nonneg {V : Type*} (G : SimpleGraph V) {w : V → ℤ}
    (hw : ∀ v, 0 ≤ w v) :
    IsBoxDualIntegralFeasible G w 0 0 w 0 :=
  ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun _ ↦ le_rfl,
    fun v ↦ ⟨le_rfl, hw v, le_rfl⟩, fun _ ↦ by simp⟩

/-- Any clique `S : Finset V` of `G` yields a clique-supported integral box-dual feasible
multiplier `(Finsupp.single S 1, 0, 0, 0)` for the indicator weight of `S`. -/
theorem isBoxDualIntegralFeasible_clique {V : Type*} {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsClique (S : Set V)) :
    IsBoxDualIntegralFeasible G (fun v ↦ (S : Set V).indicator (fun _ ↦ (1 : ℤ)) v)
      (Finsupp.single S 1) 0 0 0 := by
  classical
  refine ⟨fun K hK ↦ ?_, fun K ↦ ?_, fun _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩, fun v ↦ ?_⟩
  · have hne : Finsupp.single S (1 : ℤ) K ≠ 0 := Finsupp.mem_support_iff.mp hK
    by_cases hKS : K = S
    · exact hKS ▸ hS
    · simp [hKS] at hne
  · by_cases hKS : K = S <;> simp [hKS]
  · simp

/-- Dual objective value associated to `(yClique, zUpper, zLower)` under box bounds `(ℓ, u)` (note
that `yNonneg` corresponds to `-x_v ≤ 0` and has right-hand side `0`). -/
noncomputable def boxDualObjective {V : Type*} [Fintype V] (ℓ u : V → ℝ)
    (yClique : Finset V →₀ ℤ) (zUpper zLower : V → ℤ) : ℝ :=
  (yClique.sum fun _ c ↦ (c : ℝ)) +
    ∑ v : V, ((zUpper v : ℝ) * u v - (zLower v : ℝ) * ℓ v)

/-- Weak LP duality for the box-constrained stable-set linear system. -/
theorem boxPrimal_le_boxDualObjective {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ℓ u : V → ℝ} {w : V → ℤ} {x : V → ℝ}
    {yClique : Finset V →₀ ℤ} {yNonneg zUpper zLower : V → ℤ}
    (hx : x ∈ boxStableSetRegion G ℓ u)
    (hdual : IsBoxDualIntegralFeasible G w yClique yNonneg zUpper zLower) :
    ∑ v : V, (w v : ℝ) * x v ≤ boxDualObjective ℓ u yClique zUpper zLower := by
  obtain ⟨hcl, hyc_nn, hbounds_nn, hbal⟩ := hdual
  obtain ⟨hxQ, hxBox⟩ := hx
  rw [mem_fractionalStableSetPolytope_iff] at hxQ
  have hw_eq : ∀ v : V, (w v : ℝ) * x v =
      (∑ K ∈ yClique.support, ((K : Set V).indicator (fun _ ↦ (yClique K : ℝ)) v) * x v) -
        (yNonneg v : ℝ) * x v + (zUpper v : ℝ) * x v - (zLower v : ℝ) * x v := by
    intro v
    have hbv : (w v : ℝ) =
        (∑ K ∈ yClique.support, (K : Set V).indicator (fun _ ↦ (yClique K : ℝ)) v) -
          (yNonneg v : ℝ) + (zUpper v : ℝ) - (zLower v : ℝ) := by
      have hcast : ((yClique.sum fun K c ↦ (K : Set V).indicator (fun _ ↦ c) v : ℤ) : ℝ) =
          ∑ K ∈ yClique.support, (K : Set V).indicator (fun _ ↦ (yClique K : ℝ)) v := by
        rw [Finsupp.sum, Int.cast_sum]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        by_cases hvK : v ∈ (K : Set V) <;> simp [hvK]
      have hbal_real := congrArg (Int.cast (R := ℝ)) (hbal v)
      simp only [Int.cast_add, Int.cast_sub] at hbal_real
      rw [hcast] at hbal_real
      exact hbal_real.symm
    rw [hbv, sub_mul, add_mul, sub_mul, Finset.sum_mul]
  have hswap :
      ∑ v : V, ∑ K ∈ yClique.support,
          ((K : Set V).indicator (fun _ ↦ (yClique K : ℝ)) v) * x v =
        ∑ K ∈ yClique.support, (yClique K : ℝ) * (∑ v ∈ K, x v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Finset.mul_sum]
    have hsub : K ⊆ (Finset.univ : Finset V) := Finset.subset_univ K
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun v hvK ↦ ?_
      have hvK' : v ∈ (K : Set V) := hvK
      simp [hvK']
    · intro v _ hvnot
      have hvnot' : v ∉ (K : Set V) := hvnot
      simp [hvnot']
  calc
    ∑ v : V, (w v : ℝ) * x v
      = (∑ K ∈ yClique.support, (yClique K : ℝ) * (∑ v ∈ K, x v)) -
          (∑ v : V, (yNonneg v : ℝ) * x v) +
          ∑ v : V, ((zUpper v : ℝ) * x v - (zLower v : ℝ) * x v) := by
          simp_rw [hw_eq]
          have hsplit : ∀ a b c d : V → ℝ,
              ∑ v : V, (a v - b v + c v - d v) =
                (∑ v : V, a v) - (∑ v : V, b v) + ∑ v : V, (c v - d v) := by
            intro a b c d
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            ring
          rw [hsplit, hswap]
    _ ≤ (∑ K ∈ yClique.support, (yClique K : ℝ) * 1) - 0 +
          ∑ v : V, ((zUpper v : ℝ) * u v - (zLower v : ℝ) * ℓ v) := by
          refine add_le_add (sub_le_sub ?_ ?_) ?_
          · refine Finset.sum_le_sum fun K hK ↦ ?_
            have hyK : (0 : ℝ) ≤ (yClique K : ℝ) := by exact_mod_cast hyc_nn K
            exact mul_le_mul_of_nonneg_left (hxQ.2 K (hcl K hK)) hyK
          · refine Finset.sum_nonneg fun v _ ↦ ?_
            have hyn : (0 : ℝ) ≤ (yNonneg v : ℝ) := by exact_mod_cast (hbounds_nn v).1
            exact mul_nonneg hyn (hxQ.1 v)
          · refine Finset.sum_le_sum fun v _ ↦ sub_le_sub ?_ ?_
            · have hzu : (0 : ℝ) ≤ (zUpper v : ℝ) := by exact_mod_cast (hbounds_nn v).2.1
              exact mul_le_mul_of_nonneg_left (hxBox v).2 hzu
            · have hzl : (0 : ℝ) ≤ (zLower v : ℝ) := by exact_mod_cast (hbounds_nn v).2.2
              exact mul_le_mul_of_nonneg_left (hxBox v).1 hzl
    _ = boxDualObjective ℓ u yClique zUpper zLower := by
          simp [boxDualObjective, Finsupp.sum]

/-- **Box-perfect graph** (Schrijver 2003, §65.6): a finite simple graph `G` is box-perfect if its
clique-and-nonnegativity stable-set system is **box-totally dual integral (box-TDI)**, meaning that
for all real box bounds `ℓ, u : V → ℝ` with nonempty `boxStableSetRegion G ℓ u` and every integer
objective `w : V → ℤ`, the primal maximization LP attains its optimum simultaneously with a
nonnegative **integral** dual certificate `(yClique, yNonneg, zUpper, zLower)` of equal dual value.
-/
def IsBoxPerfect {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (ℓ u : V → ℝ) (w : V → ℤ),
    (boxStableSetRegion G ℓ u).Nonempty →
    ∃ (xStar : V → ℝ) (yClique : Finset V →₀ ℤ) (yNonneg zUpper zLower : V → ℤ),
      xStar ∈ boxStableSetRegion G ℓ u ∧
      (∀ x ∈ boxStableSetRegion G ℓ u,
        ∑ v : V, (w v : ℝ) * x v ≤ ∑ v : V, (w v : ℝ) * xStar v) ∧
      IsBoxDualIntegralFeasible G w yClique yNonneg zUpper zLower ∧
      ∑ v : V, (w v : ℝ) * xStar v = boxDualObjective ℓ u yClique zUpper zLower

/-- Every line graph of a finite bipartite graph is box-perfect (Cameron–Edmonds / Schrijver 2003,
§65.6), proved via total unimodularity of the bipartite vertex–edge incidence matrix, strong LP
duality (`ineqLP_strong_duality_of_bddBelow`), and Hoffman–Kruskal integral LP attainment
(`hoffman_kruskal_integral_lp_min`). -/
theorem isBoxPerfect_lineGraph_of_isBipartite {W : Type*} [Finite W] {B : SimpleGraph W}
    [Fintype B.edgeSet] (hB : B.IsBipartite) : IsBoxPerfect B.lineGraph := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let E := B.edgeSet
  intro ℓ u w hne
  -- 1. On a bipartite graph, QSTAB(L(B)) is cut out by `x ≥ 0` and star-clique sums `≤ 1`.
  have hQ_iff : ∀ x : E → ℝ,
      x ∈ fractionalStableSetPolytope B.lineGraph ↔
        (∀ e : E, 0 ≤ x e) ∧ ∀ v : W, ∑ e ∈ starClique B v, x e ≤ 1 := by
    intro x
    rw [mem_fractionalStableSetPolytope_iff]
    refine ⟨fun ⟨h0, hcl⟩ ↦ ⟨h0, fun v ↦ hcl (starClique B v) (isClique_starClique B v)⟩,
      fun ⟨h0, hstar⟩ ↦ ⟨h0, fun K hK ↦ ?_⟩⟩
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨v, hv⟩ := exists_subset_starClique_of_isBipartite hB hKne hK
      calc
        ∑ e ∈ K, x e ≤ ∑ e ∈ starClique B v, x e :=
          Finset.sum_le_sum_of_subset_of_nonneg hv fun e _ _ ↦ h0 e
        _ ≤ 1 := hstar v
  -- 2. Build the totally unimodular primal/dual constraint matrices.
  let M_inc : Matrix W E ℤ := (B.incMatrix ℤ).submatrix id Subtype.val
  have hTU_inc : Optimization.CanonicalLP.IsTotallyUnimodular M_inc :=
    (Optimization.CanonicalLP.isTotallyUnimodular_bipartite_incMatrix hB).submatrix id Subtype.val
  let M₁ : Matrix (W ⊕ E) E ℤ := Matrix.fromRows M_inc (1 : Matrix E E ℤ)
  have hTU_M₁ : Optimization.CanonicalLP.IsTotallyUnimodular M₁ :=
    (Optimization.CanonicalLP.isTotallyUnimodular_fromRows_one_iff M_inc).mpr hTU_inc
  let M₂ : Matrix ((W ⊕ E) ⊕ E) E ℤ := Matrix.fromRows M₁ (-(1 : Matrix E E ℤ))
  have hTU_M₂ : Optimization.CanonicalLP.IsTotallyUnimodular M₂ :=
    (Optimization.CanonicalLP.isTotallyUnimodular_fromRows_neg_one_iff M₁).mpr hTU_M₁
  let mIdx := (W ⊕ E) ⊕ E
  let A_dual : Matrix E mIdx ℤ := -M₂ᵀ
  have hTU_dual : Optimization.CanonicalLP.IsTotallyUnimodular A_dual := hTU_M₂.transpose.neg
  let M₂_ℝ : Matrix mIdx E ℝ := M₂.map (Int.cast : ℤ → ℝ)
  let rVec : mIdx → ℝ := fun idx ↦ match idx with
    | .inl (.inl _) => 1
    | .inl (.inr e) => u e
    | .inr e => -ℓ e
  have hM_inc_mul : ∀ (x : E → ℝ) (v : W),
      ((M_inc.map (Int.cast : ℤ → ℝ)) *ᵥ x) v = ∑ e ∈ starClique B v, x e := by
    intro x v
    simp only [M_inc, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      incMatrix_apply', apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero, ite_mul,
      one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e
    rw [Finset.mem_filter, mem_starClique_iff]
    change (e ∈ Finset.univ ∧ ((e : Sym2 W) ∈ B.edgeSet ∧ v ∈ (e : Sym2 W))) ↔ v ∈ (e : Sym2 W)
    exact ⟨fun h ↦ h.2.2, fun hv ↦ ⟨Finset.mem_univ e, e.2, hv⟩⟩
  have hM₂_le_iff : ∀ x : E → ℝ,
      M₂_ℝ *ᵥ x ≤ rVec ↔
        (∀ v : W, ∑ e ∈ starClique B v, x e ≤ 1) ∧
        (∀ e : E, x e ≤ u e) ∧
        (∀ e : E, ℓ e ≤ x e) := by
    intro x
    rw [Pi.le_def]
    constructor
    · intro h
      refine ⟨fun v ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
      · have hv := h (.inl (.inl v))
        simpa [M₂_ℝ, M₂, M₁, rVec, ← hM_inc_mul x v, Matrix.mulVec, dotProduct] using hv
      · have he := h (.inl (.inr e))
        have h1 : (M₂_ℝ *ᵥ x) (.inl (.inr e)) = x e := by
          simp [M₂_ℝ, M₂, M₁, Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
        rwa [h1] at he
      · have he := h (.inr e)
        have h1 : (M₂_ℝ *ᵥ x) (.inr e) = -x e := by
          simp [M₂_ℝ, M₂, Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
        rw [h1] at he
        dsimp [rVec] at he
        linarith
    · rintro ⟨hstar, hu_le, hℓ_le⟩ idx
      rcases idx with (v | e) | e
      · simpa [M₂_ℝ, M₂, M₁, rVec, ← hM_inc_mul x v, Matrix.mulVec, dotProduct] using hstar v
      · have h1 : (M₂_ℝ *ᵥ x) (.inl (.inr e)) = x e := by
          simp [M₂_ℝ, M₂, M₁, Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
        rw [h1]
        exact hu_le e
      · have h1 : (M₂_ℝ *ᵥ x) (.inr e) = -x e := by
          simp [M₂_ℝ, M₂, Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
        rw [h1]
        dsimp [rVec]
        linarith [hℓ_le e]
  have hbox_iff : ∀ x : E → ℝ,
      x ∈ boxStableSetRegion B.lineGraph ℓ u ↔ 0 ≤ x ∧ M₂_ℝ *ᵥ x ≤ rVec := by
    intro x
    rw [mem_boxStableSetRegion_iff, hQ_iff, hM₂_le_iff]
    constructor
    · rintro ⟨⟨h0, hstar⟩, hbox⟩
      exact ⟨h0, hstar, fun e ↦ (hbox e).2, fun e ↦ (hbox e).1⟩
    · rintro ⟨h0, hstar, hu_le, hℓ_le⟩
      exact ⟨⟨h0, hstar⟩, fun e ↦ ⟨hℓ_le e, hu_le e⟩⟩
  -- 3. Strong LP duality on the primal inequality LP: min (-w) ⬝ᵥ x s.t. -M₂_ℝ x ≥ -rVec, x ≥ 0.
  let w_ℝ : E → ℝ := fun e ↦ (w e : ℝ)
  let P_lp : Optimization.CanonicalLP.InequalityLP (mIdx ⊕ E) E ℝ :=
    { A := Matrix.fromRows (-M₂_ℝ) (1 : Matrix E E ℝ)
      b := Sum.elim (-rVec) 0
      c := -w_ℝ }
  have hPrimal_iff : ∀ x : E → ℝ,
      P_lp.IsPrimalFeasible x ↔ x ∈ boxStableSetRegion B.lineGraph ℓ u := by
    intro x
    rw [Optimization.CanonicalLP.InequalityLP.isPrimalFeasible_iff, hbox_iff]
    dsimp only [P_lp]
    rw [Sum.forall]
    have hinl : (∀ i : mIdx, (-rVec) i ≤
        (Matrix.fromRows (-M₂_ℝ) (1 : Matrix E E ℝ) *ᵥ x) (.inl i)) ↔ M₂_ℝ *ᵥ x ≤ rVec := by
      rw [Pi.le_def]
      refine forall_congr' fun i ↦ ?_
      have hrow : (Matrix.fromRows (-M₂_ℝ) (1 : Matrix E E ℝ) *ᵥ x) (.inl i) = -(M₂_ℝ *ᵥ x) i := by
        simp [Matrix.mulVec, dotProduct]
      rw [hrow, Pi.neg_apply, neg_le_neg_iff]
    have hinr : (∀ e : E, (0 : E → ℝ) e ≤
        (Matrix.fromRows (-M₂_ℝ) (1 : Matrix E E ℝ) *ᵥ x) (.inr e)) ↔ 0 ≤ x := by
      rw [Pi.le_def]
      refine forall_congr' fun e ↦ ?_
      have hrow : (Matrix.fromRows (-M₂_ℝ) (1 : Matrix E E ℝ) *ᵥ x) (.inr e) = x e := by
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      rw [hrow]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hinl, hinr, and_comm]
  obtain ⟨x₀, hx₀⟩ := hne
  have hP_feas : ∃ x, P_lp.IsPrimalFeasible x := ⟨x₀, (hPrimal_iff x₀).mpr hx₀⟩
  have hP_bdd : BddBelow (P_lp.primalObj '' {x | P_lp.IsPrimalFeasible x}) := by
    refine ⟨-∑ e : E, |w_ℝ e|, ?_⟩
    rintro _ ⟨x, hxP, rfl⟩
    have hxB := (hPrimal_iff x).mp hxP
    have hx0 : ∀ e : E, 0 ≤ x e := hxB.1.1
    have hx1 : ∀ e : E, x e ≤ 1 := fun e ↦ le_one_of_mem_fractionalStableSetPolytope hxB.1 e
    rw [Optimization.CanonicalLP.InequalityLP.primalObj_eq]
    dsimp only [P_lp]
    rw [neg_dotProduct, neg_le_neg_iff]
    calc
      w_ℝ ⬝ᵥ x = ∑ e : E, w_ℝ e * x e := rfl
      _ ≤ ∑ e : E, |w_ℝ e| * 1 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          calc
            w_ℝ e * x e ≤ |w_ℝ e| * x e := mul_le_mul_of_nonneg_right (le_abs_self _) (hx0 e)
            _ ≤ |w_ℝ e| * 1 := mul_le_mul_of_nonneg_left (hx1 e) (abs_nonneg _)
      _ = ∑ e : E, |w_ℝ e| := by simp
  obtain ⟨xOpt, ηOpt, hxOpt, hηOpt, hValEq⟩ :=
    Optimization.CanonicalLP.ineqLP_strong_duality_of_bddBelow hP_feas hP_bdd
  have hxOpt_mem : xOpt ∈ boxStableSetRegion B.lineGraph ℓ u :=
    (hPrimal_iff xOpt).mp hxOpt.isPrimalFeasible
  have hxOpt_max : ∀ x ∈ boxStableSetRegion B.lineGraph ℓ u,
      ∑ e : E, (w e : ℝ) * x e ≤ ∑ e : E, (w e : ℝ) * xOpt e := by
    intro x hx
    have hle := hxOpt.le_primalObj ((hPrimal_iff x).mpr hx)
    rw [Optimization.CanonicalLP.InequalityLP.primalObj_eq,
      Optimization.CanonicalLP.InequalityLP.primalObj_eq] at hle
    dsimp only [P_lp] at hle
    rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hle
    exact hle
  -- 4. Apply Hoffman–Kruskal integral LP attainment on the dual polyhedron D_poly.
  let bDual : E → ℤ := -w
  let D_poly : Set (mIdx → ℝ) :=
    Optimization.CanonicalLP.nonnegHalfspacePolyhedron
      (A_dual.map (Int.cast : ℤ → ℝ)) (fun e ↦ (bDual e : ℝ))
  have hA_dual_cast : A_dual.map (Int.cast : ℤ → ℝ) = -M₂_ℝᵀ := by
    ext e i
    simp [A_dual, M₂_ℝ]
  let y₀ : mIdx → ℝ := fun i ↦ ηOpt (.inl i)
  have hy₀_mem : y₀ ∈ D_poly := by
    rw [Optimization.CanonicalLP.mem_nonnegHalfspacePolyhedron_iff, hA_dual_cast]
    refine ⟨fun i ↦ hηOpt.isDualFeasible.nonneg (.inl i), fun e ↦ ?_⟩
    have hcol := congrFun hηOpt.isDualFeasible.transpose_mulVec_eq e
    have hsplit : (P_lp.Aᵀ *ᵥ ηOpt) e = -(M₂_ℝᵀ *ᵥ y₀) e + ηOpt (.inr e) := by
      simp [P_lp, y₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    have hnn : 0 ≤ ηOpt (.inr e) := hηOpt.isDualFeasible.nonneg (.inr e)
    change (-M₂_ℝᵀ *ᵥ y₀) e ≤ (bDual e : ℝ)
    have hcol' : -(M₂_ℝᵀ *ᵥ y₀) e + ηOpt (.inr e) = -(w e : ℝ) := by
      simpa [P_lp, w_ℝ, hsplit] using hcol
    have hb : (bDual e : ℝ) = -(w e : ℝ) := by simp [bDual]
    have hneg : (-M₂_ℝᵀ *ᵥ y₀) e = -(M₂_ℝᵀ *ᵥ y₀) e := by
      simp [Matrix.mulVec, dotProduct]
    linarith
  have hy₀_val : rVec ⬝ᵥ y₀ = w_ℝ ⬝ᵥ xOpt := by
    have hdualObj : P_lp.dualObj ηOpt = -(rVec ⬝ᵥ y₀) := by
      simp [P_lp, Optimization.CanonicalLP.InequalityLP.dualObj_eq, y₀, dotProduct,
        Fintype.sum_sum_type]
    have hprimObj : P_lp.primalObj xOpt = -(w_ℝ ⬝ᵥ xOpt) := by
      simp [P_lp, Optimization.CanonicalLP.InequalityLP.primalObj_eq, neg_dotProduct]
    linarith [hValEq]
  have hweak_D : ∀ y ∈ D_poly, w_ℝ ⬝ᵥ xOpt ≤ rVec ⬝ᵥ y := by
    intro y hy
    rw [Optimization.CanonicalLP.mem_nonnegHalfspacePolyhedron_iff, hA_dual_cast] at hy
    obtain ⟨hx0, hxM⟩ := (hbox_iff xOpt).mp hxOpt_mem
    have hwy : w_ℝ ≤ M₂_ℝᵀ *ᵥ y := by
      intro e
      have he := hy.2 e
      have hb : (bDual e : ℝ) = -w_ℝ e := by simp [bDual, w_ℝ]
      have hneg : (-M₂_ℝᵀ *ᵥ y) e = -(M₂_ℝᵀ *ᵥ y) e := by
        simp [Matrix.mulVec, dotProduct]
      linarith
    calc
      w_ℝ ⬝ᵥ xOpt ≤ (M₂_ℝᵀ *ᵥ y) ⬝ᵥ xOpt :=
        Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (hwy e) (hx0 e)
      _ = y ⬝ᵥ (M₂_ℝ *ᵥ xOpt) := by rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      _ ≤ y ⬝ᵥ rVec :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxM i) (hy.1 i)
      _ = rVec ⬝ᵥ y := dotProduct_comm y rVec
  have hD_bdd : BddBelow ((rVec ⬝ᵥ ·) '' D_poly) := by
    refine ⟨w_ℝ ⬝ᵥ xOpt, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hweak_D y hy
  obtain ⟨yStar, hyStar_ext, hyStar_int, hyStar_min⟩ :=
    Optimization.CanonicalLP.hoffman_kruskal_integral_lp_min hTU_dual bDual rVec
      ⟨y₀, hy₀_mem⟩ hD_bdd
  have hyStar_mem : yStar ∈ D_poly := hyStar_ext.1
  have hyStar_eq_val : rVec ⬝ᵥ yStar = w_ℝ ⬝ᵥ xOpt := by
    apply le_antisymm
    · calc
        rVec ⬝ᵥ yStar ≤ rVec ⬝ᵥ y₀ := hyStar_min hy₀_mem
        _ = w_ℝ ⬝ᵥ xOpt := hy₀_val
    · exact hweak_D yStar hyStar_mem
  -- 5. Unpack integer dual coordinates from `yStar ∈ intPoints mIdx`.
  let zStar : mIdx → ℤ := fun i ↦ Classical.choose (mem_intPoints_iff.mp hyStar_int i)
  have hzStar_cast : ∀ i : mIdx, (zStar i : ℝ) = yStar i := fun i ↦
    Classical.choose_spec (mem_intPoints_iff.mp hyStar_int i)
  rw [Optimization.CanonicalLP.mem_nonnegHalfspacePolyhedron_iff, hA_dual_cast] at hyStar_mem
  have hzStar_nn : ∀ i : mIdx, 0 ≤ zStar i := by
    intro i
    have hi : (0 : ℝ) ≤ (zStar i : ℝ) := by rw [hzStar_cast]; exact hyStar_mem.1 i
    exact_mod_cast hi
  let yStarVert : W → ℤ := fun v ↦ zStar (.inl (.inl v))
  let zUpper : E → ℤ := fun e ↦ zStar (.inl (.inr e))
  let zLower : E → ℤ := fun e ↦ zStar (.inr e)
  let yClique : Finset E →₀ ℤ := ∑ v : W, Finsupp.single (starClique B v) (yStarVert v)
  have hyc_apply : ∀ (S : Finset W) (K : Finset E),
      (∑ v ∈ S, Finsupp.single (starClique B v) (yStarVert v)) K =
        ∑ v ∈ S, if starClique B v = K then yStarVert v else 0 := by
    intro S K
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a S ha ih =>
      rw [Finset.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih, Finset.sum_cons]
  have hyc_sum : ∀ {M : Type} [AddCommMonoid M] (g : Finset E → ℤ → M),
      (∀ K, g K 0 = 0) →
      (∀ K c₁ c₂, g K (c₁ + c₂) = g K c₁ + g K c₂) →
      ∀ S : Finset W,
        (∑ v ∈ S, Finsupp.single (starClique B v) (yStarVert v)).sum g =
          ∑ v ∈ S, g (starClique B v) (yStarVert v) := by
    intro M _ g hg0 hg_add S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a S ha ih =>
      rw [Finset.sum_cons, Finsupp.sum_add_index' hg0 hg_add,
        Finsupp.sum_single_index (hg0 _), ih, Finset.sum_cons]
  have hyClique_sum_ind : ∀ e : E,
      (yClique.sum fun K c ↦ (K : Set E).indicator (fun _ ↦ c) e) =
        ∑ v : W, M_inc v e * yStarVert v := by
    intro e
    have hlin : (yClique.sum fun K c ↦ (K : Set E).indicator (fun _ ↦ c) e) =
        ∑ v : W, ((starClique B v : Set E).indicator (fun _ ↦ yStarVert v) e) := by
      dsimp [yClique]
      exact hyc_sum (fun K c ↦ (K : Set E).indicator (fun _ ↦ c) e)
        (fun _ ↦ by simp)
        (fun a b₁ b₂ ↦ by by_cases he : e ∈ (a : Set E) <;> simp [he])
        Finset.univ
    rw [hlin]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ (e : Sym2 W)
    · have hmem : e ∈ (starClique B v : Set E) :=
        Finset.mem_coe.mpr ((mem_starClique_iff B v e).mpr hv)
      have hmem_inc : (e : Sym2 W) ∈ B.incidenceSet v := ⟨e.2, hv⟩
      have hinc : M_inc v e = 1 := by simp [M_inc, incMatrix_apply', hmem_inc]
      simp [hmem, hinc]
    · have hmem : e ∉ (starClique B v : Set E) :=
        mt (fun h ↦ (mem_starClique_iff B v e).mp (Finset.mem_coe.mp h)) hv
      have hnmem_inc : (e : Sym2 W) ∉ B.incidenceSet v := fun h ↦ hv h.2
      have hinc : M_inc v e = 0 := by simp [M_inc, incMatrix_apply', hnmem_inc]
      simp [hmem, hinc]
  let yNonneg : E → ℤ := fun e ↦
    (∑ v : W, M_inc v e * yStarVert v) + zUpper e - zLower e - w e
  have hyNonneg_nn : ∀ e : E, 0 ≤ yNonneg e := by
    intro e
    have he := hyStar_mem.2 e
    have hrow : (M₂_ℝᵀ *ᵥ yStar) e =
        ((∑ v : W, M_inc v e * yStarVert v) + zUpper e - zLower e : ℤ) := by
      have hy_eq : yStar = fun i ↦ (zStar i : ℝ) := funext fun i ↦ (hzStar_cast i).symm
      rw [hy_eq]
      dsimp only [M₂_ℝ, M₂, M₁, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        yStarVert, zUpper, zLower]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Matrix.map_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      have hsum_u : ∑ x : E, (((1 : Matrix E E ℤ) x e : ℝ) * (zStar (.inl (.inr x)) : ℝ)) =
          (zStar (.inl (.inr e)) : ℝ) := by
        rw [Finset.sum_eq_single e]
        · simp
        · intro x _ hxe; simp [hxe]
        · intro habs; exact False.elim (habs (Finset.mem_univ e))
      have hsum_l : ∑ x : E, (((-(1 : Matrix E E ℤ)) x e : ℝ) * (zStar (.inr x) : ℝ)) =
          -(zStar (.inr e) : ℝ) := by
        rw [Finset.sum_eq_single e]
        · simp
        · intro x _ hxe; simp [hxe]
        · intro habs; exact False.elim (habs (Finset.mem_univ e))
      rw [hsum_u, hsum_l]
      push_cast
      ring
    have hb : (bDual e : ℝ) = -(w e : ℝ) := by simp [bDual]
    have hneg : (-M₂_ℝᵀ *ᵥ yStar) e = -(M₂_ℝᵀ *ᵥ yStar) e := by
      simp [Matrix.mulVec, dotProduct]
    have hreal : (w e : ℝ) ≤
        (((∑ v : W, M_inc v e * yStarVert v) + zUpper e - zLower e : ℤ) : ℝ) := by
      linarith
    have hint_le : w e ≤ (∑ v : W, M_inc v e * yStarVert v) + zUpper e - zLower e := by
      exact_mod_cast hreal
    dsimp [yNonneg]
    omega
  refine ⟨xOpt, yClique, yNonneg, zUpper, zLower, hxOpt_mem, hxOpt_max, ?_, ?_⟩
  · refine ⟨fun K hK ↦ ?_, fun K ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
    · rw [Finsupp.mem_support_iff] at hK
      have hex : ∃ v : W, starClique B v = K := by
        by_contra! hall
        apply hK
        change (∑ v : W, Finsupp.single (starClique B v) (yStarVert v)) K = 0
        rw [hyc_apply Finset.univ K]
        exact Finset.sum_eq_zero fun v _ ↦ by simp [hall v]
      obtain ⟨v, rfl⟩ := hex
      exact isClique_starClique B v
    · change 0 ≤ (∑ v : W, Finsupp.single (starClique B v) (yStarVert v)) K
      rw [hyc_apply Finset.univ K]
      refine Finset.sum_nonneg fun v _ ↦ ?_
      by_cases hv : starClique B v = K
      · simp [hv, yStarVert, hzStar_nn]
      · simp [hv]
    · exact ⟨hyNonneg_nn e, hzStar_nn (.inl (.inr e)), hzStar_nn (.inr e)⟩
    · rw [hyClique_sum_ind e]
      dsimp [yNonneg]
      ring
  · have hyc_real : (yClique.sum fun _ c ↦ (c : ℝ)) = ∑ v : W, (yStarVert v : ℝ) := by
      dsimp [yClique]
      exact hyc_sum (fun _ c ↦ (c : ℝ))
        (fun _ ↦ Int.cast_zero)
        (fun _ b₁ b₂ ↦ Int.cast_add b₁ b₂)
        Finset.univ
    have hdual_eq : boxDualObjective ℓ u yClique zUpper zLower = rVec ⬝ᵥ yStar := by
      rw [boxDualObjective, hyc_real]
      have hy_eq : yStar = fun i ↦ (zStar i : ℝ) := funext fun i ↦ (hzStar_cast i).symm
      rw [hy_eq]
      dsimp only [dotProduct, rVec, yStarVert, zUpper, zLower]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hsum1 : ∑ v : W, (1 : ℝ) * (zStar (.inl (.inl v)) : ℝ) =
          ∑ v : W, (zStar (.inl (.inl v)) : ℝ) := by simp
      rw [hsum1, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    rw [hdual_eq, hyStar_eq_val]
    rfl

/-- **Theorem 5 (`\label{thm:lifts-box-perfect}`, ordered lift)**:
For any finite graph `G` and labeling `φ : V → ℕ`, the ordered lift `orderedLift G φ` is
box-perfect. -/
theorem isBoxPerfect_orderedLift {V : Type*} [Finite V] (G : SimpleGraph V) (φ : V → ℕ)
    [Fintype (orderedBipartiteCover G φ).edgeSet] :
    IsBoxPerfect (orderedLift G φ) :=
  isBoxPerfect_lineGraph_of_isBipartite (isBipartite_orderedBipartiteCover G φ)

/-- **Theorem 5 (`\label{thm:lifts-box-perfect}`, symmetric lift)**:
For any finite graph `G`, the symmetric lift `symmetricLift G` is box-perfect. -/
theorem isBoxPerfect_symmetricLift {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.bipartiteDoubleCover.edgeSet] :
    IsBoxPerfect (symmetricLift G) :=
  isBoxPerfect_lineGraph_of_isBipartite G.isBipartiteWith_bipartiteDoubleCover.isBipartite

/-- **Theorem 5 (`\label{thm:lifts-box-perfect}`, combined statement)**:
For any finite graph `G` and labeling `φ : V → ℕ`, both `orderedLift G φ` and `symmetricLift G` are
box-perfect. -/
theorem lifts_boxPerfect {V : Type*} [Finite V] (G : SimpleGraph V) (φ : V → ℕ)
    [Fintype (orderedBipartiteCover G φ).edgeSet] [Fintype G.bipartiteDoubleCover.edgeSet] :
    IsBoxPerfect (orderedLift G φ) ∧ IsBoxPerfect (symmetricLift G) :=
  ⟨isBoxPerfect_orderedLift G φ, isBoxPerfect_symmetricLift G⟩

private lemma boxStableSetRegion_pullback {A B : Type*}
    {GA : SimpleGraph A} {GB : SimpleGraph B} (ψ : GA ≃g GB) {ℓB uB xB : B → ℝ}
    (hx : xB ∈ boxStableSetRegion GB ℓB uB) :
    (xB ∘ ψ) ∈ boxStableSetRegion GA (ℓB ∘ ψ) (uB ∘ ψ) := by
  obtain ⟨hxQ, hxB⟩ := hx
  rw [mem_fractionalStableSetPolytope_iff] at hxQ
  refine ⟨?_, fun a ↦ hxB (ψ a)⟩
  rw [mem_fractionalStableSetPolytope_iff]
  refine ⟨fun a ↦ hxQ.1 (ψ a), fun K hK ↦ ?_⟩
  have hK' : GB.IsClique ((K.map ψ.toEquiv.toEmbedding : Finset B) : Set B) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Finset.mem_coe, Finset.mem_map] at hb₁ hb₂
    obtain ⟨a₁, ha₁, rfl⟩ := hb₁
    obtain ⟨a₂, ha₂, rfl⟩ := hb₂
    exact ψ.map_adj_iff.mpr (hK ha₁ ha₂ fun h ↦ hne (congrArg ψ h))
  exact (Finset.sum_map K ψ.toEquiv.toEmbedding xB).symm.trans_le (hxQ.2 _ hK')

/-- Graph isomorphisms preserve `IsBoxPerfect`. -/
theorem Iso.isBoxPerfect {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (φ : G ≃g H) (hG : IsBoxPerfect G) :
    IsBoxPerfect H := by
  intro ℓ u w ⟨x₀, hx₀⟩
  obtain ⟨xStar₁, yClique₁, yNonneg₁, zUpper₁, zLower₁, hxStar₁_mem, hxStar₁_max, hdual₁, hEq₁⟩ :=
    hG (ℓ ∘ φ) (u ∘ φ) (w ∘ φ) ⟨x₀ ∘ φ, boxStableSetRegion_pullback φ hx₀⟩
  let eFin : Finset V₁ ≃ Finset V₂ := Equiv.finsetCongr φ.toEquiv
  let xStar : V₂ → ℝ := xStar₁ ∘ φ.symm
  let yClique : Finset V₂ →₀ ℤ := yClique₁.equivMapDomain eFin
  let yNonneg : V₂ → ℤ := yNonneg₁ ∘ φ.symm
  let zUpper : V₂ → ℤ := zUpper₁ ∘ φ.symm
  let zLower : V₂ → ℤ := zLower₁ ∘ φ.symm
  have hxStar_mem : xStar ∈ boxStableSetRegion H ℓ u := by
    have h := boxStableSetRegion_pullback φ.symm hxStar₁_mem
    have hℓ : (ℓ ∘ φ) ∘ φ.symm = ℓ := by ext b; simp
    have hu : (u ∘ φ) ∘ φ.symm = u := by ext b; simp
    rwa [hℓ, hu] at h
  have hsum_xStar : ∑ b : V₂, (w b : ℝ) * xStar b = ∑ a : V₁, (w (φ a) : ℝ) * xStar₁ a := by
    rw [← φ.toEquiv.sum_comp]
    simp [xStar]
  refine ⟨xStar, yClique, yNonneg, zUpper, zLower, hxStar_mem, ?_, ?_, ?_⟩
  · intro x hx
    rw [hsum_xStar, ← φ.toEquiv.sum_comp]
    exact hxStar₁_max (x ∘ φ) (boxStableSetRegion_pullback φ hx)
  · obtain ⟨hcl₁, hyc₁, hb₁, hbal₁⟩ := hdual₁
    refine ⟨?_, fun L ↦ ?_, fun b ↦ hb₁ (φ.symm b), fun b ↦ ?_⟩
    · intro L hL
      have hK_mem : eFin.symm L ∈ yClique₁.support := by
        rw [Finsupp.mem_support_iff] at hL ⊢
        simpa [yClique, Finsupp.equivMapDomain_apply] using hL
      have hK_cl := hcl₁ (eFin.symm L) hK_mem
      intro b₁ hb₁ b₂ hb₂ hne
      have ha₁ : φ.symm b₁ ∈ (eFin.symm L : Set V₁) := by
        rw [Finset.mem_coe, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, Finset.mem_map]
        exact ⟨b₁, hb₁, rfl⟩
      have ha₂ : φ.symm b₂ ∈ (eFin.symm L : Set V₁) := by
        rw [Finset.mem_coe, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, Finset.mem_map]
        exact ⟨b₂, hb₂, rfl⟩
      exact φ.symm.map_adj_iff.mp (hK_cl ha₁ ha₂ fun h ↦ hne (φ.symm.injective h))
    · simpa [yClique, Finsupp.equivMapDomain_apply] using hyc₁ (eFin.symm L)
    · have hsum_ind :
          (yClique.sum fun L c ↦ (L : Set V₂).indicator (fun _ ↦ c) b) =
            yClique₁.sum fun K c ↦ (K : Set V₁).indicator (fun _ ↦ c) (φ.symm b) := by
        rw [Finsupp.sum_equivMapDomain]
        refine Finsupp.sum_congr fun K _ ↦ ?_
        have hmem_iff : b ∈ (eFin K : Set V₂) ↔ φ.symm b ∈ (K : Set V₁) := by
          rw [Finset.mem_coe, Finset.mem_coe, Equiv.finsetCongr_apply, Finset.mem_map]
          exact ⟨fun ⟨a, ha, hab⟩ ↦ by
              have heq : φ.symm b = a := by
                rw [← hab]
                exact φ.toEquiv.symm_apply_apply a
              rwa [heq],
            fun ha ↦ ⟨φ.symm b, ha, φ.apply_symm_apply b⟩⟩
        by_cases hbK : φ.symm b ∈ (K : Set V₁)
        · simp [hmem_iff.mpr hbK, hbK]
        · have hnb : b ∉ (eFin K : Set V₂) := mt hmem_iff.mp hbK
          simp [hnb, hbK]
      rw [hsum_ind]
      simpa [yNonneg, zUpper, zLower] using hbal₁ (φ.symm b)
  · rw [hsum_xStar]
    have hdual_eq : boxDualObjective ℓ u yClique zUpper zLower =
        boxDualObjective (ℓ ∘ φ) (u ∘ φ) yClique₁ zUpper₁ zLower₁ := by
      dsimp [boxDualObjective]
      rw [Finsupp.sum_equivMapDomain, ← φ.toEquiv.sum_comp]
      simp [zUpper, zLower]
    rw [hdual_eq]
    exact hEq₁

/-! ### 4. Strict Separation Witness: The Hajós ($3$-Sun) Graph is Perfect but Not Box-Perfect -/

/-- The $6$-vertex Hajós ($3$-sun) graph: central triangle `{3, 4, 5}` with outer degree-$2$
vertices `0 ~ {3, 4}`, `1 ~ {4, 5}`, and `2 ~ {5, 3}`. -/
def hajosGraph : SimpleGraph (Fin 6) where
  Adj a b :=
    ([(3, 4), (4, 5), (5, 3), (0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 3)] :
      List (Fin 6 × Fin 6)).any
      (fun p ↦ (a == p.1 && b == p.2) || (a == p.2 && b == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Scoped decidability instance for adjacency in `hajosGraph`. -/
scoped instance instDecidableRelHajosGraphAdj : DecidableRel hajosGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- `hajosGraph` is chordal, witnessed by eliminating the simplicial outer vertices `0, 1, 2`
before the central triangle `3, 4, 5`. -/
theorem isChordal_hajosGraph : hajosGraph.IsChordal := by
  rw [isChordal_iff_exists_isPerfectElimination]
  refine ⟨finCongr (Fintype.card_fin 6), ?_⟩
  rw [isPerfectElimination_iff]
  decide

/-- `hajosGraph` is perfect (`IsPerfect`), since every chordal graph is perfect. -/
theorem isPerfect_hajosGraph : hajosGraph.IsPerfect :=
  isChordal_hajosGraph.isPerfect

/-- `hajosGraph` is **not** box-perfect (`¬ IsBoxPerfect hajosGraph`), witnessing that box-perfect
graphs form a proper subclass of perfect (and even chordal) graphs (Schrijver 2003, §65.6):
for box bounds `0 ≤ x ≤ (1/2, 1/2, 1/2, 1, 1, 1)` and unit weights `w = 1`, the maximum primal
value is `9/4`, whereas every integral dual certificate has half-integral objective value. -/
theorem not_isBoxPerfect_hajosGraph : ¬ IsBoxPerfect hajosGraph := by
  intro hbox
  let ℓ : Fin 6 → ℝ := fun _ ↦ 0
  let u : Fin 6 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1, 1, 1]
  let w : Fin 6 → ℤ := fun _ ↦ 1
  let x₀ : Fin 6 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 4, 1 / 4, 1 / 4]
  have hx₀_nn : ∀ v : Fin 6, 0 ≤ x₀ v := fun v ↦ by
    fin_cases v <;> norm_num [x₀]
  have hx₀_mem : x₀ ∈ boxStableSetRegion hajosGraph ℓ u := by
    refine ⟨(mem_fractionalStableSetPolytope_iff hajosGraph x₀).mpr ⟨hx₀_nn, fun K hK ↦ ?_⟩,
      fun v ↦ ?_⟩
    · by_cases h0 : (0 : Fin 6) ∈ K
      · have hsub : K ⊆ ({0, 3, 4} : Finset (Fin 6)) := by
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; decide
          · have hadj : hajosGraph.Adj 0 v := hK h0 hv (Ne.symm hv0)
            fin_cases v <;> revert hadj hv0 <;> decide
        calc
          ∑ v ∈ K, x₀ v ≤ ∑ v ∈ ({0, 3, 4} : Finset (Fin 6)), x₀ v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hx₀_nn v
          _ = 1 := by norm_num [x₀]
      · by_cases h1 : (1 : Fin 6) ∈ K
        · have hsub : K ⊆ ({1, 4, 5} : Finset (Fin 6)) := by
            intro v hv
            by_cases hv1 : v = 1
            · subst hv1; decide
            · have hadj : hajosGraph.Adj 1 v := hK h1 hv (Ne.symm hv1)
              fin_cases v <;> revert hadj hv1 <;> decide
          calc
            ∑ v ∈ K, x₀ v ≤ ∑ v ∈ ({1, 4, 5} : Finset (Fin 6)), x₀ v :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hx₀_nn v
            _ = 1 := by norm_num [x₀]
        · by_cases h2 : (2 : Fin 6) ∈ K
          · have hsub : K ⊆ ({2, 5, 3} : Finset (Fin 6)) := by
              intro v hv
              by_cases hv2 : v = 2
              · subst hv2; decide
              · have hadj : hajosGraph.Adj 2 v := hK h2 hv (Ne.symm hv2)
                fin_cases v <;> revert hadj hv2 <;> decide
            calc
              ∑ v ∈ K, x₀ v ≤ ∑ v ∈ ({2, 5, 3} : Finset (Fin 6)), x₀ v :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hx₀_nn v
              _ = 1 := by norm_num [x₀]
          · have hsub : K ⊆ ({3, 4, 5} : Finset (Fin 6)) := by
              intro v hv
              fin_cases v
              · exact False.elim (h0 hv)
              · exact False.elim (h1 hv)
              · exact False.elim (h2 hv)
              · decide
              · decide
              · decide
            calc
              ∑ v ∈ K, x₀ v ≤ ∑ v ∈ ({3, 4, 5} : Finset (Fin 6)), x₀ v :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hx₀_nn v
              _ ≤ 1 := by norm_num [x₀]
    · fin_cases v <;> norm_num [ℓ, u, x₀]
  obtain ⟨xStar, yClique, yNonneg, zUpper, zLower, hxStar_mem, hxStar_max, -, hEqDual⟩ :=
    hbox ℓ u w ⟨x₀, hx₀_mem⟩
  have hlow : (9 / 4 : ℝ) ≤ ∑ v : Fin 6, (w v : ℝ) * xStar v := by
    have h0 : ∑ v : Fin 6, (w v : ℝ) * x₀ v = 9 / 4 := by
      simp [Fin.sum_univ_six, w, x₀]
      norm_num
    rw [← h0]
    exact hxStar_max x₀ hx₀_mem
  have hhigh : ∑ v : Fin 6, (w v : ℝ) * xStar v ≤ 9 / 4 := by
    obtain ⟨hxQ, hxB⟩ := hxStar_mem
    rw [mem_fractionalStableSetPolytope_iff] at hxQ
    have hc0 : xStar 0 + xStar 3 + xStar 4 ≤ 1 := by
      have h := hxQ.2 ({0, 3, 4} : Finset (Fin 6)) (by decide)
      simpa [add_assoc] using h
    have hc1 : xStar 1 + xStar 4 + xStar 5 ≤ 1 := by
      have h := hxQ.2 ({1, 4, 5} : Finset (Fin 6)) (by decide)
      simpa [add_assoc] using h
    have hc2 : xStar 2 + xStar 5 + xStar 3 ≤ 1 := by
      have h := hxQ.2 ({2, 5, 3} : Finset (Fin 6)) (by decide)
      simpa [add_assoc] using h
    have hu0 : xStar 0 ≤ 1 / 2 := by simpa [u] using (hxB 0).2
    have hu1 : xStar 1 ≤ 1 / 2 := by simpa [u] using (hxB 1).2
    have hu2 : xStar 2 ≤ 1 / 2 := by simpa [u] using (hxB 2).2
    have hsum : ∑ v : Fin 6, (w v : ℝ) * xStar v =
        xStar 0 + xStar 1 + xStar 2 + xStar 3 + xStar 4 + xStar 5 := by
      simp [Fin.sum_univ_six, w]
    rw [hsum]
    linarith [hc0, hc1, hc2, hu0, hu1, hu2]
  have hval : boxDualObjective ℓ u yClique zUpper zLower = 9 / 4 :=
    le_antisymm (hEqDual ▸ hhigh) (hEqDual ▸ hlow)
  let Z : ℤ := 2 * (yClique.sum fun _ c ↦ c) + zUpper 0 + zUpper 1 + zUpper 2 +
    2 * zUpper 3 + 2 * zUpper 4 + 2 * zUpper 5
  have hZ_eq : (Z : ℝ) = 2 * boxDualObjective ℓ u yClique zUpper zLower := by
    simp only [Z, boxDualObjective, Fin.sum_univ_six, ℓ, u, mul_zero, sub_zero]
    push_cast
    ring
  have hZ_nine_halves : (Z : ℝ) = 9 / 2 := by
    rw [hZ_eq, hval]
    norm_num
  rcases (by omega : Z ≤ 4 ∨ 5 ≤ Z) with hle4 | hge5
  · have h4 : (Z : ℝ) ≤ 4 := by exact_mod_cast hle4
    linarith
  · have h5 : (5 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hge5
    linarith

end BoxPerfection

end Papers.arxiv_2507_23231
