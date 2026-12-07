module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Buslov, "Splitting a graph by a
   given partition of the set of vertices based on the minimum weight of the induced trees",
   arXiv:2507.11909 (v2) (2025-09-21), https://arxiv.org/abs/2507.11909v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11909.MinimalPrincipals

/-!
# Concrete 9-Vertex Witness from Figures 1–3 (`Splitting.tex` lines 255–501, 733–853)

Formalizes the 9-vertex, 20-arc weighted digraph `Ψ` on `Fin 9` (`0 = s`, `1 = t`, `2 = p`,
`3 = x`, `4 = u`, `5 = r`, `6 = y`, `7 = v`, `8 = q`) with partition `ℵ = {X, Y, Z}` where
`X = {s, t, x, u}`, `Y = {y, v}`, and `Z = {p, r, q}` from Figures 1–3 of V. A. Buslov,
*Splitting a graph by a given partition of the set of vertices based on the minimum weight of the
induced trees* (`Splitting.tex`, `arXiv:2507.11909v2`), establishing:

* joint non-vacuity of `IsTreeDivisibleBy` (`figNineDigraph_isTreeDivisibleBy`);
* exact subset tree weights `λ^•_X = 3`, `λ^•_Y = 5`, `λ^•_Z = 3`, exact splitting digraph
  arcs `(X, Y), (Y, X), (X, Z), (Z, Y)`, exact partition-arc tree weights `λ_{XY} = 8`,
  `λ_{YX} = 8`, `λ_{XZ} = 5`, `λ_{ZY} = 5`, and exact splitting weights `ψ^ℵ_{XY} = 5`,
  `ψ^ℵ_{YX} = 3`, `ψ^ℵ_{XZ} = 2`, `ψ^ℵ_{ZY} = 2` (`figNine_exact_weights`);
* Figures 2–3 forests `F` and `H` sharing representative `F' = H'` with `f^ℵ_{XY} = 4 < 5 =
  ψ^ℵ_{XY} < 6 = h^ℵ_{XY}` (`figNine_figureTwo_witness`), minimal principal witness for the
  strict inequality `ψ^ℵ_{XY} = 5 > 4 = f^ℵ_{XY}` in **Theorem 2**
  (`figNine_theorem2_strict_witness`), and lightweight inclusion `F ≤ hat Ψ`, `¬ (H ≤ hat Ψ)`
  (`figNine_figureThree_lightweight_witness`).
-/

public section

open Finset Function Relation Digraph

namespace Papers.arxiv_2507_11909

section FiguresOneToThreeWitness

/-- The 9-vertex, 20-arc weighted digraph `Ψ` of Figure 1 (`Splitting.tex` lines 255–326). -/
@[expose] def figNineDigraph : Digraph (Fin 9) where
  Adj a b :=
    (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ -- (s,x):1, (x,s):2
    (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ -- (t,s):3, (t,x):1
    (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ -- (t,u):3, (u,t):2
    (a = 3 ∧ b = 4) ∨                   -- (x,u):1
    (a = 3 ∧ b = 6) ∨ (a = 6 ∧ b = 3) ∨ -- (x,y):4, (y,x):1
    (a = 4 ∧ b = 7) ∨ (a = 7 ∧ b = 4) ∨ -- (u,v):7, (v,u):4 (L277/315, L278/325)
    (a = 4 ∧ b = 6) ∨                   -- (u,y):6
    (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) ∨ -- (y,v):5, (v,y):7
    (a = 1 ∧ b = 2) ∨ (a = 5 ∧ b = 7) ∨ -- (t,p):1, (r,v):1 (L283/317, L282/318)
    (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) ∨ -- (p,r):2, (r,p):2
    (a = 8 ∧ b = 5) ∨ (a = 5 ∧ b = 8)   -- (q,r):2, (r,q):1

private instance instDecidableRelFigNineDigraphAdj : DecidableRel figNineDigraph.Adj :=
  fun a b ↦ by simp only [figNineDigraph]; infer_instance

private def figNineWeightNat (a b : Fin 9) : ℕ :=
  if a = 0 ∧ b = 3 then 1
  else if a = 3 ∧ b = 0 then 2
  else if a = 1 ∧ b = 0 then 3
  else if a = 1 ∧ b = 3 then 1
  else if a = 1 ∧ b = 4 then 3
  else if a = 4 ∧ b = 1 then 2
  else if a = 3 ∧ b = 4 then 1
  else if a = 3 ∧ b = 6 then 4
  else if a = 6 ∧ b = 3 then 1
  else if a = 4 ∧ b = 7 then 7
  else if a = 7 ∧ b = 4 then 4
  else if a = 4 ∧ b = 6 then 6
  else if a = 6 ∧ b = 7 then 5
  else if a = 7 ∧ b = 6 then 7
  else if a = 1 ∧ b = 2 then 1
  else if a = 5 ∧ b = 7 then 1
  else if a = 2 ∧ b = 5 then 2
  else if a = 5 ∧ b = 2 then 2
  else if a = 8 ∧ b = 5 then 2
  else if a = 5 ∧ b = 8 then 1
  else 0

/-- Arc weight function `ψ` of Figure 1 (`Splitting.tex` lines 306–326, 385).
For vertical pair `(u, v)` (`x = 26`, down) and `(v, u)` (`x = 27`, up), the left label `(23, 13)`
assigns weight `7` to `(u, v)` and the right label `(28, 13)` assigns weight `4` to `(v, u)`,
matching `λ_{XY} = 8` and Figure 3 (`hat Ψ`). -/
def figNineWeight (a b : Fin 9) : ℝ := (figNineWeightNat a b : ℝ)

private lemma figNineWeight_eq_nat (a b : Fin 9) :
    figNineWeight a b = (figNineWeightNat a b : ℝ) := rfl

/-- Partition `ℵ = {X, Y, Z}` where `X = {s,t,x,u}`, `Y = {y,v}`, `Z = {p,r,q}`. -/
@[expose] def figNinePartition : Finpartition (Finset.univ : Finset (Fin 9)) where
  parts := {{0, 1, 3, 4}, {6, 7}, {2, 5, 8}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    all_goals first | exact (hne rfl).elim |
      (dsimp only [Function.onFun, id]; rw [Finset.disjoint_left]; intro x h1 h2;
       fin_cases x <;> simp at h1 h2)
  sup_parts := by
    ext x
    fin_cases x <;> simp [Finset.sup_insert, Finset.sup_singleton]
  bot_notMem := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> exact absurd h (by decide)

/-- Minimum-weight tree on `X = {0,1,3,4}` rooted at `u = 4`: `(s,x), (t,x), (x,u)` (weight `3`,
`Splitting.tex` line 385). -/
private def figNineTreeX : Subdigraph figNineDigraph where
  verts := ({0, 1, 3, 4} : Finset (Fin 9))
  arcs := {p | (p.1 = 0 ∧ p.2 = 3) ∨ (p.1 = 1 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 4)}
  adj_sub' := by intro a b h; unfold figNineDigraph; grind
  fst_mem' := by intro a b h; simp; grind
  snd_mem' := by intro a b h; simp; grind

/-- Minimum-weight tree on `Y = {6,7}` rooted at `v = 7`: `(y,v)` (weight `5`). -/
private def figNineTreeY : Subdigraph figNineDigraph where
  verts := ({6, 7} : Finset (Fin 9))
  arcs := {p | p.1 = 6 ∧ p.2 = 7}
  adj_sub' := by intro a b h; unfold figNineDigraph; grind
  fst_mem' := by intro a b h; simp; grind
  snd_mem' := by intro a b h; simp; grind

/-- Minimum-weight tree on `Z = {2,5,8}` rooted at `q = 8`: `(p,r), (r,q)` (weight `3`). -/
private def figNineTreeZ : Subdigraph figNineDigraph where
  verts := ({2, 5, 8} : Finset (Fin 9))
  arcs := {p | (p.1 = 2 ∧ p.2 = 5) ∨ (p.1 = 5 ∧ p.2 = 8)}
  adj_sub' := by intro a b h; unfold figNineDigraph; grind
  fst_mem' := by intro a b h; simp; grind
  snd_mem' := by intro a b h; simp; grind

/-- Minimum-weight partition-arc tree in `T_{XY}`: `(u,t), (t,x), (s,x), (x,y)` (weight `8`,
`Splitting.tex` line 385). -/
private def figNineTreeXY : Subdigraph figNineDigraph where
  verts := ({0, 1, 3, 4, 6} : Finset (Fin 9))
  arcs := {p | (p.1 = 4 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 3) ∨ (p.1 = 0 ∧ p.2 = 3) ∨
    (p.1 = 3 ∧ p.2 = 6)}
  adj_sub' := by intro a b h; unfold figNineDigraph; grind
  fst_mem' := by intro a b h; simp; grind
  snd_mem' := by intro a b h; simp; grind

/-- Minimum-weight partition-arc tree in `T_{YX}`: `(v,y), (y,x)` (weight `8`). -/
private def figNineTreeYX : Subdigraph figNineDigraph where
  verts := ({3, 6, 7} : Finset (Fin 9))
  arcs := {p | (p.1 = 7 ∧ p.2 = 6) ∨ (p.1 = 6 ∧ p.2 = 3)}
  adj_sub' := by intro a b h; unfold figNineDigraph; grind
  fst_mem' := by intro a b h; simp; grind
  snd_mem' := by intro a b h; simp; grind

/-- Minimum-weight partition-arc tree in `T_{XZ}`: `(s,x), (x,u), (u,t), (t,p)` (weight `5`). -/
private def figNineTreeXZ : Subdigraph figNineDigraph where
  verts := ({0, 1, 2, 3, 4} : Finset (Fin 9))
  arcs := {p | (p.1 = 0 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 4) ∨ (p.1 = 4 ∧ p.2 = 1) ∨
    (p.1 = 1 ∧ p.2 = 2)}
  adj_sub' := by intro a b h; unfold figNineDigraph; grind
  fst_mem' := by intro a b h; simp; grind
  snd_mem' := by intro a b h; simp; grind

/-- Minimum-weight partition-arc tree in `T_{ZY}`: `(p,r), (q,r), (r,v)` (weight `5`). -/
private def figNineTreeZY : Subdigraph figNineDigraph where
  verts := ({2, 5, 7, 8} : Finset (Fin 9))
  arcs := {p | (p.1 = 2 ∧ p.2 = 5) ∨ (p.1 = 8 ∧ p.2 = 5) ∨ (p.1 = 5 ∧ p.2 = 7)}
  adj_sub' := by intro a b h; unfold figNineDigraph; grind
  fst_mem' := by intro a b h; simp; grind
  snd_mem' := by intro a b h; simp; grind

private lemma figNineTreeX_adj (a b : Fin 9) :
    figNineTreeX.Adj a b ↔ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 4) := by rfl
private lemma figNineTreeY_adj (a b : Fin 9) : figNineTreeY.Adj a b ↔ a = 6 ∧ b = 7 := by rfl
private lemma figNineTreeZ_adj (a b : Fin 9) :
    figNineTreeZ.Adj a b ↔ (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 8) := by rfl
private lemma figNineTreeXY_adj (a b : Fin 9) :
    figNineTreeXY.Adj a b ↔
      (a = 4 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 6) := by rfl
private lemma figNineTreeYX_adj (a b : Fin 9) :
    figNineTreeYX.Adj a b ↔ (a = 7 ∧ b = 6) ∨ (a = 6 ∧ b = 3) := by rfl
private lemma figNineTreeXZ_adj (a b : Fin 9) :
    figNineTreeXZ.Adj a b ↔
      (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by rfl
private lemma figNineTreeZY_adj (a b : Fin 9) :
    figNineTreeZY.Adj a b ↔
      (a = 2 ∧ b = 5) ∨ (a = 8 ∧ b = 5) ∨ (a = 5 ∧ b = 7) := by rfl

private lemma figNine_isSubsetTree_of_height_and_reach {T : Subdigraph figNineDigraph}
    {D : Finset (Fin 9)} (hverts : T.verts = (D : Set (Fin 9))) (h : Fin 9 → ℕ)
    (hdec : ∀ a b, T.Adj a b → h b < h a)
    (hout : ∀ v u₁ u₂, T.Adj v u₁ → T.Adj v u₂ → u₁ = u₂)
    (q : Fin 9) (hq : q ∈ D)
    (hreach : ∀ u ∈ D, ReflTransGen (fun a b ↦ T.Adj a b) u q) :
    T.IsSubsetTree (D : Set (Fin 9)) := by
  refine ⟨hverts, ⟨?_, ?_⟩, ?_⟩
  · intro v hcycle
    have hlt : ∀ {a b : T.verts}, TransGen T.coe.reverse.Adj a b → h a.1 < h b.1 := by
      intro a b hab
      induction hab with
      | single h1 =>
        rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h1
        exact hdec _ _ h1
      | tail _ h1 ih =>
        rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h1
        exact lt_trans ih (hdec _ _ h1)
    exact Nat.lt_irrefl _ (hlt hcycle)
  · intro v u₁ u₂ h1 h2
    rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h1 h2
    exact Subtype.ext (hout _ _ _ h1 h2)
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    have h_reach : ∀ {x y : Fin 9}, ReflTransGen (fun a b ↦ T.Adj a b) x y →
        ∀ (hx : x ∈ T.verts) (hy : y ∈ T.verts),
          T.coe.toSimpleGraphInclusive.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hr hx hy
      induction hr with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail b c _ hbc ih =>
        have hb : b ∈ T.verts := T.fst_mem hbc
        have hne : (⟨b, hb⟩ : T.verts) ≠ ⟨c, hy⟩ := fun heq ↦ by
          have hbc_eq : b = c := congrArg Subtype.val heq
          subst hbc_eq; exact Nat.lt_irrefl _ (hdec _ _ hbc)
        exact (ih hb).trans
          (SimpleGraph.Adj.reachable ⟨hne, .inl ((Subdigraph.coe_adj T _ _).mpr hbc)⟩)
    refine ⟨⟨q, hverts ▸ Finset.mem_coe.mpr hq⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    have huD : u ∈ D := by simpa [hverts] using hu
    exact (h_reach (hreach u huD) hu (hverts ▸ Finset.mem_coe.mpr hq)).symm

private lemma figNineTreeX_isSubsetTree :
    figNineTreeX.IsSubsetTree (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) := by
  refine figNine_isSubsetTree_of_height_and_reach (by simp [figNineTreeX])
    (fun i ↦ if i = 4 then 0 else if i = 3 then 1 else 2)
    (by intro a b h; dsimp [figNineTreeX] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeX] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢)
    4 (by decide) fun u hu ↦ ?_
  fin_cases u <;> simp at hu
  · exact ReflTransGen.tail (ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))
      (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact ReflTransGen.tail (ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact ReflTransGen.refl

private lemma figNineTreeY_isSubsetTree :
    figNineTreeY.IsSubsetTree (({6, 7} : Finset (Fin 9)) : Set (Fin 9)) := by
  refine figNine_isSubsetTree_of_height_and_reach (by simp [figNineTreeY])
    (fun i ↦ if i = 7 then 0 else 1)
    (by intro a b h; dsimp [figNineTreeY] at h; rcases h with ⟨rfl, rfl⟩; decide)
    (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeY] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨_, rfl⟩; rfl)
    7 (by decide) fun u hu ↦ ?_
  fin_cases u <;> simp at hu
  · exact ReflTransGen.single ⟨rfl, rfl⟩
  · exact ReflTransGen.refl

private lemma figNineTreeZ_isSubsetTree :
    figNineTreeZ.IsSubsetTree (({2, 5, 8} : Finset (Fin 9)) : Set (Fin 9)) := by
  refine figNine_isSubsetTree_of_height_and_reach (by simp [figNineTreeZ])
    (fun i ↦ if i = 8 then 0 else if i = 5 then 1 else 2)
    (by intro a b h; dsimp [figNineTreeZ] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeZ] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢)
    8 (by decide) fun u hu ↦ ?_
  fin_cases u <;> simp at hu
  · exact ReflTransGen.tail (ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)
  · exact ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)
  · exact ReflTransGen.refl

/-- `figNineDigraph` is tree-divisible by `figNinePartition`, establishing joint non-vacuity of
`IsTreeDivisibleBy` on the 9-vertex 3-part digraph of Figures 1–3. -/
theorem figNineDigraph_isTreeDivisibleBy :
    IsTreeDivisibleBy figNineDigraph figNinePartition := by
  intro D hD
  have hmem : D = {0, 1, 3, 4} ∨ D = {6, 7} ∨ D = {2, 5, 8} := by
    simpa [figNinePartition] using hD
  rcases hmem with rfl | rfl | rfl
  · exact ⟨figNineTreeX, figNineTreeX_isSubsetTree⟩
  · exact ⟨figNineTreeY, figNineTreeY_isSubsetTree⟩
  · exact ⟨figNineTreeZ, figNineTreeZ_isSubsetTree⟩

private lemma figNine_subdigraph_totalWeight_eq {T : Subdigraph figNineDigraph}
    {S : Finset (Fin 9 × Fin 9)} (hS : ∀ a b, T.Adj a b ↔ (a, b) ∈ S) :
    T.totalWeight figNineWeight = ∑ p ∈ S, figNineWeight p.1 p.2 := by
  simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
  have hfilter : (@Finset.filter (Fin 9 × Fin 9)
      (fun p : Fin 9 × Fin 9 ↦ p.1 ∈ Set.univ ∧ T.toDigraph.Adj p.1 p.2)
      (Classical.decPred _) Finset.univ) = S := by
    ext ⟨a, b⟩
    simpa [Finset.mem_filter, Subdigraph.toDigraph_adj] using hS a b
  rw [hfilter]

private lemma figNineTreeX_totalWeight : figNineTreeX.totalWeight figNineWeight = 3 := by
  rw [figNine_subdigraph_totalWeight_eq (S := {(0, 3), (1, 3), (3, 4)})
    (by intro a b; simp [figNineTreeX_adj])]
  norm_num [figNineWeight, figNineWeightNat]

private lemma figNineTreeY_totalWeight : figNineTreeY.totalWeight figNineWeight = 5 := by
  rw [figNine_subdigraph_totalWeight_eq (S := {(6, 7)}) (by intro a b; simp [figNineTreeY_adj])]
  norm_num [figNineWeight, figNineWeightNat]

private lemma figNineTreeZ_totalWeight : figNineTreeZ.totalWeight figNineWeight = 3 := by
  rw [figNine_subdigraph_totalWeight_eq (S := {(2, 5), (5, 8)})
    (by intro a b; simp [figNineTreeZ_adj])]
  norm_num [figNineWeight, figNineWeightNat]

private lemma figNineTreeXY_totalWeight : figNineTreeXY.totalWeight figNineWeight = 8 := by
  rw [figNine_subdigraph_totalWeight_eq (S := {(4, 1), (1, 3), (0, 3), (3, 6)})
    (by intro a b; simp [figNineTreeXY_adj])]
  norm_num [figNineWeight, figNineWeightNat]

private lemma figNineTreeYX_totalWeight : figNineTreeYX.totalWeight figNineWeight = 8 := by
  rw [figNine_subdigraph_totalWeight_eq (S := {(7, 6), (6, 3)})
    (by intro a b; simp [figNineTreeYX_adj])]
  norm_num [figNineWeight, figNineWeightNat]

private lemma figNineTreeXZ_totalWeight : figNineTreeXZ.totalWeight figNineWeight = 5 := by
  rw [figNine_subdigraph_totalWeight_eq (S := {(0, 3), (3, 4), (4, 1), (1, 2)})
    (by intro a b; simp [figNineTreeXZ_adj])]
  norm_num [figNineWeight, figNineWeightNat]

private lemma figNineTreeZY_totalWeight : figNineTreeZY.totalWeight figNineWeight = 5 := by
  rw [figNine_subdigraph_totalWeight_eq (S := {(2, 5), (8, 5), (5, 7)})
    (by intro a b; simp [figNineTreeZY_adj])]
  norm_num [figNineWeight, figNineWeightNat]

private lemma figNine_induce_isSubsetTree_of_height_and_reach {T : Subdigraph figNineDigraph}
    {D : Finset (Fin 9)} {r : Fin 9}
    (hverts : T.verts = ((insert r D : Finset (Fin 9)) : Set (Fin 9)))
    (_hrD : r ∉ D) (h : Fin 9 → ℕ)
    (hdec : ∀ a b, T.Adj a b → a ∈ D → b ∈ D → h b < h a)
    (hout : ∀ v u₁ u₂, T.Adj v u₁ → T.Adj v u₂ → u₁ = u₂)
    (q : Fin 9) (hq : q ∈ D)
    (hreach : ∀ u ∈ D, ReflTransGen (fun a b ↦ T.Adj a b ∧ a ∈ D ∧ b ∈ D) u q) :
    (T.induce (D : Set (Fin 9))).IsSubsetTree (D : Set (Fin 9)) := by
  refine figNine_isSubsetTree_of_height_and_reach ?_ h ?_ ?_ q hq ?_
  · rw [Subdigraph.induce_verts, hverts]; ext x
    simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff, Finset.mem_coe,
      and_iff_right_iff_imp]
    exact fun hx ↦ Or.inr hx
  · intro a b hab
    rw [Subdigraph.induce_adj] at hab
    exact hdec a b hab.1 hab.2.1 hab.2.2
  · intro v u₁ u₂ h1 h2
    rw [Subdigraph.induce_adj] at h1 h2
    exact hout v u₁ u₂ h1.1 h2.1
  · have h_lift : ∀ {x y : Fin 9},
        ReflTransGen (fun a b ↦ T.Adj a b ∧ a ∈ D ∧ b ∈ D) x y →
        ReflTransGen (fun a b ↦ (T.induce (D : Set (Fin 9))).Adj a b) x y := by
      intro x y hxy
      induction hxy with
      | refl => exact ReflTransGen.refl
      | @tail _ _ _ hbc ih => exact ReflTransGen.tail ih ⟨hbc.1, hbc.2.1, hbc.2.2⟩
    exact fun u hu ↦ h_lift (hreach u hu)

private lemma figNine_isPartitionArcTree_of_trees {T : Subdigraph figNineDigraph}
    {A B : Finset (Fin 9)} {q r : Fin 9} (hdisj : Disjoint A B)
    (hrB : r ∈ B) (hrA : r ∉ A) (hqA : q ∈ A)
    (hverts : T.verts = ((insert r A : Finset (Fin 9)) : Set (Fin 9)))
    (hqr : T.Adj q r) (hsink : ∀ b, ¬ T.Adj r b)
    (hout : ∀ v u₁ u₂, T.Adj v u₁ → T.Adj v u₂ → u₁ = u₂)
    (hA_sub : (T.induce (A : Set (Fin 9))).IsSubsetTree (A : Set (Fin 9))) :
    T.IsPartitionArcTree (A : Set (Fin 9)) (B : Set (Fin 9)) := by
  have hT_sub : T.IsSubsetTree ((insert r A : Finset (Fin 9)) : Set (Fin 9)) := by
    refine ⟨hverts, ⟨?_, ?_⟩, ?_⟩
    · intro ⟨v, hv⟩ hcyc
      have hvA : v ∈ (A : Set (Fin 9)) := by
        rw [hverts, Finset.coe_insert, Set.mem_insert_iff] at hv
        rcases hv with rfl | hvA
        · cases hcyc with
          | single h =>
            rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h; exact (hsink _ h).elim
          | tail _ h =>
            rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h; exact (hsink _ h).elim
        · exact hvA
      have h_lift : ∀ {a b : T.verts}, TransGen T.coe.reverse.Adj a b → a.1 ∈ (A : Set (Fin 9)) →
          ∃ ha : a.1 ∈ (T.induce (A : Set (Fin 9))).verts,
          ∃ hb : b.1 ∈ (T.induce (A : Set (Fin 9))).verts,
            TransGen (T.induce (A : Set (Fin 9))).coe.reverse.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
        intro a b hab
        induction hab with
        | @single y h1 =>
          intro haA
          rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h1
          have hyA : y.1 ∈ (A : Set (Fin 9)) := by
            have hyT : y.1 ∈ ((insert r A : Finset (Fin 9)) : Set (Fin 9)) :=
              (Set.ext_iff.mp hverts y.1).mp y.2
            rw [Finset.coe_insert, Set.mem_insert_iff] at hyT
            exact hyT.resolve_left (fun hyr ↦ hsink a.1 (hyr ▸ h1))
          have haI : a.1 ∈ (T.induce (A : Set (Fin 9))).verts := by rw [hA_sub.1]; exact haA
          have hyI : y.1 ∈ (T.induce (A : Set (Fin 9))).verts := by rw [hA_sub.1]; exact hyA
          refine ⟨haI, hyI, TransGen.single ?_⟩
          rw [Digraph.reverse_adj, Subdigraph.coe_adj, Subdigraph.induce_adj]
          exact ⟨h1, hyA, haA⟩
        | @tail y z _ hbc ih =>
          intro haA
          obtain ⟨haI, hyI, hayI⟩ := ih haA
          have hyA : y.1 ∈ (A : Set (Fin 9)) := (Set.ext_iff.mp hA_sub.1 y.1).mp hyI
          rw [Digraph.reverse_adj, Subdigraph.coe_adj] at hbc
          have hzA : z.1 ∈ (A : Set (Fin 9)) := by
            have hzT : z.1 ∈ ((insert r A : Finset (Fin 9)) : Set (Fin 9)) :=
              (Set.ext_iff.mp hverts z.1).mp z.2
            rw [Finset.coe_insert, Set.mem_insert_iff] at hzT
            exact hzT.resolve_left (fun hzr ↦ hsink y.1 (hzr ▸ hbc))
          have hzI : z.1 ∈ (T.induce (A : Set (Fin 9))).verts := by rw [hA_sub.1]; exact hzA
          refine ⟨haI, hzI, TransGen.tail hayI ?_⟩
          rw [Digraph.reverse_adj, Subdigraph.coe_adj, Subdigraph.induce_adj]
          exact ⟨hbc, hzA, hyA⟩
      obtain ⟨hvI, _, hcycI⟩ := h_lift hcyc hvA
      exact hA_sub.2.1.1 ⟨v, hvI⟩ hcycI
    · intro v u₁ u₂ h1 h2
      rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h1 h2
      exact Subtype.ext (hout _ _ _ h1 h2)
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      have hrT : r ∈ T.verts := hverts ▸ Finset.mem_coe.mpr (Finset.mem_insert_self r A)
      have hqT : q ∈ T.verts := hverts ▸ Finset.mem_coe.mpr (Finset.mem_insert_of_mem hqA)
      have h_map : ∀ {x y : (T.induce (A : Set (Fin 9))).verts},
          (T.induce (A : Set (Fin 9))).coe.toSimpleGraphInclusive.Reachable x y →
          ∀ hx hy, T.coe.toSimpleGraphInclusive.Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        intro x y ⟨w⟩ hx hy
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          have hyA : y.1 ∈ (A : Set (Fin 9)) := (Set.ext_iff.mp hA_sub.1 y.1).mp y.2
          have hyT : y.1 ∈ T.verts :=
            hverts ▸ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hyA))
          have hadj : T.coe.toSimpleGraphInclusive.Adj ⟨x.1, hx⟩ ⟨y.1, hyT⟩ := by
            have hne_val : x.1 ≠ y.1 := fun hval ↦ hxy.1 (Subtype.ext hval)
            refine ⟨fun h ↦ hne_val (congrArg (fun p : T.verts ↦ p.1) h), ?_⟩
            rcases hxy.2 with h | h
            · left; rw [Subdigraph.coe_adj] at h ⊢; rw [Subdigraph.induce_adj] at h; exact h.1
            · right; rw [Subdigraph.coe_adj] at h ⊢; rw [Subdigraph.induce_adj] at h; exact h.1
          exact hadj.reachable.trans (ih hyT hy)
      refine ⟨⟨r, hrT⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      have hu' := hu
      rw [hverts, Finset.coe_insert, Set.mem_insert_iff] at hu'
      rcases hu' with rfl | huA
      · exact SimpleGraph.Reachable.refl _
      · have huI : u ∈ (T.induce (A : Set (Fin 9))).verts := by rw [hA_sub.1]; exact huA
        have hqI : q ∈ (T.induce (A : Set (Fin 9))).verts := by rw [hA_sub.1]; exact hqA
        have h_qr : T.coe.toSimpleGraphInclusive.Adj ⟨q, hqT⟩ ⟨r, hrT⟩ :=
          ⟨fun h ↦ hrA (by have : q = r := congrArg Subtype.val h; exact this ▸ hqA),
            Or.inl ((Subdigraph.coe_adj T _ _).mpr hqr)⟩
        exact ((h_map (hA_sub.2.2 ⟨u, huI⟩ ⟨q, hqI⟩) hu hqT).trans h_qr.reachable).symm
  have hdiff : T.verts \ (A : Set (Fin 9)) = {r} := by
    rw [hverts]; ext x
    simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hxA, hnot⟩
      · rfl
      · exact (hnot hxA).elim
    · rintro rfl; exact ⟨Or.inl rfl, hrA⟩
  have houtA : ∀ x ∈ (A : Set (Fin 9)), ∃ y, T.Adj x y := by
    intro x hx
    by_cases hxq : x = q
    · exact ⟨r, hxq ▸ hqr⟩
    · obtain ⟨rt, _, hrt_uniq⟩ := hA_sub.2.existsUnique_root
      have hqI : q ∈ (T.induce (A : Set (Fin 9))).verts := by rw [hA_sub.1]; exact hqA
      have hxI : x ∈ (T.induce (A : Set (Fin 9))).verts := by rw [hA_sub.1]; exact hx
      have hq_sink : ∀ w, ¬ (T.induce (A : Set (Fin 9))).Adj q w := by
        intro w hw
        rw [Subdigraph.induce_adj] at hw
        exact hrA ((hout q w r hw.1 hqr) ▸ hw.2.2)
      have hq_eq : q = rt := hrt_uniq q ⟨hqI, hq_sink⟩
      have hx_not_sink : ¬ ∀ w : Fin 9, ¬ (T.induce (A : Set (Fin 9))).Adj x w := by
        intro hs
        have hx_eq := hrt_uniq x ⟨hxI, hs⟩
        exact hxq (hx_eq.trans hq_eq.symm)
      push Not at hx_not_sink
      obtain ⟨w, hw⟩ := hx_not_sink
      rw [Subdigraph.induce_adj] at hw
      exact ⟨w, hw.1⟩
  refine ⟨Finset.disjoint_coe.mpr hdisj, ⟨hT_sub.2, ?_, hA_sub, ?_, ?_⟩, ?_⟩
  · intro x hx; rw [hverts]; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)
  · rw [hdiff, Set.ncard_singleton]
  · exact houtA
  · intro a ha; rw [hdiff, Set.mem_singleton_iff] at ha; subst ha; exact hrB

private lemma figNineTreeXY_isPartitionArcTree :
    figNineTreeXY.IsPartitionArcTree (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9))
      (({6, 7} : Finset (Fin 9)) : Set (Fin 9)) := by
  have hverts : figNineTreeXY.verts = (({6, 0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) := by
    ext a; fin_cases a <;> simp [figNineTreeXY]
  refine figNine_isPartitionArcTree_of_trees (q := 3) (r := 6) (by decide) (by decide) (by decide)
    (by decide) hverts (by simp [figNineTreeXY_adj]) (by intro b hb; simp [figNineTreeXY_adj] at hb)
    (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeXY] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢) ?_
  refine figNine_induce_isSubsetTree_of_height_and_reach hverts (by decide)
    (fun i ↦ if i = 3 then 0 else if i = 1 ∨ i = 0 then 1 else 2)
    (by intro a b h ha hb; dsimp [figNineTreeXY] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | decide | (exfalso; revert hb; decide))
    (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeXY] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢)
    3 (by decide) fun u hu ↦ ?_
  fin_cases u <;> simp at hu
  · exact ReflTransGen.single ⟨by simp [figNineTreeXY_adj], by decide⟩
  · exact ReflTransGen.single ⟨by simp [figNineTreeXY_adj], by decide⟩
  · exact ReflTransGen.refl
  · exact ReflTransGen.tail
      (ReflTransGen.single (b := 1) ⟨by simp [figNineTreeXY_adj], by decide⟩)
      ⟨by simp [figNineTreeXY_adj], by decide⟩

private lemma figNineTreeYX_isPartitionArcTree :
    figNineTreeYX.IsPartitionArcTree (({6, 7} : Finset (Fin 9)) : Set (Fin 9))
      (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) := by
  have hverts : figNineTreeYX.verts = (({3, 6, 7} : Finset (Fin 9)) : Set (Fin 9)) := by
    ext a; fin_cases a <;> simp [figNineTreeYX]
  refine figNine_isPartitionArcTree_of_trees (q := 6) (r := 3) (by decide) (by decide) (by decide)
    (by decide) hverts (by simp [figNineTreeYX_adj]) (by intro b hb; simp [figNineTreeYX_adj] at hb)
    (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeYX] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢) ?_
  refine figNine_induce_isSubsetTree_of_height_and_reach hverts (by decide)
    (fun i ↦ if i = 6 then 0 else 1)
    (by intro a b h ha hb; dsimp [figNineTreeYX] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [by decide, (by exfalso; revert hb; decide)])
    (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeYX] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢)
    6 (by decide) fun u hu ↦ ?_
  fin_cases u <;> simp at hu
  · exact ReflTransGen.refl
  · exact ReflTransGen.single ⟨by simp [figNineTreeYX_adj], by decide⟩

private lemma figNineTreeXZ_isPartitionArcTree :
    figNineTreeXZ.IsPartitionArcTree (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9))
      (({2, 5, 8} : Finset (Fin 9)) : Set (Fin 9)) := by
  have hverts : figNineTreeXZ.verts = (({2, 0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) := by
    ext a; fin_cases a <;> simp [figNineTreeXZ]
  refine figNine_isPartitionArcTree_of_trees (q := 1) (r := 2) (by decide) (by decide) (by decide)
    (by decide) hverts (by simp [figNineTreeXZ_adj]) (by intro b hb; simp [figNineTreeXZ_adj] at hb)
    (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeXZ] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢) ?_
  refine figNine_induce_isSubsetTree_of_height_and_reach hverts (by decide)
    (fun i ↦ if i = 1 then 0 else if i = 4 then 1 else if i = 3 then 2 else 3)
    (by intro a b h ha hb; dsimp [figNineTreeXZ] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | decide | (exfalso; revert hb; decide))
    (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeXZ] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢)
    1 (by decide) fun u hu ↦ ?_
  fin_cases u <;> simp at hu
  · exact ReflTransGen.tail
      (ReflTransGen.tail (ReflTransGen.single (b := 3) ⟨by simp [figNineTreeXZ_adj], by decide⟩)
        (c := 4) ⟨by simp [figNineTreeXZ_adj], by decide⟩)
      ⟨by simp [figNineTreeXZ_adj], by decide⟩
  · exact ReflTransGen.refl
  · exact ReflTransGen.tail
      (ReflTransGen.single (b := 4) ⟨by simp [figNineTreeXZ_adj], by decide⟩)
      ⟨by simp [figNineTreeXZ_adj], by decide⟩
  · exact ReflTransGen.single ⟨by simp [figNineTreeXZ_adj], by decide⟩

private lemma figNineTreeZY_isPartitionArcTree :
    figNineTreeZY.IsPartitionArcTree (({2, 5, 8} : Finset (Fin 9)) : Set (Fin 9))
      (({6, 7} : Finset (Fin 9)) : Set (Fin 9)) := by
  have hverts : figNineTreeZY.verts = (({7, 2, 5, 8} : Finset (Fin 9)) : Set (Fin 9)) := by
    ext a; fin_cases a <;> simp [figNineTreeZY]
  refine figNine_isPartitionArcTree_of_trees (q := 5) (r := 7) (by decide) (by decide) (by decide)
    (by decide) hverts (by simp [figNineTreeZY_adj]) (by intro b hb; simp [figNineTreeZY_adj] at hb)
    (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeZY] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢) ?_
  refine figNine_induce_isSubsetTree_of_height_and_reach hverts (by decide)
    (fun i ↦ if i = 5 then 0 else 1)
    (by intro a b h ha hb; dsimp [figNineTreeZY] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | decide | (exfalso; revert hb; decide))
    (by intro v u₁ u₂ h1 h2; dsimp [figNineTreeZY] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢)
    5 (by decide) fun u hu ↦ ?_
  fin_cases u <;> simp at hu
  · exact ReflTransGen.single ⟨by simp [figNineTreeZY_adj], by decide⟩
  · exact ReflTransGen.refl
  · exact ReflTransGen.single ⟨by simp [figNineTreeZY_adj], by decide⟩

/-- Lower-bound helper: any `T ∈ T_D^{•q}(figNineDigraph)` has `T.totalWeight figNineWeight`
at least `∑ u ∈ D.erase q, f u`, whenever `f u ≤ figNineWeight u v` on arcs of `Ψ` inside `D`. -/
private lemma figNine_isRootedSubsetTree_totalWeight_ge {T : Subdigraph figNineDigraph}
    {D : Finset (Fin 9)} {q : Fin 9} (hT : T.IsRootedSubsetTree (D : Set (Fin 9)) q)
    (f : Fin 9 → ℝ)
    (hf : ∀ u ∈ D.erase q, ∀ v ∈ D, figNineDigraph.Adj u v → f u ≤ figNineWeight u v) :
    ∑ u ∈ D.erase q, f u ≤ T.totalWeight figNineWeight := by
  let S : Finset (Fin 9 × Fin 9) := @Finset.filter (Fin 9 × Fin 9)
    (fun p : Fin 9 × Fin 9 ↦ p.1 ∈ Set.univ ∧ T.toDigraph.Adj p.1 p.2)
    (Classical.decPred _) Finset.univ
  have hS_sum : ∑ u ∈ D.erase q, f u = ∑ p ∈ S, f p.1 := by
    symm
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ,
        Subdigraph.toDigraph_adj] at hp
      refine Finset.mem_erase.mpr ⟨fun hq ↦ hT.2.2.2 p.2 (hq ▸ hp), ?_⟩
      have hmem : p.1 ∈ T.verts := T.fst_mem hp
      rwa [hT.1, Finset.mem_coe] at hmem
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ,
        Subdigraph.toDigraph_adj] at hp₁ hp₂
      have hp₁' : T.Adj p₁.1 p₁.2 := hp₁
      have hp₂' : T.Adj p₁.1 p₂.2 := heq ▸ hp₂
      have hfst : p₁.1 ∈ T.verts := T.fst_mem hp₁'
      have hsnd₁ : p₁.2 ∈ T.verts := T.snd_mem hp₁'
      have hsnd₂ : p₂.2 ∈ T.verts := T.snd_mem hp₂'
      have hcoe := hT.2.1.1.eq_of_adj_left (u := ⟨p₁.1, hfst⟩)
        (v₁ := ⟨p₁.2, hsnd₁⟩) (v₂ := ⟨p₂.2, hsnd₂⟩)
        ((Subdigraph.coe_adj T _ _).mpr hp₁') ((Subdigraph.coe_adj T _ _).mpr hp₂')
      exact Prod.ext heq (congrArg Subtype.val hcoe)
    · intro u hu
      obtain ⟨hne, huD⟩ := Finset.mem_erase.mp hu
      have huT : u ∈ T.verts := hT.1 ▸ Finset.mem_coe.mpr huD
      have hnot_sink : ¬ ∀ w, ¬ T.Adj u w := by
        intro hsink
        obtain ⟨r, _, hr_uniq⟩ := hT.2.1.existsUnique_root
        have hu_eq : u = r := hr_uniq u ⟨huT, hsink⟩
        have hq_eq : q = r := hr_uniq q ⟨hT.1 ▸ Finset.mem_coe.mpr hT.2.2.1, hT.2.2.2⟩
        exact hne (hu_eq.trans hq_eq.symm)
      push Not at hnot_sink
      obtain ⟨v, hv⟩ := hnot_sink
      exact ⟨(u, v), by simp [S, hv], rfl⟩
    · intro _ _; rfl
  rw [hS_sum, Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
  refine Finset.sum_le_sum (s := S) fun p hp ↦ ?_
  have hp' : T.Adj p.1 p.2 := by
    simpa [S, Finset.mem_filter, Subdigraph.toDigraph_adj] using hp
  have hp1 : p.1 ∈ D.erase q := Finset.mem_erase.mpr
    ⟨fun hq ↦ hT.2.2.2 p.2 (hq ▸ hp'), Finset.mem_coe.mp (hT.1 ▸ T.fst_mem hp')⟩
  have hp2 : p.2 ∈ D := Finset.mem_coe.mp (hT.1 ▸ T.snd_mem hp')
  exact hf p.1 hp1 p.2 hp2 (T.adj_sub hp')

private def figNineMinInPartNat : Fin 9 → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 5 | 7 => 7 | 8 => 2

private def figNineMinInPartWeight (u : Fin 9) : ℝ := (figNineMinInPartNat u : ℝ)

private lemma figNineMinInPartNat_decide :
    ∀ a b : Fin 9,
      (((a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4) ∧ (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4)) ∨
       ((a = 6 ∨ a = 7) ∧ (b = 6 ∨ b = 7)) ∨
       ((a = 2 ∨ a = 5 ∨ a = 8) ∧ (b = 2 ∨ b = 5 ∨ b = 8))) →
      figNineDigraph.Adj a b → figNineMinInPartNat a ≤ figNineWeightNat a b := by decide

private lemma figNineMinInPartWeight_le_of_mem {D : Finset (Fin 9)}
    (hD : D = {0, 1, 3, 4} ∨ D = {6, 7} ∨ D = {2, 5, 8}) :
    ∀ u ∈ D, ∀ v ∈ D, figNineDigraph.Adj u v →
      figNineMinInPartWeight u ≤ figNineWeight u v := by
  intro u hu v hv hadj
  rw [figNineMinInPartWeight, figNineWeight_eq_nat, Nat.cast_le]
  refine figNineMinInPartNat_decide u v ?_ hadj
  rcases hD with rfl | rfl | rfl
  · left; exact ⟨by simpa using hu, by simpa using hv⟩
  · right; left; exact ⟨by simpa using hu, by simpa using hv⟩
  · right; right; exact ⟨by simpa using hu, by simpa using hv⟩

private lemma le_rootedSubsetTreeWeight_of_forall {V : Type*} [Fintype V]
    {Ψ : Digraph V} {w : V → V → ℝ} {D : Set V} {q : V} {c : ℝ}
    (h : ∀ T : Subdigraph Ψ, T.IsRootedSubsetTree D q → c ≤ T.totalWeight w) :
    (c : WithTop ℝ) ≤ rootedSubsetTreeWeight Ψ w D q := by
  refine Finset.le_inf fun T hT ↦ ?_
  rw [mem_rootedSubsetTreeFinset] at hT
  rw [WithTop.coe_le_coe]
  exact h T hT

private lemma figNine_rootedSubsetTreeWeight_ge_aux {D : Finset (Fin 9)}
    (hD : D = {0, 1, 3, 4} ∨ D = {6, 7} ∨ D = {2, 5, 8}) (q : Fin 9) (c : ℝ)
    (hc : q ∈ D → c ≤ ∑ u ∈ D.erase q, figNineMinInPartWeight u) :
    (c : WithTop ℝ) ≤
      rootedSubsetTreeWeight figNineDigraph figNineWeight (D : Set (Fin 9)) q :=
  le_rootedSubsetTreeWeight_of_forall fun _T hT ↦
    (hc hT.2.2.1).trans <| figNine_isRootedSubsetTree_totalWeight_ge hT figNineMinInPartWeight
      fun u hu v hv hadj ↦
        figNineMinInPartWeight_le_of_mem hD u (Finset.mem_of_mem_erase hu) v hv hadj

private lemma figNine_rootedSubsetTreeWeight_ge_X (q : Fin 9) :
    (if q = 4 then (3 : ℝ) else 4) ≤
      rootedSubsetTreeWeight figNineDigraph figNineWeight
        (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) q := by
  refine figNine_rootedSubsetTreeWeight_ge_aux (Or.inl rfl) q _ fun hq ↦ ?_
  fin_cases q <;> simp at hq ⊢ <;> norm_num [figNineMinInPartWeight, figNineMinInPartNat]

private lemma figNine_rootedSubsetTreeWeight_ge_Y (q : Fin 9) :
    (if q = 7 then (5 : ℝ) else 7) ≤
      rootedSubsetTreeWeight figNineDigraph figNineWeight
        (({6, 7} : Finset (Fin 9)) : Set (Fin 9)) q := by
  refine figNine_rootedSubsetTreeWeight_ge_aux (Or.inr (Or.inl rfl)) q _ fun hq ↦ ?_
  fin_cases q <;> simp at hq ⊢ <;> norm_num [figNineMinInPartWeight, figNineMinInPartNat]

private lemma figNine_rootedSubsetTreeWeight_ge_Z (q : Fin 9) :
    (if q = 5 then (4 : ℝ) else 3) ≤
      rootedSubsetTreeWeight figNineDigraph figNineWeight
        (({2, 5, 8} : Finset (Fin 9)) : Set (Fin 9)) q := by
  refine figNine_rootedSubsetTreeWeight_ge_aux (Or.inr (Or.inr rfl)) q _ fun hq ↦ ?_
  fin_cases q <;> simp at hq ⊢ <;> norm_num [figNineMinInPartWeight, figNineMinInPartNat]

private lemma figNine_subsetTreeWeight_X_eq :
    subsetTreeWeight figNineDigraph figNineWeight
      (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) = (3 : ℝ) := by
  apply le_antisymm
  · exact (subsetTreeWeight_le_of_mem figNineTreeX_isSubsetTree).trans
      (by rw [figNineTreeX_totalWeight])
  · rw [subsetTreeWeight_eq_inf_rootedSubsetTreeWeight]
    refine Finset.le_inf fun q _ ↦ ?_
    have hq := figNine_rootedSubsetTreeWeight_ge_X q
    split_ifs at hq
    · exact hq
    · exact le_trans (WithTop.coe_le_coe.mpr (by norm_num)) hq

private lemma figNine_subsetTreeWeight_Y_eq :
    subsetTreeWeight figNineDigraph figNineWeight
      (({6, 7} : Finset (Fin 9)) : Set (Fin 9)) = (5 : ℝ) := by
  apply le_antisymm
  · exact (subsetTreeWeight_le_of_mem figNineTreeY_isSubsetTree).trans
      (by rw [figNineTreeY_totalWeight])
  · rw [subsetTreeWeight_eq_inf_rootedSubsetTreeWeight]
    refine Finset.le_inf fun q _ ↦ ?_
    have hq := figNine_rootedSubsetTreeWeight_ge_Y q
    split_ifs at hq
    · exact hq
    · exact le_trans (WithTop.coe_le_coe.mpr (by norm_num)) hq

private lemma figNine_subsetTreeWeight_Z_eq :
    subsetTreeWeight figNineDigraph figNineWeight
      (({2, 5, 8} : Finset (Fin 9)) : Set (Fin 9)) = (3 : ℝ) := by
  apply le_antisymm
  · exact (subsetTreeWeight_le_of_mem figNineTreeZ_isSubsetTree).trans
      (by rw [figNineTreeZ_totalWeight])
  · rw [subsetTreeWeight_eq_inf_rootedSubsetTreeWeight]
    refine Finset.le_inf fun q _ ↦ ?_
    have hq := figNine_rootedSubsetTreeWeight_ge_Z q
    split_ifs at hq
    · exact le_trans (WithTop.coe_le_coe.mpr (by norm_num)) hq
    · exact hq

private lemma figNine_outPart_inf_top {q : Fin 9} {B : Finset (Fin 9)}
    (h : ∀ r : Fin 9, r ∈ B → ¬ figNineDigraph.Adj q r) :
    (@Finset.filter (Fin 9) (fun r ↦ r ∈ (B : Set (Fin 9)) ∧ figNineDigraph.Adj q r)
      (Classical.decPred _) Finset.univ).inf (fun r ↦ (figNineWeight q r : WithTop ℝ)) = ⊤ := by
  have hempty : (@Finset.filter (Fin 9) (fun r ↦ r ∈ (B : Set (Fin 9)) ∧ figNineDigraph.Adj q r)
      (Classical.decPred _) Finset.univ) = ∅ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe,
      Finset.notMem_empty, iff_false, not_and]
    exact h r
  rw [hempty, Finset.inf_empty]

private lemma figNine_outPart_inf_ge {q : Fin 9} {B : Finset (Fin 9)} {c : ℕ}
    (hc : ∀ r : Fin 9, figNineDigraph.Adj q r → r ∈ B → c ≤ figNineWeightNat q r) :
    ((c : ℝ) : WithTop ℝ) ≤ (@Finset.filter (Fin 9)
      (fun r ↦ r ∈ (B : Set (Fin 9)) ∧ figNineDigraph.Adj q r)
      (Classical.decPred _) Finset.univ).inf (fun r ↦ (figNineWeight q r : WithTop ℝ)) := by
  refine Finset.le_inf fun r hr ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hr
  rw [figNineWeight_eq_nat, WithTop.coe_le_coe, Nat.cast_le]
  exact hc r hr.2 hr.1

private lemma figNine_partitionArcTreeWeight_XY_eq :
    partitionArcTreeWeight figNineDigraph figNineWeight
      (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9))
      (({6, 7} : Finset (Fin 9)) : Set (Fin 9)) = (8 : ℝ) := by
  apply le_antisymm
  · exact (partitionArcTreeWeight_le_of_mem figNineTreeXY_isPartitionArcTree).trans
      (by rw [figNineTreeXY_totalWeight])
  · rw [partitionArcTreeWeight_eq _ _ (by rw [Finset.disjoint_coe]; decide)]
    refine Finset.le_inf fun q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hq
    have hqX := figNine_rootedSubsetTreeWeight_ge_X q
    fin_cases q <;> simp at hq <;> dsimp only at hqX
    · rw [figNine_outPart_inf_top (by intro r hr; fin_cases r <;> simp at hr <;> decide),
        WithTop.add_top]; exact le_top
    · rw [figNine_outPart_inf_top (by intro r hr; fin_cases r <;> simp at hr <;> decide),
        WithTop.add_top]; exact le_top
    · rw [ite_eq_right (fun h ↦ absurd h (by decide))] at hqX
      refine le_trans ?_ (add_le_add hqX (figNine_outPart_inf_ge (c := 4) (by
        intro r hadj hr; fin_cases r <;> simp at hr <;> revert hadj <;> decide)))
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num
    · rw [ite_eq_left (by decide)] at hqX
      refine le_trans ?_ (add_le_add hqX (figNine_outPart_inf_ge (c := 5) (by
        intro r hadj hr; fin_cases r <;> simp at hr <;> revert hadj <;> decide)))
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num

private lemma figNine_partitionArcTreeWeight_YX_eq :
    partitionArcTreeWeight figNineDigraph figNineWeight
      (({6, 7} : Finset (Fin 9)) : Set (Fin 9))
      (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) = (8 : ℝ) := by
  apply le_antisymm
  · exact (partitionArcTreeWeight_le_of_mem figNineTreeYX_isPartitionArcTree).trans
      (by rw [figNineTreeYX_totalWeight])
  · rw [partitionArcTreeWeight_eq _ _ (by rw [Finset.disjoint_coe]; decide)]
    refine Finset.le_inf fun q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hq
    have hqY := figNine_rootedSubsetTreeWeight_ge_Y q
    fin_cases q <;> simp at hq <;> dsimp only at hqY
    · rw [ite_eq_right (fun h ↦ absurd h (by decide))] at hqY
      refine le_trans ?_ (add_le_add hqY (figNine_outPart_inf_ge (c := 1) (by
        intro r hadj hr; fin_cases r <;> simp at hr <;> revert hadj <;> decide)))
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num
    · rw [ite_eq_left (by decide)] at hqY
      refine le_trans ?_ (add_le_add hqY (figNine_outPart_inf_ge (c := 4) (by
        intro r hadj hr; fin_cases r <;> simp at hr <;> revert hadj <;> decide)))
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num

private lemma figNine_partitionArcTreeWeight_XZ_eq :
    partitionArcTreeWeight figNineDigraph figNineWeight
      (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9))
      (({2, 5, 8} : Finset (Fin 9)) : Set (Fin 9)) = (5 : ℝ) := by
  apply le_antisymm
  · exact (partitionArcTreeWeight_le_of_mem figNineTreeXZ_isPartitionArcTree).trans
      (by rw [figNineTreeXZ_totalWeight])
  · rw [partitionArcTreeWeight_eq _ _ (by rw [Finset.disjoint_coe]; decide)]
    refine Finset.le_inf fun q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hq
    have hqX := figNine_rootedSubsetTreeWeight_ge_X q
    fin_cases q <;> simp at hq <;> dsimp only at hqX
    · rw [figNine_outPart_inf_top (by intro r hr; fin_cases r <;> simp at hr <;> decide),
        WithTop.add_top]; exact le_top
    · rw [ite_eq_right (fun h ↦ absurd h (by decide))] at hqX
      refine le_trans ?_ (add_le_add hqX (figNine_outPart_inf_ge (c := 1) (by
        intro r hadj hr; fin_cases r <;> simp at hr <;> revert hadj <;> decide)))
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num
    · rw [figNine_outPart_inf_top (by intro r hr; fin_cases r <;> simp at hr <;> decide),
        WithTop.add_top]; exact le_top
    · rw [figNine_outPart_inf_top (by intro r hr; fin_cases r <;> simp at hr <;> decide),
        WithTop.add_top]; exact le_top

private lemma figNine_partitionArcTreeWeight_ZY_eq :
    partitionArcTreeWeight figNineDigraph figNineWeight
      (({2, 5, 8} : Finset (Fin 9)) : Set (Fin 9))
      (({6, 7} : Finset (Fin 9)) : Set (Fin 9)) = (5 : ℝ) := by
  apply le_antisymm
  · exact (partitionArcTreeWeight_le_of_mem figNineTreeZY_isPartitionArcTree).trans
      (by rw [figNineTreeZY_totalWeight])
  · rw [partitionArcTreeWeight_eq _ _ (by rw [Finset.disjoint_coe]; decide)]
    refine Finset.le_inf fun q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hq
    have hqZ := figNine_rootedSubsetTreeWeight_ge_Z q
    fin_cases q <;> simp at hq <;> dsimp only at hqZ
    · rw [figNine_outPart_inf_top (by intro r hr; fin_cases r <;> simp at hr <;> decide),
        WithTop.add_top]; exact le_top
    · rw [ite_eq_left (by decide)] at hqZ
      refine le_trans ?_ (add_le_add hqZ (figNine_outPart_inf_ge (c := 1) (by
        intro r hadj hr; fin_cases r <;> simp at hr <;> revert hadj <;> decide)))
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num
    · rw [figNine_outPart_inf_top (by intro r hr; fin_cases r <;> simp at hr <;> decide),
        WithTop.add_top]; exact le_top

private lemma figNine_splittingWeight_eq {X Y : figNinePartition.parts}
    (hadj : (splittingDigraph figNineDigraph figNinePartition).Adj X Y)
    {a b : ℝ} (hsub : subsetTreeWeight figNineDigraph figNineWeight (X.1 : Set (Fin 9)) = a)
    (hpart : partitionArcTreeWeight figNineDigraph figNineWeight
      (X.1 : Set (Fin 9)) (Y.1 : Set (Fin 9)) = b) :
    splittingWeight figNineDigraph figNineWeight figNinePartition X Y = b - a := by
  have hcoe := coe_splittingWeight_add_subsetTreeWeight (Ψ := figNineDigraph) figNineWeight hadj
  rw [hsub, hpart, ← WithTop.coe_add, WithTop.coe_inj] at hcoe
  linarith

/-- Witness that `(X, Y)` is an arc of `figNineDigraph | figNinePartition` with `λ^•_X ≤ 3` and
`λ_{XY} ≤ 8` (`Splitting.tex` Figure 1, line 385). -/
theorem figNine_splittingDigraph_adj_and_weights :
    let X : figNinePartition.parts := ⟨{0, 1, 3, 4}, by simp [figNinePartition]⟩
    let Y : figNinePartition.parts := ⟨{6, 7}, by simp [figNinePartition]⟩
    (splittingDigraph figNineDigraph figNinePartition).Adj X Y ∧
      subsetTreeWeight figNineDigraph figNineWeight (X.1 : Set (Fin 9)) ≤ (3 : ℝ) ∧
      partitionArcTreeWeight figNineDigraph figNineWeight
        (X.1 : Set (Fin 9)) (Y.1 : Set (Fin 9)) ≤ (8 : ℝ) := by
  intro X Y
  exact ⟨⟨by intro h; injection h with h'; revert h'; decide,
      figNineTreeXY, figNineTreeXY_isPartitionArcTree⟩,
    figNine_subsetTreeWeight_X_eq.le, figNine_partitionArcTreeWeight_XY_eq.le⟩

private lemma figNine_no_adj_YZ_ZX :
    (∀ q r : Fin 9, (q = 6 ∨ q = 7) → (r = 2 ∨ r = 5 ∨ r = 8) → ¬ figNineDigraph.Adj q r) ∧
    (∀ q r : Fin 9, (q = 2 ∨ q = 5 ∨ q = 8) → (r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4) →
      ¬ figNineDigraph.Adj q r) := by decide

/-- **Exact Figure 1 Weights and Splitting Digraph Characterization** (`Splitting.tex` lines
327–385): establishes the exact subset tree weights (`λ^•_X = 3`, `λ^•_Y = 5`, `λ^•_Z = 3`),
the exact arc set `{(X, Y), (Y, X), (X, Z), (Z, Y)}` of `figNineDigraph | figNinePartition`,
the exact partition-arc tree weights (`λ_{XY} = 8`, `λ_{YX} = 8`, `λ_{XZ} = 5`, `λ_{ZY} = 5`),
and the exact splitting arc weights (`ψ^ℵ_{XY} = 5`, `ψ^ℵ_{YX} = 3`, `ψ^ℵ_{XZ} = 2`,
`ψ^ℵ_{ZY} = 2`). -/
theorem figNine_exact_weights :
    let X : figNinePartition.parts := ⟨{0, 1, 3, 4}, by simp [figNinePartition]⟩
    let Y : figNinePartition.parts := ⟨{6, 7}, by simp [figNinePartition]⟩
    let Z : figNinePartition.parts := ⟨{2, 5, 8}, by simp [figNinePartition]⟩
    subsetTreeWeight figNineDigraph figNineWeight (X.1 : Set (Fin 9)) = (3 : ℝ) ∧
    subsetTreeWeight figNineDigraph figNineWeight (Y.1 : Set (Fin 9)) = (5 : ℝ) ∧
    subsetTreeWeight figNineDigraph figNineWeight (Z.1 : Set (Fin 9)) = (3 : ℝ) ∧
    (∀ A B : figNinePartition.parts,
      (splittingDigraph figNineDigraph figNinePartition).Adj A B ↔
        (A = X ∧ B = Y) ∨ (A = Y ∧ B = X) ∨ (A = X ∧ B = Z) ∨ (A = Z ∧ B = Y)) ∧
    partitionArcTreeWeight figNineDigraph figNineWeight (X.1 : Set (Fin 9)) (Y.1 : Set (Fin 9)) =
      (8 : ℝ) ∧
    partitionArcTreeWeight figNineDigraph figNineWeight (Y.1 : Set (Fin 9)) (X.1 : Set (Fin 9)) =
      (8 : ℝ) ∧
    partitionArcTreeWeight figNineDigraph figNineWeight (X.1 : Set (Fin 9)) (Z.1 : Set (Fin 9)) =
      (5 : ℝ) ∧
    partitionArcTreeWeight figNineDigraph figNineWeight (Z.1 : Set (Fin 9)) (Y.1 : Set (Fin 9)) =
      (5 : ℝ) ∧
    splittingWeight figNineDigraph figNineWeight figNinePartition X Y = 5 ∧
    splittingWeight figNineDigraph figNineWeight figNinePartition Y X = 3 ∧
    splittingWeight figNineDigraph figNineWeight figNinePartition X Z = 2 ∧
    splittingWeight figNineDigraph figNineWeight figNinePartition Z Y = 2 := by
  intro X Y Z
  have hXY : (splittingDigraph figNineDigraph figNinePartition).Adj X Y :=
    ⟨by decide, figNineTreeXY, figNineTreeXY_isPartitionArcTree⟩
  have hYX : (splittingDigraph figNineDigraph figNinePartition).Adj Y X :=
    ⟨by decide, figNineTreeYX, figNineTreeYX_isPartitionArcTree⟩
  have hXZ : (splittingDigraph figNineDigraph figNinePartition).Adj X Z :=
    ⟨by decide, figNineTreeXZ, figNineTreeXZ_isPartitionArcTree⟩
  have hZY : (splittingDigraph figNineDigraph figNinePartition).Adj Z Y :=
    ⟨by decide, figNineTreeZY, figNineTreeZY_isPartitionArcTree⟩
  have hadj_iff : ∀ A B : figNinePartition.parts,
      (splittingDigraph figNineDigraph figNinePartition).Adj A B ↔
        (A = X ∧ B = Y) ∨ (A = Y ∧ B = X) ∨ (A = X ∧ B = Z) ∨ (A = Z ∧ B = Y) := by
    intro A B
    constructor
    · rintro ⟨hne, T, hT⟩
      obtain ⟨r, ⟨hrB, _, _, _, q, ⟨hqA, hqr, _⟩, _⟩, _⟩ := hT.existsUnique_arc_between
      have hqrΨ : figNineDigraph.Adj q r := T.adj_sub hqr
      have hA : A = X ∨ A = Y ∨ A = Z := by
        have hmem := A.2
        simp only [figNinePartition, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · left; exact Subtype.ext h
        · right; left; exact Subtype.ext h
        · right; right; exact Subtype.ext h
      have hB : B = X ∨ B = Y ∨ B = Z := by
        have hmem := B.2
        simp only [figNinePartition, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · left; exact Subtype.ext h
        · right; left; exact Subtype.ext h
        · right; right; exact Subtype.ext h
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
      all_goals first
        | exact (hne rfl).elim
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        | exact (figNine_no_adj_YZ_ZX.1 q r (by simpa [Y] using hqA)
            (by simpa [Z] using hrB) hqrΨ).elim
        | exact (figNine_no_adj_YZ_ZX.2 q r (by simpa [Z] using hqA)
            (by simpa [X] using hrB) hqrΨ).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [hXY, hYX, hXZ, hZY]
  refine ⟨figNine_subsetTreeWeight_X_eq, figNine_subsetTreeWeight_Y_eq,
    figNine_subsetTreeWeight_Z_eq, hadj_iff,
    figNine_partitionArcTreeWeight_XY_eq, figNine_partitionArcTreeWeight_YX_eq,
    figNine_partitionArcTreeWeight_XZ_eq, figNine_partitionArcTreeWeight_ZY_eq, ?_, ?_, ?_, ?_⟩
  · have h := figNine_splittingWeight_eq hXY figNine_subsetTreeWeight_X_eq
      figNine_partitionArcTreeWeight_XY_eq; norm_num at h; exact h
  · have h := figNine_splittingWeight_eq hYX figNine_subsetTreeWeight_Y_eq
      figNine_partitionArcTreeWeight_YX_eq; norm_num at h; exact h
  · have h := figNine_splittingWeight_eq hXZ figNine_subsetTreeWeight_X_eq
      figNine_partitionArcTreeWeight_XZ_eq; norm_num at h; exact h
  · have h := figNine_splittingWeight_eq hZY figNine_subsetTreeWeight_Z_eq
      figNine_partitionArcTreeWeight_ZY_eq; norm_num at h; exact h

/-! ### Figures 2–3 Forests `F`, `H`, Minimal Principal Strict Inequality, and `hat Ψ` -/

/-- Spanning 2-component forest `F` of Figure 2 (`Splitting.tex` lines 411–438):
arcs `(v, y):7, (x, y):4, (s, x):1, (p, r):2, (q, r):2, (u, t):2, (t, x):1`, roots `y=6, r=5`. -/
@[expose] def figNineForestF : Digraph (Fin 9) where
  Adj a b :=
    (a = 7 ∧ b = 6) ∨ (a = 3 ∧ b = 6) ∨ (a = 0 ∧ b = 3) ∨
    (a = 2 ∧ b = 5) ∨ (a = 8 ∧ b = 5) ∨ (a = 4 ∧ b = 1) ∨ (a = 1 ∧ b = 3)

/-- Spanning 2-component forest `H` of Figure 2 (`Splitting.tex` lines 467–494):
arcs `(y, v):5, (s, x):1, (x, u):1, (p, r):2, (r, q):1, (u, y):6, (t, x):1`, roots `v=7, q=8`. -/
@[expose] def figNineForestH : Digraph (Fin 9) where
  Adj a b :=
    (a = 6 ∧ b = 7) ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨
    (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 8) ∨ (a = 4 ∧ b = 6) ∨ (a = 1 ∧ b = 3)

/-- Minimal principal `F_min` of `F' = H'` in `Ψ|ℵ`: takes minimal `T_{XY}` tree
`(u,t),(t,x),(s,x),(x,y)` (weight `8`) on `X`, minimal `T^•_Y` tree `(y,v)` (weight `5`) on `Y`,
and minimal `T^•_Z` tree `(p,r),(r,q)` (weight `3`) on `Z`. -/
@[expose] def figNineForestFMin : Digraph (Fin 9) where
  Adj a b :=
    (a = 6 ∧ b = 7) ∨ (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 8) ∨
    (a = 4 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 6)

/-- Common representative `F' = H' ∈ F^2(Ψ|ℵ)` of `F`, `H`, and `F_min` in Figure 2
(`Splitting.tex` lines 441–452): single arc `(X, Y)`, roots `Y` and `Z`. -/
@[expose] def figNineSplitF' : Digraph figNinePartition.parts where
  Adj A B :=
    A = ⟨{0, 1, 3, 4}, by simp [figNinePartition]⟩ ∧
    B = ⟨{6, 7}, by simp [figNinePartition]⟩

private lemma figNine_isEnteringForest_of_height {G : Digraph (Fin 9)} (h : Fin 9 → ℕ)
    (hdec : ∀ a b, G.Adj a b → h b < h a)
    (hout : ∀ v u₁ u₂, G.Adj v u₁ → G.Adj v u₂ → u₁ = u₂) :
    IsEnteringForest G := by
  rw [isEnteringForest_iff]
  refine ⟨?_, hout⟩
  intro v hcyc
  have hlt : ∀ {a b : Fin 9}, TransGen G.Adj a b → h b < h a := by
    intro a b hab
    induction hab with
    | single h1 => exact hdec _ _ h1
    | tail _ h1 ih => exact lt_trans (hdec _ _ h1) ih
  exact Nat.lt_irrefl _ (hlt hcyc)

private lemma figNineForestF_isEnteringForest : IsEnteringForest figNineForestF := by
  refine figNine_isEnteringForest_of_height
    (fun i ↦ if i = 6 ∨ i = 5 then 0 else if i = 3 ∨ i = 7 ∨ i = 2 ∨ i = 8 then 1
      else if i = 0 ∨ i = 1 then 2 else 3)
    (by intro a b h; dsimp [figNineForestF] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by intro v u₁ u₂ h1 h2; dsimp [figNineForestF] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ |
          ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢)

private lemma figNineForestH_isEnteringForest : IsEnteringForest figNineForestH := by
  refine figNine_isEnteringForest_of_height
    (fun i ↦ if i = 7 ∨ i = 8 then 0 else if i = 6 ∨ i = 5 then 1
      else if i = 4 ∨ i = 2 then 2 else if i = 3 then 3 else 4)
    (by intro a b h; dsimp [figNineForestH] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by intro v u₁ u₂ h1 h2; dsimp [figNineForestH] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ |
          ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢)

private lemma figNineForestFMin_isEnteringForest : IsEnteringForest figNineForestFMin := by
  refine figNine_isEnteringForest_of_height
    (fun i ↦ if i = 7 ∨ i = 8 then 0 else if i = 6 ∨ i = 5 then 1
      else if i = 3 ∨ i = 2 then 2 else if i = 0 ∨ i = 1 then 3 else 4)
    (by intro a b h; dsimp [figNineForestFMin] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by intro v u₁ u₂ h1 h2; dsimp [figNineForestFMin] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ |
          ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> simp at h2a ⊢)

private lemma figNineForestF_le : figNineForestF ≤ figNineDigraph := by
  intro a b h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [figNineDigraph]

private lemma figNineForestH_le : figNineForestH ≤ figNineDigraph := by
  intro a b h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [figNineDigraph]

lemma figNineForestFMin_le : figNineForestFMin ≤ figNineDigraph := by
  intro a b h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [figNineDigraph]

private lemma figNine_isDivisible_of_parts {G : Digraph (Fin 9)}
    (hG : IsEnteringForest G) (hX : ((Subdigraph.ofDigraph G (le_refl G)).induce
      (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9))).IsSubsetTree
        (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)))
    (hY : ((Subdigraph.ofDigraph G (le_refl G)).induce
      (({6, 7} : Finset (Fin 9)) : Set (Fin 9))).IsSubsetTree
        (({6, 7} : Finset (Fin 9)) : Set (Fin 9)))
    (hZ : ((Subdigraph.ofDigraph G (le_refl G)).induce
      (({2, 5, 8} : Finset (Fin 9)) : Set (Fin 9))).IsSubsetTree
        (({2, 5, 8} : Finset (Fin 9)) : Set (Fin 9))) :
    IsDivisibleEnteringForest G figNinePartition := by
  refine ⟨hG, fun D hD ↦ ?_⟩
  have hmem : D = {0, 1, 3, 4} ∨ D = {6, 7} ∨ D = {2, 5, 8} := by
    simpa [figNinePartition] using hD
  rcases hmem with rfl | rfl | rfl
  exacts [hX, hY, hZ]

private lemma figNine_induce_tree_of_step {G : Digraph (Fin 9)}
    (hG : IsEnteringForest G) (D : Finset (Fin 9)) (q : Fin 9) (hq : q ∈ D)
    (step : Fin 9 → Fin 9) (h : Fin 9 → ℕ)
    (hstep : ∀ u ∈ D, u ≠ q → G.Adj u (step u) ∧ step u ∈ D ∧ h (step u) < h u) :
    ((Subdigraph.ofDigraph G (le_refl G)).induce (D : Set (Fin 9))).IsSubsetTree
      (D : Set (Fin 9)) := by
  let T := (Subdigraph.ofDigraph G (le_refl G)).induce (D : Set (Fin 9))
  have hT_forest : T.IsEnteringForest :=
    ((Subdigraph.ofDigraph G (le_refl G)).isEnteringForest_iff_toDigraph.mpr hG).induce
      (D : Set (Fin 9))
  refine ⟨by simp [Subdigraph.induce_verts], hT_forest, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have hreach_lt : ∀ n : ℕ, ∀ u, (hu : u ∈ D) → h u ≤ n →
      T.coe.toSimpleGraphInclusive.Reachable
        ⟨u, by simp [T, Subdigraph.induce_verts, hu]⟩
        ⟨q, by simp [T, Subdigraph.induce_verts, hq]⟩ := by
    intro n
    induction n with
    | zero =>
      intro u hu hle
      by_cases hne : u = q
      · subst hne; exact SimpleGraph.Reachable.refl _
      · exact absurd (Nat.le_zero.mp hle ▸ (hstep u hu hne).2.2) (Nat.not_lt_zero _)
    | succ n ih =>
      intro u hu hle
      by_cases hne : u = q
      · subst hne; exact SimpleGraph.Reachable.refl _
      · obtain ⟨hadj, hsD, hlt⟩ := hstep u hu hne
        have hadjT : T.coe.toSimpleGraphInclusive.Adj
            ⟨u, by simp [T, Subdigraph.induce_verts, hu]⟩
            ⟨step u, by simp [T, Subdigraph.induce_verts, hsD]⟩ :=
          ⟨fun heq ↦ (by have : u = step u := congrArg Subtype.val heq
                         rw [← this] at hlt; exact Nat.lt_irrefl _ hlt),
            .inl ((Subdigraph.coe_adj T _ _).mpr ⟨hadj, hu, hsD⟩)⟩
        exact hadjT.reachable.trans (ih (step u) hsD (Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hle)))
  refine ⟨⟨q, by simp [Subdigraph.induce_verts, hq]⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  have huD : u ∈ D := by simpa [T, Subdigraph.induce_verts] using hu
  exact (hreach_lt (h u) u huD (le_refl _)).symm

private lemma figNineForestF_divisible :
    IsDivisibleEnteringForest figNineForestF figNinePartition := by
  let step : Fin 9 → Fin 9
    | 0 => 3 | 1 => 3 | 4 => 1 | 7 => 6 | 2 => 5 | 8 => 5 | i => i
  let ht : Fin 9 → ℕ
    | 3 => 0 | 6 => 0 | 5 => 0 | 4 => 2 | _ => 1
  refine figNine_isDivisible_of_parts figNineForestF_isEnteringForest
    (figNine_induce_tree_of_step figNineForestF_isEnteringForest {0, 1, 3, 4} 3 (by decide)
      step ht (by intro u hu hne; fin_cases u <;> simp_all [figNineForestF, step, ht]))
    (figNine_induce_tree_of_step figNineForestF_isEnteringForest {6, 7} 6 (by decide)
      step ht (by intro u hu hne; fin_cases u <;> simp_all [figNineForestF, step, ht]))
    (figNine_induce_tree_of_step figNineForestF_isEnteringForest {2, 5, 8} 5 (by decide)
      step ht (by intro u hu hne; fin_cases u <;> simp_all [figNineForestF, step, ht]))

private lemma figNineForestH_divisible :
    IsDivisibleEnteringForest figNineForestH figNinePartition := by
  let step : Fin 9 → Fin 9
    | 0 => 3 | 3 => 4 | 1 => 3 | 6 => 7 | 2 => 5 | 5 => 8 | i => i
  let ht : Fin 9 → ℕ
    | 4 => 0 | 7 => 0 | 8 => 0 | 0 => 2 | 1 => 2 | 2 => 2 | _ => 1
  refine figNine_isDivisible_of_parts figNineForestH_isEnteringForest
    (figNine_induce_tree_of_step figNineForestH_isEnteringForest {0, 1, 3, 4} 4 (by decide)
      step ht (by intro u hu hne; fin_cases u <;> simp_all [figNineForestH, step, ht]))
    (figNine_induce_tree_of_step figNineForestH_isEnteringForest {6, 7} 7 (by decide)
      step ht (by intro u hu hne; fin_cases u <;> simp_all [figNineForestH, step, ht]))
    (figNine_induce_tree_of_step figNineForestH_isEnteringForest {2, 5, 8} 8 (by decide)
      step ht (by intro u hu hne; fin_cases u <;> simp_all [figNineForestH, step, ht]))

private lemma figNineForestFMin_divisible :
    IsDivisibleEnteringForest figNineForestFMin figNinePartition := by
  let step : Fin 9 → Fin 9
    | 0 => 3 | 1 => 3 | 4 => 1 | 6 => 7 | 2 => 5 | 5 => 8 | i => i
  let ht : Fin 9 → ℕ
    | 3 => 0 | 7 => 0 | 8 => 0 | 4 => 2 | 2 => 2 | _ => 1
  refine figNine_isDivisible_of_parts figNineForestFMin_isEnteringForest
    (figNine_induce_tree_of_step figNineForestFMin_isEnteringForest {0, 1, 3, 4} 3 (by decide)
      step ht (by intro u hu hne; fin_cases u <;> simp_all [figNineForestFMin, step, ht]))
    (figNine_induce_tree_of_step figNineForestFMin_isEnteringForest {6, 7} 7 (by decide)
      step ht (by intro u hu hne; fin_cases u <;> simp_all [figNineForestFMin, step, ht]))
    (figNine_induce_tree_of_step figNineForestFMin_isEnteringForest {2, 5, 8} 8 (by decide)
      step ht (by intro u hu hne; fin_cases u <;> simp_all [figNineForestFMin, step, ht]))

private lemma figNine_splitting_eq_F' {G : Digraph (Fin 9)}
    (hGdiv : IsDivisibleEnteringForest G figNinePartition)
    (hx : ∃ x ∈ ({0, 1, 3, 4} : Finset (Fin 9)), ∃ y ∈ ({6, 7} : Finset (Fin 9)), G.Adj x y)
    (hno : ∀ a b, G.Adj a b →
      (a ∈ ({0, 1, 3, 4} : Finset (Fin 9)) ∧ b ∈ ({6, 7} : Finset (Fin 9))) ∨
      ((a ∈ ({0, 1, 3, 4} : Finset (Fin 9)) ∧ b ∈ ({0, 1, 3, 4} : Finset (Fin 9))) ∨
       (a ∈ ({6, 7} : Finset (Fin 9)) ∧ b ∈ ({6, 7} : Finset (Fin 9))) ∨
       (a ∈ ({2, 5, 8} : Finset (Fin 9)) ∧ b ∈ ({2, 5, 8} : Finset (Fin 9))))) :
    figNineSplitF' = splittingDigraph G figNinePartition := by
  ext A B
  rw [hGdiv.splittingDigraph_adj_iff]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨by decide, hx⟩
  · rintro ⟨hne, a, ha, b, hb, hab⟩
    have heq_part : ∀ {P D : Finset (Fin 9)} {x : Fin 9}, P ∈ figNinePartition.parts →
        D ∈ figNinePartition.parts → x ∈ P → x ∈ D → P = D := by
      intro P D x hP hD hxP hxD
      by_contra hne'
      exact Finset.disjoint_left.mp (figNinePartition.disjoint hP hD hne') hxP hxD
    rcases hno a b hab with ⟨haX, hbY⟩ | (⟨haD, hbD⟩ | ⟨haD, hbD⟩ | ⟨haD, hbD⟩)
    · exact ⟨Subtype.ext (heq_part A.2 (by simp [figNinePartition]) ha haX),
        Subtype.ext (heq_part B.2 (by simp [figNinePartition]) hb hbY)⟩
    all_goals exact (hne (Subtype.ext ((heq_part A.2 (by simp [figNinePartition]) ha haD).trans
      (heq_part B.2 (by simp [figNinePartition]) hb hbD).symm))).elim

private lemma figNine_card_sinks_two {G : Digraph (Fin 9)} (r₁ r₂ : Fin 9) (hne : r₁ ≠ r₂)
    (hsink : ∀ v : Fin 9, G.IsSink v ↔ v = r₁ ∨ v = r₂) :
    (@Finset.filter (Fin 9) (fun v ↦ G.IsSink v) (Classical.decPred _) Finset.univ).card = 2 := by
  have hset : (@Finset.filter (Fin 9) (fun v ↦ G.IsSink v) (Classical.decPred _) Finset.univ) =
      {r₁, r₂} := by
    ext v; simp [Finset.mem_filter, hsink]
  rw [hset, Finset.card_pair hne]

private lemma figNine_splitF_eq :
    figNineSplitF' = splittingDigraph figNineForestF figNinePartition := by
  refine figNine_splitting_eq_F' figNineForestF_divisible
    ⟨3, by decide, 6, by decide, by simp [figNineForestF]⟩ fun a b hab ↦ ?_
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma figNineSplitF'_mem_kEnteringForests :
    figNineSplitF' ∈ kEnteringForests (splittingDigraph figNineDigraph figNinePartition) 2 := by
  have hF_k2 : figNineForestF ∈ kEnteringForests figNineDigraph 2 := by
    refine ⟨figNineForestF_le, figNineForestF_isEnteringForest, figNine_card_sinks_two 6 5
      (by decide) fun v ↦ ?_⟩
    rw [isSink_iff]; fin_cases v <;> simp [figNineForestF]
  obtain ⟨F', ⟨hF'_k, hF'_rep⟩, _⟩ :=
    existsUnique_representative hF_k2 figNineForestF_divisible
  rwa [hF'_rep.2, ← figNine_splitF_eq] at hF'_k

/-- **Figure 2 Witness** (`Splitting.tex` lines 394–501): spanning 2-component forests `F` and `H`
are both `figNinePartition`-divisible with the same representative `F' = H' ∈ F^2(Ψ|ℵ)`, yet
their splitting weights along `(X, Y)` satisfy `f^ℵ_{XY} = 4 < 5 = ψ^ℵ_{XY} < 6 = h^ℵ_{XY}`. -/
theorem figNine_figureTwo_witness :
    let X : figNinePartition.parts := ⟨{0, 1, 3, 4}, by simp [figNinePartition]⟩
    let Y : figNinePartition.parts := ⟨{6, 7}, by simp [figNinePartition]⟩
    figNineForestF ∈ divisibleKEnteringForests figNineDigraph figNinePartition 2 ∧
    figNineForestH ∈ divisibleKEnteringForests figNineDigraph figNinePartition 2 ∧
    IsPrincipal figNineDigraph figNinePartition figNineSplitF' figNineForestF ∧
    IsPrincipal figNineDigraph figNinePartition figNineSplitF' figNineForestH ∧
    splittingWeight figNineForestF figNineWeight figNinePartition X Y = 4 ∧
    splittingWeight figNineForestH figNineWeight figNinePartition X Y = 6 ∧
    splittingWeight figNineDigraph figNineWeight figNinePartition X Y = 5 := by
  intro X Y
  have hF_k2 : figNineForestF ∈ kEnteringForests figNineDigraph 2 :=
    ⟨figNineForestF_le, figNineForestF_isEnteringForest, figNine_card_sinks_two 6 5
      (by decide) fun v ↦ by rw [isSink_iff]; fin_cases v <;> simp [figNineForestF]⟩
  have hH_k2 : figNineForestH ∈ kEnteringForests figNineDigraph 2 :=
    ⟨figNineForestH_le, figNineForestH_isEnteringForest, figNine_card_sinks_two 7 8
      (by decide) fun v ↦ by rw [isSink_iff]; fin_cases v <;> simp [figNineForestH]⟩
  have hsplitH : figNineSplitF' = splittingDigraph figNineForestH figNinePartition := by
    refine figNine_splitting_eq_F' figNineForestH_divisible
      ⟨4, by decide, 6, by decide, by simp [figNineForestH]⟩ fun a b hab ↦ ?_
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hXY_F' : figNineSplitF'.Adj X Y := ⟨rfl, rfl⟩
  have hswF : splittingWeight figNineForestF figNineWeight figNinePartition X Y = 4 := by
    have h := splittingWeight_forest_eq figNineWeight figNineForestF_divisible
      (figNine_splitF_eq ▸ hXY_F') (x := 3) (y := 6) (by decide) (by decide)
      (by simp [figNineForestF])
    rw [h]; simp [figNineWeight, figNineWeightNat]
  have hswH : splittingWeight figNineForestH figNineWeight figNinePartition X Y = 6 := by
    have h := splittingWeight_forest_eq figNineWeight figNineForestH_divisible
      (hsplitH ▸ hXY_F') (x := 4) (y := 6) (by decide) (by decide) (by simp [figNineForestH])
    rw [h]; simp [figNineWeight, figNineWeightNat]
  exact ⟨⟨hF_k2, figNineForestF_divisible⟩, ⟨hH_k2, figNineForestH_divisible⟩,
    ⟨figNineForestF_le, figNineForestF_divisible, figNine_splitF_eq⟩,
    ⟨figNineForestH_le, figNineForestH_divisible, hsplitH⟩,
    hswF, hswH, figNine_exact_weights.2.2.2.2.2.2.2.2.1⟩

private lemma figNine_outWeight_eq {G : Digraph (Fin 9)} {D : Finset (Fin 9)}
    {S : Finset (Fin 9 × Fin 9)} (hS : ∀ a b, (a ∈ D ∧ G.Adj a b) ↔ (a, b) ∈ S) :
    outWeight G figNineWeight (D : Set (Fin 9)) = ∑ p ∈ S, figNineWeight p.1 p.2 := by
  simp only [outWeight_def]
  have hfilter : (@Finset.filter (Fin 9 × Fin 9)
      (fun p : Fin 9 × Fin 9 ↦ p.1 ∈ (D : Set (Fin 9)) ∧ G.Adj p.1 p.2)
      (Classical.decPred _) Finset.univ) = S := by
    ext ⟨a, b⟩; simpa [Finset.mem_filter] using hS a b
  rw [hfilter]

/-- **Theorem 2 Strict Inequality Witness** (`Splitting.tex` lines 645–673): `figNineForestFMin` is
a minimal principal of `figNineSplitF' ∈ F^2(Ψ|ℵ)`, with unique `(X, Y)`-arc `(x, y) = (3, 6)`,
satisfying `ψ^ℵ_{XY} = 5 > 4 = f^ℵ_{XY}` because `F_min|_X ∉ tilde T^•_X` (`Υ^{F_min|_X} = 4 >
3 = λ^•_X`). -/
theorem figNine_theorem2_strict_witness :
    let X : figNinePartition.parts := ⟨{0, 1, 3, 4}, by simp [figNinePartition]⟩
    let Y : figNinePartition.parts := ⟨{6, 7}, by simp [figNinePartition]⟩
    figNineSplitF' ∈ kEnteringForests (splittingDigraph figNineDigraph figNinePartition) 2 ∧
    IsMinimalPrincipal figNineDigraph figNineWeight figNinePartition
      figNineSplitF' figNineForestFMin ∧
    figNineForestFMin.Adj 3 6 ∧ (3 : Fin 9) ∈ X.1 ∧ (6 : Fin 9) ∈ Y.1 ∧
    splittingWeight figNineForestFMin figNineWeight figNinePartition X Y = 4 ∧
    splittingWeight figNineDigraph figNineWeight figNinePartition X Y = 5 ∧
    ¬ ((Subdigraph.ofDigraph figNineForestFMin figNineForestFMin_le).induce
      (X.1 : Set (Fin 9))).IsMinSubsetTree figNineWeight (X.1 : Set (Fin 9)) := by
  intro X Y
  have hsplitMin : figNineSplitF' = splittingDigraph figNineForestFMin figNinePartition := by
    refine figNine_splitting_eq_F' figNineForestFMin_divisible
      ⟨3, by decide, 6, by decide, by simp [figNineForestFMin]⟩ fun a b hab ↦ ?_
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hprin : IsPrincipal figNineDigraph figNinePartition figNineSplitF' figNineForestFMin :=
    ⟨figNineForestFMin_le, figNineForestFMin_divisible, hsplitMin⟩
  have hmin : IsMinimalPrincipal figNineDigraph figNineWeight figNinePartition
      figNineSplitF' figNineForestFMin := by
    rw [isMinimalPrincipal_iff figNineWeight figNineSplitF'_mem_kEnteringForests hprin]
    constructor
    · intro W hW
      have hW' : W = Y ∨ W.1 = {2, 5, 8} ∨ W = X := by
        have hmem := W.2
        simp only [figNinePartition, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · right; right; exact Subtype.ext h
        · left; exact Subtype.ext h
        · right; left; exact h
      rcases hW' with rfl | hWZ | rfl
      · have houtY : outWeight figNineForestFMin figNineWeight (Y.1 : Set (Fin 9)) = 5 := by
          change outWeight figNineForestFMin figNineWeight
            (({6, 7} : Finset (Fin 9)) : Set (Fin 9)) = 5
          rw [figNine_outWeight_eq (S := {(6, 7)}) (by
            intro a b; constructor
            · rintro ⟨ha, hab⟩; dsimp [figNineForestFMin] at hab
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              all_goals first | (simp; done) | (exfalso; revert ha; decide)
            · intro h; simp only [Finset.mem_singleton, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; exact ⟨by decide, by simp [figNineForestFMin]⟩)]
          simp [figNineWeight, figNineWeightNat]
        rw [houtY]; exact figNine_subsetTreeWeight_Y_eq.symm
      · have hW_eq : W = ⟨{2, 5, 8}, by simp [figNinePartition]⟩ := Subtype.ext hWZ
        subst hW_eq
        have houtZ : outWeight figNineForestFMin figNineWeight
            (({2, 5, 8} : Finset (Fin 9)) : Set (Fin 9)) = 3 := by
          rw [figNine_outWeight_eq (S := {(2, 5), (5, 8)}) (by
            intro a b; constructor
            · rintro ⟨ha, hab⟩; dsimp [figNineForestFMin] at hab
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              all_goals first | (simp; done) | (exfalso; revert ha; decide)
            · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                exact ⟨by decide, by simp [figNineForestFMin]⟩)]
          simp [figNineWeight, figNineWeightNat]; norm_num
        rw [houtZ]; exact figNine_subsetTreeWeight_Z_eq.symm
      · exact (hW Y ⟨rfl, rfl⟩).elim
    · intro A B hAB
      rcases hAB with ⟨rfl, rfl⟩
      have houtX : outWeight figNineForestFMin figNineWeight (X.1 : Set (Fin 9)) = 8 := by
        change outWeight figNineForestFMin figNineWeight
          (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) = 8
        rw [figNine_outWeight_eq (S := {(4, 1), (1, 3), (0, 3), (3, 6)}) (by
          intro a b; constructor
          · rintro ⟨ha, hab⟩; dsimp [figNineForestFMin] at hab
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            all_goals first | (simp; done) | (exfalso; revert ha; decide)
          · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              exact ⟨by decide, by simp [figNineForestFMin]⟩)]
        simp [figNineWeight, figNineWeightNat]; norm_num
      rw [houtX]; exact figNine_partitionArcTreeWeight_XY_eq.symm
  have hadj36 : figNineForestFMin.Adj 3 6 := by simp [figNineForestFMin]
  have hXY_F' : figNineSplitF'.Adj X Y := ⟨rfl, rfl⟩
  have hswMin : splittingWeight figNineForestFMin figNineWeight figNinePartition X Y = 4 := by
    have h := splittingWeight_forest_eq figNineWeight figNineForestFMin_divisible
      (hsplitMin ▸ hXY_F') (x := 3) (y := 6) (by decide) (by decide) hadj36
    rw [h]; simp [figNineWeight, figNineWeightNat]
  have hswPsi : splittingWeight figNineDigraph figNineWeight figNinePartition X Y = 5 :=
    figNine_exact_weights.2.2.2.2.2.2.2.2.1
  have hnot_min : ¬ ((Subdigraph.ofDigraph figNineForestFMin figNineForestFMin_le).induce
      (X.1 : Set (Fin 9))).IsMinSubsetTree figNineWeight (X.1 : Set (Fin 9)) := by
    have hth2 := (minimalPrincipal_splittingWeight_ge figNineWeight
      figNineSplitF'_mem_kEnteringForests hmin (X := X) (Y := Y) ⟨rfl, rfl⟩
      (by decide) (by decide) hadj36).2
    intro hcontra
    have heq := hth2.mpr hcontra
    rw [hswPsi, hswMin] at heq
    norm_num at heq
  exact ⟨figNineSplitF'_mem_kEnteringForests, hmin, hadj36, by decide, by decide,
    hswMin, hswPsi, hnot_min⟩

/-- **Figure 3 Lightweight Witness** (`Splitting.tex` lines 733–853): the forest `F` from
Figure 2 is a subgraph of `hat Ψ = lightweightDigraph Ψ w ℵ`, whereas `H` (which shares the
same representative `F' = H'`) is not a subgraph of `hat Ψ` because `(u, y) = (4, 6)` of weight `6`
belongs to no minimal subset tree or minimal partition-arc tree. -/
theorem figNine_figureThree_lightweight_witness :
    figNineForestF ≤ lightweightDigraph figNineDigraph figNineWeight figNinePartition ∧
    ¬ (figNineForestH ≤ lightweightDigraph figNineDigraph figNineWeight figNinePartition) := by
  have hXY_min : figNineTreeXY.IsMinPartitionArcTree figNineWeight
      (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9))
      (({6, 7} : Finset (Fin 9)) : Set (Fin 9)) :=
    ⟨figNineTreeXY_isPartitionArcTree, by
      rw [figNineTreeXY_totalWeight, figNine_partitionArcTreeWeight_XY_eq]⟩
  have hYX_min : figNineTreeYX.IsMinPartitionArcTree figNineWeight
      (({6, 7} : Finset (Fin 9)) : Set (Fin 9))
      (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) :=
    ⟨figNineTreeYX_isPartitionArcTree, by
      rw [figNineTreeYX_totalWeight, figNine_partitionArcTreeWeight_YX_eq]⟩
  have hZY_min : figNineTreeZY.IsMinPartitionArcTree figNineWeight
      (({2, 5, 8} : Finset (Fin 9)) : Set (Fin 9))
      (({6, 7} : Finset (Fin 9)) : Set (Fin 9)) :=
    ⟨figNineTreeZY_isPartitionArcTree, by
      rw [figNineTreeZY_totalWeight, figNine_partitionArcTreeWeight_ZY_eq]⟩
  constructor
  · intro a b hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨{6, 7}, by simp [figNinePartition], {0, 1, 3, 4}, by simp [figNinePartition],
        figNineTreeYX, hYX_min, by simp [figNineTreeYX_adj]⟩
    · exact Or.inr ⟨{0, 1, 3, 4}, by simp [figNinePartition], {6, 7}, by simp [figNinePartition],
        figNineTreeXY, hXY_min, by simp [figNineTreeXY_adj]⟩
    · exact Or.inr ⟨{0, 1, 3, 4}, by simp [figNinePartition], {6, 7}, by simp [figNinePartition],
        figNineTreeXY, hXY_min, by simp [figNineTreeXY_adj]⟩
    · exact Or.inr ⟨{2, 5, 8}, by simp [figNinePartition], {6, 7}, by simp [figNinePartition],
        figNineTreeZY, hZY_min, by simp [figNineTreeZY_adj]⟩
    · exact Or.inr ⟨{2, 5, 8}, by simp [figNinePartition], {6, 7}, by simp [figNinePartition],
        figNineTreeZY, hZY_min, by simp [figNineTreeZY_adj]⟩
    · exact Or.inr ⟨{0, 1, 3, 4}, by simp [figNinePartition], {6, 7}, by simp [figNinePartition],
        figNineTreeXY, hXY_min, by simp [figNineTreeXY_adj]⟩
    · exact Or.inr ⟨{0, 1, 3, 4}, by simp [figNinePartition], {6, 7}, by simp [figNinePartition],
        figNineTreeXY, hXY_min, by simp [figNineTreeXY_adj]⟩
  · intro hle
    have h46 : (lightweightDigraph figNineDigraph figNineWeight figNinePartition).Adj 4 6 :=
      hle (by simp [figNineForestH])
    rcases h46 with ⟨A, hAP, T, hT, hT46⟩ | ⟨A, hAP, B, hBP, T, hT, hT46⟩
    · have h4A : (4 : Fin 9) ∈ A := by
        have := T.fst_mem hT46; rwa [hT.1.1, Finset.mem_coe] at this
      have h6A : (6 : Fin 9) ∈ A := by
        have := T.snd_mem hT46; rwa [hT.1.1, Finset.mem_coe] at this
      simp only [figNinePartition, Finset.mem_insert, Finset.mem_singleton] at hAP
      rcases hAP with rfl | rfl | rfl <;> revert h4A h6A <;> decide
    · obtain ⟨r, ⟨hrB, hrA, hverts, hrsink, q, ⟨hqA, hqr, hTq⟩, hquniq⟩, _⟩ :=
        hT.1.existsUnique_arc_between
      have h4T : (4 : Fin 9) ∈ T.verts := T.fst_mem hT46
      have h4_ne_r : (4 : Fin 9) ≠ r := fun heq ↦ hrsink 6 (heq ▸ hT46)
      have h4A : (4 : Fin 9) ∈ A := by
        rw [hverts, Set.mem_insert_iff] at h4T
        exact h4T.resolve_left h4_ne_r
      have hAX : A = {0, 1, 3, 4} := by
        simp only [figNinePartition, Finset.mem_insert, Finset.mem_singleton] at hAP
        rcases hAP with rfl | rfl | rfl; · rfl
        all_goals exfalso; revert h4A; decide
      subst hAX
      have h6_not_X : (6 : Fin 9) ∉ (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) := by decide
      have h6T : (6 : Fin 9) ∈ T.verts := T.snd_mem hT46
      have h6_eq_r : (6 : Fin 9) = r := by
        rw [hverts, Set.mem_insert_iff] at h6T
        exact h6T.resolve_right h6_not_X
      subst h6_eq_r
      have hBY : B = {6, 7} := by
        simp only [figNinePartition, Finset.mem_insert, Finset.mem_singleton] at hBP
        rcases hBP with rfl | rfl | rfl
        · exfalso; revert hrB; decide
        · rfl
        · exfalso; revert hrB; decide
      subst hBY
      have hq_eq : q = 4 := by
        have h4T_ind : (T.induce (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9))).IsRootedSubsetTree
            (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) 4 := by
          refine ⟨by simp [Subdigraph.induce_verts, hverts], hTq.2.1, by decide, fun w hw ↦ ?_⟩
          rw [Subdigraph.induce_adj] at hw
          have hw6 : (⟨w, T.snd_mem hw.1⟩ : T.verts) = ⟨6, h6T⟩ :=
            hT.1.isOutRootedSubsetTree.1.1.eq_of_adj_left
              ((Subdigraph.coe_adj T ⟨4, h4T⟩ ⟨w, T.snd_mem hw.1⟩).mpr hw.1)
              ((Subdigraph.coe_adj T ⟨4, h4T⟩ ⟨6, h6T⟩).mpr hT46)
          exact h6_not_X (by have : w = 6 := congrArg Subtype.val hw6; exact this ▸ hw.2.2)
        exact (hquniq 4 ⟨by decide, hT46, h4T_ind⟩).symm
      subst hq_eq
      have hT_wt : T.totalWeight figNineWeight = 8 := by
        have hwt := hT.2
        rw [figNine_partitionArcTreeWeight_XY_eq, WithTop.coe_inj] at hwt
        exact hwt
      have hX_wt : 3 ≤ (T.induce (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9))).totalWeight
          figNineWeight := by
        have hq4 := figNine_rootedSubsetTreeWeight_ge_X 4
        rw [ite_eq_left rfl] at hq4
        exact WithTop.coe_le_coe.mp (hq4.trans (rootedSubsetTreeWeight_le_of_mem hTq))
      have hsplit_wt : T.totalWeight figNineWeight =
          (T.induce (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9))).totalWeight figNineWeight +
            figNineWeight 4 6 := by
        classical
        simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
        have hS : (@Finset.filter (Fin 9 × Fin 9)
              (fun p : Fin 9 × Fin 9 ↦ p.1 ∈ Set.univ ∧ T.toDigraph.Adj p.1 p.2)
              (Classical.decPred _) Finset.univ) =
            insert (4, 6) (@Finset.filter (Fin 9 × Fin 9)
              (fun p : Fin 9 × Fin 9 ↦ p.1 ∈ Set.univ ∧
                (T.induce (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9))).toDigraph.Adj p.1 p.2)
              (Classical.decPred _) Finset.univ) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ,
            Finset.mem_insert, Prod.mk.injEq, Subdigraph.toDigraph_adj]
          rw [hT.1.adj_iff_of_between hrA hverts hrsink hqA hqr hTq (fun q' h' ↦ hquniq q' h')]
          tauto
        have hnot_mem : (4, 6) ∉ (@Finset.filter (Fin 9 × Fin 9)
            (fun p : Fin 9 × Fin 9 ↦ p.1 ∈ Set.univ ∧
              (T.induce (({0, 1, 3, 4} : Finset (Fin 9)) : Set (Fin 9))).toDigraph.Adj p.1 p.2)
            (Classical.decPred _) Finset.univ) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ,
            Subdigraph.toDigraph_adj, Subdigraph.induce_adj]
          intro h; exact h6_not_X h.2.2
        rw [hS, Finset.sum_insert hnot_mem]
        ring
      have hw46 : figNineWeight 4 6 = 6 := by simp [figNineWeight, figNineWeightNat]
      linarith
end FiguresOneToThreeWitness
end Papers.arxiv_2507_11909
