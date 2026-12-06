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

/-!
# Rutenburg's Reduction Gadget and Forward Soundness (Appendix A)

Constructs the graph gadget of Rutenburg's reduction from strict `Existential-2-Level-3-CNF` to
`CliqueNodeDeletion` presented in Appendix A (`defensive_domination.tex:598–693`) of *A Note on the
Complexity of Defensive Domination* (`arXiv:2504.14390`), and proves its bipartite edge-cover
lemma, clause-clique cardinality identities, and forward soundness direction under standard Lean
axioms.

## Main definitions

* `RVert`, `encRVert`: tagged vertex representation and unary encoding for Rutenburg's graph.
* `rutDir`, `rutAdj`, `rutVerts`, `IsRutVertList`: adjacency relation, duplicate-free vertex list,
  and vertex-list specification of Rutenburg's graph.

## Main results

* `isRutVertList_rutVerts`: `rutVerts` satisfies `IsRutVertList`.
* `card_inQClique`: cardinality identities for each clause-`X` clique `Q_{C_k}`.
* `rutenburg_fwd`: forward soundness of Rutenburg's reduction (`defensive_domination.tex:669–693`).
-/

public section

namespace Papers.arxiv_2504_14390

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Vertex label `(tag, f₁, f₂, f₃, f₄)` of Rutenburg's graph:
* `(0, sgn, i, r, 0)`: `G_{x_i}` (`sgn = 0` negative, `sgn = 1` positive; `i < a`, `r < c`).
* `(1, sgn, j, 0, 0)`: `G_{y_j}` (`sgn = 0` negative, `sgn = 1` positive; `j < b`).
* `(2, kind, k, p, 0)`: `G_{C_k}` (`kind = 0` good, `kind = 1` bad, `(2, 1, k, 0, 0)` ugly;
  `k < c`, `p < 3`).
* `(3, i, r₁, r₂, h)`: edge-choice clique on `{xPos i r₁, xNeg i r₂}` (`h < t - 2`).
* `(4, k, p, q, h)`: edge-choice clique on `{good k p, bad k q}` (`h < t - 2`).
* `(5, k, h, 0, 0)`: auxiliary vertices of `Q_{C_k}` (`h < t - 1 - g_k`). -/
@[nolint defsWithUnderscore]
abbrev RVert := ℕ × (ℕ × (ℕ × (ℕ × ℕ)))

/-- Unary tuple encoding of `RVert`. -/
@[nolint defsWithUnderscore]
abbrev encRVert : RVert ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))

/-- Converts `Bool` to `{0, 1}`. -/
@[expose, nolint defsWithUnderscore]
def b2n (b : Bool) : ℕ := if b then 1 else 0

/-- The `p`-th literal of the `k`-th clause of `m` (defaulting to `(0, false)`). -/
@[expose, nolint defsWithUnderscore]
def litAt (m : CNF ℕ) (k p : ℕ) : ℕ × Bool :=
  (m.getD k []).getD p (0, false)

/-- Tests whether the `p`-th literal of clause `k` is an outer (`X`) variable (`< a`). -/
@[expose, nolint defsWithUnderscore]
def isXGood (m : CNF ℕ) (a k p : ℕ) : Bool :=
  decide ((litAt m k p).1 < a)

/-- Tests whether the `p`-th literal of clause `k` is an inner (`Y`) variable (`≥ a`). -/
@[expose, nolint defsWithUnderscore]
def isYGood (m : CNF ℕ) (a k p : ℕ) : Bool :=
  !(isXGood m a k p)

/-- Number of `X`-good positions among `{0, 1, 2}` in clause `k`. -/
@[expose, nolint defsWithUnderscore]
def xGoodCount (m : CNF ℕ) (a k : ℕ) : ℕ :=
  (if isXGood m a k 0 = true then 1 else 0) +
    (if isXGood m a k 1 = true then 1 else 0) +
    (if isXGood m a k 2 = true then 1 else 0)

private theorem xGoodCount_eq_card (m : CNF ℕ) (a k : ℕ) :
    xGoodCount m a k = ((Finset.univ : Finset (Fin 3)).filter fun p =>
      isXGood m a k p.1 = true).card := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.card_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [xGoodCount, Fin.val_zero, Fin.val_one, Fin.val_two, add_assoc]

/-- Every clause has at most `3` `X`-good positions. -/
theorem xGoodCount_le_three (m : CNF ℕ) (a k : ℕ) : xGoodCount m a k ≤ 3 := by
  dsimp only [xGoodCount]
  split <;> split <;> split <;> omega

/-- Tests whether clause `k` contains literal `(v, pol)` in positions `{0, 1, 2}`. -/
@[expose, nolint defsWithUnderscore]
def clauseHasLit (m : CNF ℕ) (k v : ℕ) (pol : Bool) : Bool :=
  decide (litAt m k 0 = (v, pol)) || decide (litAt m k 1 = (v, pol)) ||
    decide (litAt m k 2 = (v, pol))

/-- Characterization of `clauseHasLit` via `Fin 3` positions. -/
theorem clauseHasLit_iff (m : CNF ℕ) (k v : ℕ) (pol : Bool) :
    clauseHasLit m k v pol = true ↔ ∃ p : Fin 3, litAt m k p.1 = (v, pol) := by
  simp only [clauseHasLit, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨fun h => ?_, fun ⟨⟨p, hp⟩, h⟩ => ?_⟩
  · rcases h with (h0 | h1) | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  · match p, hp with
    | 0, _ => exact .inl (.inl h)
    | 1, _ => exact .inl (.inr h)
    | 2, _ => exact .inr h

/-- Clause index associated with a candidate member of a clause-`X` clique `Q_{C_k}`. -/
@[expose, nolint defsWithUnderscore]
def qClauseOf (u : RVert) : ℕ :=
  if u.1 = 5 then u.2.1 else if u.1 = 2 then u.2.2.1 else u.2.2.2.1

/-- Membership predicate of vertex `u` in the clause-`X` clique `Q_{C_k}`. -/
@[expose, nolint defsWithUnderscore]
def inQClique (m : CNF ℕ) (a k : ℕ) (u : RVert) : Bool :=
  (decide (u.1 = 5) && decide (u.2.1 = k)) ||
    (decide (u.1 = 2) && decide (u.2.1 = 0) && decide (u.2.2.1 = k) &&
      isXGood m a k u.2.2.2.1) ||
    (decide (u.1 = 0) && decide (u.2.2.2.1 = k) &&
      clauseHasLit m k u.2.2.1 (decide (u.2.1 = 1)))

/-- Any vertex in `Q_{C_k}` maps to clause index `k` under `qClauseOf`. -/
theorem qClauseOf_eq_of_inQClique {m : CNF ℕ} {a k : ℕ} {u : RVert}
    (h : inQClique m a k u = true) : qClauseOf u = k := by
  simp only [inQClique, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨h1, h2⟩ | ⟨⟨⟨h1, _⟩, h2⟩, _⟩) | ⟨⟨h1, h2⟩, _⟩ <;> simp [qClauseOf, h1, h2]

/-- Tests whether `u` is a clause-bad vertex or a `Y`-good vertex in `G_{C_k}`. -/
@[expose, nolint defsWithUnderscore]
def isBadOrYGood (m : CNF ℕ) (a : ℕ) (u : RVert) : Bool :=
  decide (u.1 = 2) && (decide (u.2.1 = 1) || isYGood m a u.2.2.1 u.2.2.2.1)

/-- Directed (pre-symmetrized) edge relation of Rutenburg's graph. -/
@[expose, nolint defsWithUnderscore]
def rutDir (m : CNF ℕ) (a : ℕ) (u v : RVert) : Bool :=
  -- (1) G_{x_i} = K_{c, c} and xEdgeClique K_t's
  (decide (u.1 = 0) && decide (v.1 = 0) && decide (u.2.1 ≠ v.2.1) &&
      decide (u.2.2.1 = v.2.2.1)) ||
  (decide (u.1 = 3) && decide (v.1 = 3) && decide (u.2.1 = v.2.1) &&
      decide (u.2.2.1 = v.2.2.1) && decide (u.2.2.2.1 = v.2.2.2.1)) ||
  (decide (u.1 = 3) && decide (v.1 = 0) && decide (u.2.1 = v.2.2.1) &&
      ((decide (v.2.1 = 1) && decide (v.2.2.2.1 = u.2.2.1)) ||
        (decide (v.2.1 = 0) && decide (v.2.2.2.1 = u.2.2.2.1)))) ||
  -- (2) G_{C_k} = K_{3, 3} and cEdgeClique K_t's
  (decide (u.1 = 2) && decide (v.1 = 2) && decide (u.2.1 ≠ v.2.1) &&
      decide (u.2.2.1 = v.2.2.1)) ||
  (decide (u.1 = 4) && decide (v.1 = 4) && decide (u.2.1 = v.2.1) &&
      decide (u.2.2.1 = v.2.2.1) && decide (u.2.2.2.1 = v.2.2.2.1)) ||
  (decide (u.1 = 4) && decide (v.1 = 2) && decide (u.2.1 = v.2.2.1) &&
      ((decide (v.2.1 = 0) && decide (v.2.2.2.1 = u.2.2.1)) ||
        (decide (v.2.1 = 1) && decide (v.2.2.2.1 = u.2.2.2.1)))) ||
  -- (3) Clause-X clique Q_{C_k}
  (decide (qClauseOf u = qClauseOf v) && inQClique m a (qClauseOf u) u &&
      inQClique m a (qClauseOf u) v) ||
  -- (4) Y-good to G_{y_j} (item:goody)
  (decide (u.1 = 2) && decide (u.2.1 = 0) && isYGood m a u.2.2.1 u.2.2.2.1 &&
      decide (v.1 = 1) &&
      (let l := litAt m u.2.2.1 u.2.2.2.1
       !(decide (v.2.2.1 = l.1 - a)) || decide (decide (v.2.1 = 1) = l.2))) ||
  -- (5) Ugly (bad k 0) to all G_{y_j} (item:uglyy)
  (decide (u.1 = 2) && decide (u.2.1 = 1) && decide (u.2.2.2.1 = 0) && decide (v.1 = 1)) ||
  -- (6) G_{y_j} to G_{y_{j'}} for j ≠ j' (item:yy)
  (decide (u.1 = 1) && decide (v.1 = 1) && decide (u.2.2.1 ≠ v.2.2.1)) ||
  -- (7) Cross-clause bad / Y-good edges for k ≠ k' (item:cross)
  (isBadOrYGood m a u && isBadOrYGood m a v && decide (u.2.2.1 ≠ v.2.2.1))

/-- Symmetric irreflexive Boolean adjacency of Rutenburg's graph. -/
@[expose, nolint defsWithUnderscore]
def rutAdj (m : CNF ℕ) (a : ℕ) (u v : RVert) : Bool :=
  decide (u ≠ v) && (rutDir m a u v || rutDir m a v u)

/-- Symmetry of `rutAdj`. -/
theorem rutAdj_symm (m : CNF ℕ) (a : ℕ) (u v : RVert) :
    rutAdj m a u v = rutAdj m a v u := by
  simp only [rutAdj]
  by_cases h : u = v
  · subst h; simp
  · simp [h, Ne.symm h, Bool.or_comm]

/-- Irreflexivity of `rutAdj`. -/
theorem rutAdj_irrefl (m : CNF ℕ) (a : ℕ) (u : RVert) : rutAdj m a u u = false := by
  simp [rutAdj]

/-- Complete duplicate-free vertex list of Rutenburg's graph on `(m, a, b, c)` with `t = b + c`. -/
@[expose, nolint defsWithUnderscore]
def rutVerts (m : CNF ℕ) (a b c : ℕ) : List RVert :=
  let t := b + c
  let v0 : List RVert := (List.range 2).flatMap fun sgn =>
    (List.range a).flatMap fun i => (List.range c).map fun r => (0, (sgn, (i, (r, 0))))
  let v1 : List RVert := (List.range 2).flatMap fun sgn =>
    (List.range b).map fun j => (1, (sgn, (j, (0, 0))))
  let v2 : List RVert := (List.range 2).flatMap fun kd =>
    (List.range c).flatMap fun k => (List.range 3).map fun p => (2, (kd, (k, (p, 0))))
  let v3 : List RVert := (List.range a).flatMap fun i =>
    (List.range c).flatMap fun r₁ => (List.range c).flatMap fun r₂ =>
      (List.range (t - 2)).map fun h => (3, (i, (r₁, (r₂, h))))
  let v4 : List RVert := (List.range c).flatMap fun k =>
    (List.range 3).flatMap fun p => (List.range 3).flatMap fun q =>
      (List.range (t - 2)).map fun h => (4, (k, (p, (q, h))))
  let v5 : List RVert := (List.range c).flatMap fun k =>
    (List.range (t - 1 - xGoodCount m a k)).map fun h => (5, (k, (h, (0, 0))))
  ((((v0 ++ v1) ++ v2) ++ v3) ++ v4) ++ v5

private theorem nodup_range_flatMap {β : Type*} (n : ℕ) {f : ℕ → List β}
    (hf : ∀ i < n, (f i).Nodup)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ y, y ∈ f i₁ → y ∈ f i₂ → False) :
    ((List.range n).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => hf i (List.mem_range.mp hi), ?_⟩
  exact List.nodup_range.imp fun hne y h₁ h₂ => hdisj _ _ hne y h₁ h₂

private theorem mem_rutVerts_iff {m : CNF ℕ} {a b c : ℕ} {u : RVert} :
    u ∈ rutVerts m a b c ↔
      (∃ sgn < 2, ∃ i < a, ∃ r < c, u = (0, (sgn, (i, (r, 0))))) ∨
      (∃ sgn < 2, ∃ j < b, u = (1, (sgn, (j, (0, 0))))) ∨
      (∃ kd < 2, ∃ k < c, ∃ p < 3, u = (2, (kd, (k, (p, 0))))) ∨
      (∃ i < a, ∃ r₁ < c, ∃ r₂ < c, ∃ h < b + c - 2, u = (3, (i, (r₁, (r₂, h))))) ∨
      (∃ k < c, ∃ p < 3, ∃ q < 3, ∃ h < b + c - 2, u = (4, (k, (p, (q, h))))) ∨
      (∃ k < c, ∃ h < b + c - 1 - xGoodCount m a k, u = (5, (k, (h, (0, 0))))) := by
  simp only [rutVerts, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    @eq_comm RVert _ u, or_assoc]

private theorem nodup_rutVerts (m : CNF ℕ) (a b c : ℕ) : (rutVerts m a b c).Nodup := by
  have hmap : ∀ (n : ℕ) (g : ℕ → RVert), Function.Injective g → ((List.range n).map g).Nodup :=
    fun _ _ hg => List.nodup_range.map hg
  have hnd0 := nodup_range_flatMap 2
    (fun s _ => nodup_range_flatMap a
      (fun i _ => hmap c (fun r => (0, (s, (i, (r, 0))))) fun _ _ h => by simpa using h)
      fun i₁ i₂ hne y h₁ h₂ => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁; obtain ⟨_, _, e⟩ := List.mem_map.mp h₂
        exact hne (congrArg (fun z : RVert => z.2.2.1) e).symm)
    fun s₁ s₂ hne y h₁ h₂ => by
      simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
      obtain ⟨_, _, _, _, rfl⟩ := h₁; obtain ⟨_, _, _, _, e⟩ := h₂
      exact hne (congrArg (fun z : RVert => z.2.1) e).symm
  have hnd1 := nodup_range_flatMap 2
    (fun s _ => hmap b (fun j => (1, (s, (j, (0, 0))))) fun _ _ h => by simpa using h)
    fun s₁ s₂ hne y h₁ h₂ => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁; obtain ⟨_, _, e⟩ := List.mem_map.mp h₂
      exact hne (congrArg (fun z : RVert => z.2.1) e).symm
  have hnd2 := nodup_range_flatMap 2
    (fun s _ => nodup_range_flatMap c
      (fun k _ => hmap 3 (fun p => (2, (s, (k, (p, 0))))) fun _ _ h => by simpa using h)
      fun k₁ k₂ hne y h₁ h₂ => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁; obtain ⟨_, _, e⟩ := List.mem_map.mp h₂
        exact hne (congrArg (fun z : RVert => z.2.2.1) e).symm)
    fun s₁ s₂ hne y h₁ h₂ => by
      simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
      obtain ⟨_, _, _, _, rfl⟩ := h₁; obtain ⟨_, _, _, _, e⟩ := h₂
      exact hne (congrArg (fun z : RVert => z.2.1) e).symm
  have hnd3 := nodup_range_flatMap a
    (fun i _ => nodup_range_flatMap c
      (fun r₁ _ => nodup_range_flatMap c
        (fun r₂ _ => hmap (b + c - 2) (fun h => (3, (i, (r₁, (r₂, h)))))
          fun _ _ h => by simpa using h)
        fun a₁ a₂ hne y h₁ h₂ => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁; obtain ⟨_, _, e⟩ := List.mem_map.mp h₂
          exact hne (congrArg (fun z : RVert => z.2.2.2.1) e).symm)
      fun a₁ a₂ hne y h₁ h₂ => by
        simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
        obtain ⟨_, _, _, _, rfl⟩ := h₁; obtain ⟨_, _, _, _, e⟩ := h₂
        exact hne (congrArg (fun z : RVert => z.2.2.1) e).symm)
    fun a₁ a₂ hne y h₁ h₂ => by
      simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h₁; obtain ⟨_, _, _, _, _, _, e⟩ := h₂
      exact hne (congrArg (fun z : RVert => z.2.1) e).symm
  have hnd4 := nodup_range_flatMap c
    (fun k _ => nodup_range_flatMap 3
      (fun p _ => nodup_range_flatMap 3
        (fun q _ => hmap (b + c - 2) (fun h => (4, (k, (p, (q, h)))))
          fun _ _ h => by simpa using h)
        fun a₁ a₂ hne y h₁ h₂ => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁; obtain ⟨_, _, e⟩ := List.mem_map.mp h₂
          exact hne (congrArg (fun z : RVert => z.2.2.2.1) e).symm)
      fun a₁ a₂ hne y h₁ h₂ => by
        simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
        obtain ⟨_, _, _, _, rfl⟩ := h₁; obtain ⟨_, _, _, _, e⟩ := h₂
        exact hne (congrArg (fun z : RVert => z.2.2.1) e).symm)
    fun a₁ a₂ hne y h₁ h₂ => by
      simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h₁; obtain ⟨_, _, _, _, _, _, e⟩ := h₂
      exact hne (congrArg (fun z : RVert => z.2.1) e).symm
  have hnd5 := nodup_range_flatMap c
    (fun k _ => hmap (b + c - 1 - xGoodCount m a k) (fun h => (5, (k, (h, (0, 0)))))
      fun _ _ h => by simpa using h)
    fun k₁ k₂ hne y h₁ h₂ => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁; obtain ⟨_, _, e⟩ := List.mem_map.mp h₂
      exact hne (congrArg (fun z : RVert => z.2.1) e).symm
  have htd : ∀ {l₁ l₂ : List RVert} (T : ℕ),
      (∀ u ∈ l₁, u.1 < T) → (∀ v ∈ l₂, v.1 = T) → ∀ u ∈ l₁, ∀ v ∈ l₂, u ≠ v :=
    fun _ h₁ h₂ u hu v hv e => by have := h₁ u hu; have := h₂ v hv; rw [e] at *; omega
  have hlt_app : ∀ {l₁ l₂ : List RVert} {T : ℕ},
      (∀ u ∈ l₁, u.1 < T) → (∀ v ∈ l₂, v.1 = T) → ∀ u ∈ l₁ ++ l₂, u.1 < T + 1 :=
    fun h₁ h₂ u h => (List.mem_append.mp h).elim
      (fun h => Nat.lt_succ_of_lt (h₁ u h)) fun h => by rw [h₂ u h]; exact Nat.lt_succ_self _
  have hlt1 : ∀ u ∈ (List.range 2).flatMap fun s => (List.range a).flatMap fun i =>
      (List.range c).map fun r => ((0, (s, (i, (r, 0)))) : RVert), u.1 < 1 := fun u hu => by
    simp only [List.mem_flatMap, List.mem_map] at hu; obtain ⟨_, _, _, _, _, _, rfl⟩ := hu; omega
  have ht1 : ∀ u ∈ (List.range 2).flatMap fun s =>
      (List.range b).map fun j => ((1, (s, (j, (0, 0)))) : RVert), u.1 = 1 := fun u hu => by
    simp only [List.mem_flatMap, List.mem_map] at hu; obtain ⟨_, _, _, _, rfl⟩ := hu; rfl
  have ht2 : ∀ u ∈ (List.range 2).flatMap fun s => (List.range c).flatMap fun k =>
      (List.range 3).map fun p => ((2, (s, (k, (p, 0)))) : RVert), u.1 = 2 := fun u hu => by
    simp only [List.mem_flatMap, List.mem_map] at hu; obtain ⟨_, _, _, _, _, _, rfl⟩ := hu; rfl
  have ht3 : ∀ u ∈ (List.range a).flatMap fun i => (List.range c).flatMap fun r₁ =>
      (List.range c).flatMap fun r₂ =>
        (List.range (b + c - 2)).map fun h => ((3, (i, (r₁, (r₂, h)))) : RVert), u.1 = 3 :=
    fun u hu => by
      simp only [List.mem_flatMap, List.mem_map] at hu
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hu; rfl
  have ht4 : ∀ u ∈ (List.range c).flatMap fun k => (List.range 3).flatMap fun p =>
      (List.range 3).flatMap fun q =>
        (List.range (b + c - 2)).map fun h => ((4, (k, (p, (q, h)))) : RVert), u.1 = 4 :=
    fun u hu => by
      simp only [List.mem_flatMap, List.mem_map] at hu
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hu; rfl
  have ht5 : ∀ u ∈ (List.range c).flatMap fun k =>
      (List.range (b + c - 1 - xGoodCount m a k)).map fun h =>
        ((5, (k, (h, (0, 0)))) : RVert), u.1 = 5 := fun u hu => by
    simp only [List.mem_flatMap, List.mem_map] at hu; obtain ⟨_, _, _, _, rfl⟩ := hu; rfl
  have hlt2 := hlt_app hlt1 ht1
  have hlt3 := hlt_app hlt2 ht2
  have hlt4 := hlt_app hlt3 ht3
  have hlt5 := hlt_app hlt4 ht4
  exact List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd0, hnd1, htd 1 hlt1 ht1⟩,
      hnd2, htd 2 hlt2 ht2⟩, hnd3, htd 3 hlt3 ht3⟩, hnd4, htd 4 hlt4 ht4⟩, hnd5, htd 5 hlt5 ht5⟩


/-! ### 4. Combinatorial lemmas for Rutenburg's reduction -/

/-- Padding an unused inner variable (`b = max x.numInner 1`) preserves semantic truth of `x`. -/
theorem holds_iff_padded {x : Sigma2ThreeCNF} (hst : x.IsStrictThreeCNF) :
    x.Holds ↔ ∃ ν : Fin x.numExist → Bool, ¬ ∃ μ : Fin (max x.numInner 1) → Bool,
      x.matrix.eval (sigma2Assign ν μ) = true := by
  rcases x with ⟨a, b₀, m⟩
  rcases Nat.eq_zero_or_pos b₀ with rfl | hpos
  · refine exists_congr fun ν => not_congr ?_
    have heq : ∀ (b' : ℕ) (μ : Fin b' → Bool),
        m.eval (sigma2Assign ν μ) = m.eval (fun i => if h : i < a then ν ⟨i, h⟩ else false) :=
      fun b' μ => CNF.eval_congr fun v hv => by
        obtain ⟨l, hlf, rfl⟩ := List.mem_map.mp hv
        obtain ⟨cl, hcl, hl⟩ := List.mem_flatten.mp hlf
        have hlt : l.1 < a := by have := (hst cl hcl).2.2 l hl; dsimp only at this; omega
        rw [sigma2Assign_of_lt _ _ ⟨_, hlt⟩, dite_eq_left_of_eq_true (eq_true hlt)]
    exact ⟨fun ⟨μ, h⟩ => ⟨fun _ => false, (heq 1 _).trans ((heq 0 μ).symm.trans h)⟩,
      fun ⟨μ, h⟩ => ⟨Fin.elim0, (heq 0 _).trans ((heq 1 μ).symm.trans h)⟩⟩
  · dsimp only; rw [Nat.max_eq_left hpos]; rfl

/-- Evaluating a strict 3-CNF matrix reduces to checking the 3 indexed literals of each clause. -/
theorem strict_eval_eq_true_iff {x : Sigma2ThreeCNF} (hst : x.IsStrictThreeCNF)
    (σ : ℕ → Bool) :
    x.matrix.eval σ = true ↔ ∀ k : Fin x.matrix.length,
      ∃ p : Fin 3, σ (litAt x.matrix k.1 p.1).1 = (litAt x.matrix k.1 p.1).2 := by
  simp only [CNF.eval, List.all_eq_true, Clause.eval, List.any_eq_true, Literal.eval,
    beq_iff_eq]
  constructor
  · intro hall k
    have hcl := List.getElem_mem k.2
    obtain ⟨l, hl, hev⟩ := hall x.matrix[k.1] hcl
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hl
    have hp3 : p < 3 := (hst x.matrix[k.1] hcl).1 ▸ hp
    refine ⟨⟨p, hp3⟩, ?_⟩
    simp only [litAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some,
      List.getElem?_eq_getElem hp, hev]
  · intro hall cl hcl
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcl
    obtain ⟨p, hev⟩ := hall ⟨k, hk⟩
    have hp : p.1 < x.matrix[k].length := by rw [(hst x.matrix[k] hcl).1]; exact p.2
    refine ⟨x.matrix[k][p.1], List.getElem_mem hp, ?_⟩
    simpa only [litAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      List.getElem?_eq_getElem hp] using hev

/-- Exact bipartite-plus-edge-clique hitting-set bound for `K_{d, d}` (`d ≥ 2`): hitting every
triple `{L p} ∪ {R q} ∪ E p q` costs at least `d` vertices, with equality only when `X` equals the
entire left part `L` or the entire right part `R`. -/
private theorem bipartite_edge_cover {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (L R : Fin d → V) (E : Fin d → Fin d → Finset V) (X : Finset V)
    (hL : Function.Injective L) (hR : Function.Injective R)
    (hLR : ∀ p q, L p ≠ R q)
    (hLE : ∀ p q₁ q₂, L p ∉ E q₁ q₂) (hRE : ∀ p q₁ q₂, R p ∉ E q₁ q₂)
    (hEE : ∀ p₁ q₁ p₂ q₂, (p₁, q₁) ≠ (p₂, q₂) → Disjoint (E p₁ q₁) (E p₂ q₂))
    (hhit : ∀ p q : Fin d, L p ∈ X ∨ R q ∈ X ∨ (X ∩ E p q).Nonempty) :
    let full := Finset.univ.image L ∪ Finset.univ.image R ∪
      Finset.univ.biUnion fun pq : Fin d × Fin d => E pq.1 pq.2
    d ≤ (X ∩ full).card ∧
      ((X ∩ full).card = d →
        X ∩ full = Finset.univ.image L ∨ X ∩ full = Finset.univ.image R) := by
  intro full
  let sL := Finset.univ.image L
  let sR := Finset.univ.image R
  let sE := Finset.univ.biUnion fun pq : Fin d × Fin d => E pq.1 pq.2
  have hdLR : Disjoint sL sR := Finset.disjoint_left.mpr fun x hxL hxR => by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxL
    obtain ⟨q, _, he⟩ := Finset.mem_image.mp hxR
    exact hLR p q he.symm
  have hdLRE : Disjoint (sL ∪ sR) sE := Finset.disjoint_left.mpr fun x hLRx hEx => by
    obtain ⟨pq, _, hxpq⟩ := Finset.mem_biUnion.mp hEx
    rcases Finset.mem_union.mp hLRx with hxL | hxR
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxL; exact hLE p pq.1 pq.2 hxpq
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hxR; exact hRE q pq.1 pq.2 hxpq
  have hsplit : (X ∩ full).card = (X ∩ sL).card + (X ∩ sR).card + (X ∩ sE).card := by
    change (X ∩ ((sL ∪ sR) ∪ sE)).card = _
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
        (hdLRE.mono Finset.inter_subset_right Finset.inter_subset_right),
      Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
        (hdLR.mono Finset.inter_subset_right Finset.inter_subset_right)]
  let uL := Finset.univ.filter fun p : Fin d => L p ∉ X
  let uR := Finset.univ.filter fun q : Fin d => R q ∉ X
  have hcL : (X ∩ sL).card + uL.card = d := by
    have h1 : (X ∩ sL).card = (Finset.univ.filter fun p : Fin d => L p ∈ X).card := by
      rw [show X ∩ sL = (Finset.univ.filter fun p : Fin d => L p ∈ X).image L by
        ext x; simp only [sL, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨hx, p, hp⟩ => ⟨p, hp ▸ hx, hp⟩, fun ⟨p, hx, hp⟩ => ⟨hp ▸ hx, p, hp⟩⟩,
        Finset.card_image_of_injective _ hL]
    rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hcR : (X ∩ sR).card + uR.card = d := by
    have h1 : (X ∩ sR).card = (Finset.univ.filter fun q : Fin d => R q ∈ X).card := by
      rw [show X ∩ sR = (Finset.univ.filter fun q : Fin d => R q ∈ X).image R by
        ext x; simp only [sR, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨hx, q, hq⟩ => ⟨q, hq ▸ hx, hq⟩, fun ⟨q, hx, hq⟩ => ⟨hq ▸ hx, q, hq⟩⟩,
        Finset.card_image_of_injective _ hR]
    rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hcE : uL.card * uR.card ≤ (X ∩ sE).card := by
    rw [← Finset.card_product]
    have hsub : ((uL ×ˢ uR).biUnion fun pq => X ∩ E pq.1 pq.2) ⊆ X ∩ sE := fun x hx => by
      obtain ⟨pq, _, hxpq⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxpq).1,
        Finset.mem_biUnion.mpr ⟨pq, Finset.mem_univ pq, (Finset.mem_inter.mp hxpq).2⟩⟩
    have hcard_bi : ((uL ×ˢ uR).biUnion fun pq => X ∩ E pq.1 pq.2).card =
        ∑ pq ∈ uL ×ˢ uR, (X ∩ E pq.1 pq.2).card :=
      Finset.card_biUnion fun pq₁ _ pq₂ _ hne =>
        (hEE pq₁.1 pq₁.2 pq₂.1 pq₂.2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hge1 : (uL ×ˢ uR).card ≤ ∑ pq ∈ uL ×ˢ uR, (X ∩ E pq.1 pq.2).card := by
      have : ∀ pq ∈ uL ×ˢ uR, 1 ≤ (X ∩ E pq.1 pq.2).card := fun pq hpq => by
        obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
        have hne := ((hhit pq.1 pq.2).resolve_left (Finset.mem_filter.mp hp).2).resolve_left
          (Finset.mem_filter.mp hq).2
        exact Finset.card_pos.mpr hne
      simpa using Finset.sum_le_sum this
    exact (hge1.trans_eq hcard_bi.symm).trans (Finset.card_le_card hsub)
  have hmul : 1 ≤ uL.card → 1 ≤ uR.card → d + 1 ≤ (X ∩ full).card := fun h1 h2 => by
    have hp : (uL.card - 1) * (uR.card - 1) + uL.card + uR.card = uL.card * uR.card + 1 := by
      rcases ha0 : uL.card with _ | a <;> rcases hb0 : uR.card with _ | b
      · omega
      · omega
      · omega
      · simp [Nat.add_mul, Nat.mul_add]; ring
    omega
  refine ⟨?_, fun heq => ?_⟩
  · by_cases h1 : uL.card = 0
    · omega
    · by_cases h2 : uR.card = 0
      · omega
      · have := hmul (by omega) (by omega); omega
  · by_cases h1 : uL.card = 0
    · left
      have hsL_sub : sL ⊆ X ∩ full := fun x hx => by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
        have hpX : L p ∈ X := by
          by_contra hn
          have : p ∈ uL := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hn⟩
          rw [Finset.card_eq_zero.mp h1] at this; exact Finset.notMem_empty p this
        exact Finset.mem_inter.mpr ⟨hpX, Finset.mem_union_left _ (Finset.mem_union_left _ hx)⟩
      exact (Finset.eq_of_subset_of_card_le hsL_sub (by
        rw [heq, Finset.card_image_of_injective _ hL, Finset.card_univ, Fintype.card_fin])).symm
    · by_cases h2 : uR.card = 0
      · right
        have hsR_sub : sR ⊆ X ∩ full := fun x hx => by
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
          have hqX : R q ∈ X := by
            by_contra hn
            have : q ∈ uR := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hn⟩
            rw [Finset.card_eq_zero.mp h2] at this; exact Finset.notMem_empty q this
          exact Finset.mem_inter.mpr ⟨hqX, Finset.mem_union_left _ (Finset.mem_union_right _ hx)⟩
        exact (Finset.eq_of_subset_of_card_le hsR_sub (by
          rw [heq, Finset.card_image_of_injective _ hR, Finset.card_univ, Fintype.card_fin])).symm
      · have := hmul (by omega) (by omega); omega

/-- Membership specification for a Rutenburg vertex list on `(m, a, b, c)`. -/
@[expose, nolint defsWithUnderscore]
def IsRutVertList (m : CNF ℕ) (a b c : ℕ) (rvs : List RVert) : Prop :=
  rvs.Nodup ∧ ∀ u : RVert, u ∈ rvs ↔
    (∃ sgn < 2, ∃ i < a, ∃ r < c, u = (0, (sgn, (i, (r, 0))))) ∨
    (∃ sgn < 2, ∃ j < b, u = (1, (sgn, (j, (0, 0))))) ∨
    (∃ kd < 2, ∃ k < c, ∃ p < 3, u = (2, (kd, (k, (p, 0))))) ∨
    (∃ i < a, ∃ r₁ < c, ∃ r₂ < c, ∃ h < b + c - 2, u = (3, (i, (r₁, (r₂, h))))) ∨
    (∃ k < c, ∃ p < 3, ∃ q < 3, ∃ h < b + c - 2, u = (4, (k, (p, (q, h))))) ∨
    (∃ k < c, ∃ h < b + c - 1 - xGoodCount m a k, u = (5, (k, (h, (0, 0)))))

/-- The vertex list `rutVerts m a b c` is duplicate-free and satisfies `IsRutVertList`. -/
theorem isRutVertList_rutVerts (m : CNF ℕ) (a b c : ℕ) :
    IsRutVertList m a b c (rutVerts m a b c) :=
  ⟨nodup_rutVerts m a b c, fun _ => mem_rutVerts_iff⟩

/-- Cardinality of `Q_{C_k}` (and of `Q_{C_k}` without `X`-good vertices) in `rvs`. -/
theorem card_inQClique {x : Sigma2ThreeCNF} (hst : x.IsStrictThreeCNF)
    (hc : 6 < x.matrix.length) {b : ℕ} (hb : 1 ≤ b) {rvs : List RVert}
    (hrvs : IsRutVertList x.matrix x.numExist b x.matrix.length rvs) (k : Fin x.matrix.length) :
    let a := x.numExist
    let t := b + x.matrix.length
    let gk := xGoodCount x.matrix a k.1
    let Qk : Finset (Fin rvs.length) := Finset.univ.filter fun u =>
      inQClique x.matrix a k.1 rvs[u.1] = true
    let Xg : Finset (Fin rvs.length) := Finset.univ.filter fun u =>
      rvs[u.1].1 = 2 ∧ rvs[u.1].2.1 = 0 ∧ rvs[u.1].2.2.1 = k.1 ∧
        isXGood x.matrix a k.1 rvs[u.1].2.2.2.1 = true
    let Xv : Finset (Fin rvs.length) := Finset.univ.filter fun u =>
      rvs[u.1].1 = 0 ∧ rvs[u.1].2.2.2.1 = k.1 ∧
        clauseHasLit x.matrix k.1 rvs[u.1].2.2.1 (decide (rvs[u.1].2.1 = 1)) = true
    let Qa : Finset (Fin rvs.length) := Finset.univ.filter fun u =>
      rvs[u.1].1 = 5 ∧ rvs[u.1].2.1 = k.1
    Qk = Qa ∪ Xg ∪ Xv ∧ Qa.card = t - 1 - gk ∧ Xg.card = gk ∧ Xv.card = gk ∧
      Qk.card = t - 1 + gk ∧ (Qk \ Xg).card = t - 1 := by
  intro a t gk Qk Xg Xv Qa
  obtain ⟨hnd, hmem_iff⟩ := hrvs
  let posOf : ∀ p, p ∈ rvs → Fin rvs.length := fun p hp =>
    ⟨rvs.idxOf p, List.idxOf_lt_length_of_mem hp⟩
  have hpos_val : ∀ p (hp : p ∈ rvs), rvs[(posOf p hp).1] = p := fun p hp =>
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hp)
  have hcl := List.getElem_mem k.2
  obtain ⟨hcl_len, hcl_nd, hcl_lt⟩ := hst x.matrix[k.1] hcl
  have hlit_eq : ∀ p : Fin 3,
      litAt x.matrix k.1 p.1 = x.matrix[k.1][p.1]'(by rw [hcl_len]; exact p.2) :=
    fun p => by
      have hp : p.1 < x.matrix[k.1].length := by rw [hcl_len]; exact p.2
      simp only [litAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some,
        List.getElem?_eq_getElem hp]
  have hlit_inj : ∀ p₁ p₂ : Fin 3,
      (litAt x.matrix k.1 p₁.1).1 = (litAt x.matrix k.1 p₂.1).1 → p₁ = p₂ := fun p₁ p₂ he => by
    rw [hlit_eq, hlit_eq] at he
    have hm : (x.matrix[k.1].map Prod.fst)[p₁.1]'(by simp [hcl_len]) =
        (x.matrix[k.1].map Prod.fst)[p₂.1]'(by simp [hcl_len]) := by simpa using he
    exact Fin.ext ((List.Nodup.getElem_inj_iff hcl_nd).mp hm)
  have hunion : Qk = Qa ∪ Xg ∪ Xv := by
    ext u
    simp only [Qk, Qa, Xg, Xv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      inQClique, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  have hd12 : Disjoint Qa Xg := Finset.disjoint_left.mpr fun u h1 h2 => by
    have e1 := (Finset.mem_filter.mp h1).2.1; have e2 := (Finset.mem_filter.mp h2).2.1; omega
  have hd123 : Disjoint (Qa ∪ Xg) Xv := Finset.disjoint_left.mpr fun u h12 h3 => by
    have e3 := (Finset.mem_filter.mp h3).2.1
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have e1 := (Finset.mem_filter.mp h1).2.1; omega
    · have e2 := (Finset.mem_filter.mp h2).2.1; omega
  have hQa_card : Qa.card = t - 1 - gk := by
    rw [← Finset.card_range (t - 1 - gk)]
    refine Finset.card_bij (fun u _ => rvs[u.1].2.2.1) (fun u hu => ?_)
      (fun u₁ h₁ u₂ h₂ he => ?_) fun h hh => ?_
    · obtain ⟨ht5, hk5⟩ := (Finset.mem_filter.mp hu).2
      rcases (hmem_iff _).mp (List.getElem_mem u.2) with
        ⟨_, _, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, _, _, he⟩ |
        ⟨_, _, _, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, he⟩ | ⟨k', _, h', hh', he⟩
      all_goals rw [he] at ht5; cases ht5
      rw [he] at hk5 ⊢; dsimp only at hk5 ⊢; subst hk5
      exact Finset.mem_range.mpr hh'
    · obtain ⟨ht₁, hk₁⟩ := (Finset.mem_filter.mp h₁).2
      obtain ⟨ht₂, hk₂⟩ := (Finset.mem_filter.mp h₂).2
      have hform : ∀ v : Fin rvs.length, rvs[v.1].1 = 5 →
          rvs[v.1] = (5, (rvs[v.1].2.1, (rvs[v.1].2.2.1, (0, 0)))) := fun v hv => by
        rcases (hmem_iff _).mp (List.getElem_mem v.2) with
          ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
          ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
        · rw [e] at hv; cases hv
        · rw [e] at hv; cases hv
        · rw [e] at hv; cases hv
        · rw [e] at hv; cases hv
        · rw [e] at hv; cases hv
        · rw [e]
      refine Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp
        ((hform u₁ ht₁).trans (by rw [hform u₂ ht₂, hk₁, hk₂, he])))
    · have hm : ((5, (k.1, (h, (0, 0)))) : RVert) ∈ rvs :=
        (hmem_iff _).mpr (.inr (.inr (.inr (.inr (.inr
          ⟨k.1, k.2, h, Finset.mem_range.mp hh, rfl⟩)))))
      refine ⟨posOf _ hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
        simp [hpos_val _ hm]
  let Pset : Finset (Fin 3) := Finset.univ.filter fun p => isXGood x.matrix a k.1 p.1 = true
  have hPcard : Pset.card = gk := (xGoodCount_eq_card x.matrix a k.1).symm
  have hXg_card : Xg.card = gk := by
    have hm2 : ∀ p : Fin 3, ((2, (0, (k.1, (p.1, 0)))) : RVert) ∈ rvs := fun p =>
      (hmem_iff _).mpr (.inr (.inr (.inl ⟨0, by omega, k.1, k.2, p.1, p.2, rfl⟩)))
    rw [← hPcard]; symm
    refine Finset.card_bij (fun p _ => posOf (2, (0, (k.1, (p.1, 0)))) (hm2 p))
      (fun p hp => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hpos_val _ (hm2 p)]; exact ⟨rfl, rfl, rfl, (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ he => by
        have hv : rvs[(posOf _ (hm2 p₁)).1] = rvs[(posOf _ (hm2 p₂)).1] :=
          congrArg (fun z : Fin rvs.length => rvs[z.1]) he
        rw [hpos_val _ (hm2 p₁), hpos_val _ (hm2 p₂)] at hv
        exact Fin.ext (by simpa using hv))
      fun u hu => ?_
    obtain ⟨ht2, hkd, hku, hxg⟩ := (Finset.mem_filter.mp hu).2
    rcases (hmem_iff _).mp (List.getElem_mem u.2) with
      ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨kd, _, k', _, p, hp, e⟩ |
      ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
    all_goals rw [e] at ht2; dsimp only at ht2; try omega
    rw [e] at hkd hku hxg; dsimp only at hkd hku hxg; subst hkd; subst hku
    exact ⟨⟨p, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxg⟩,
      Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp ((hpos_val _ (hm2 ⟨p, hp⟩)).trans e.symm))⟩
  have hXv_card : Xv.card = gk := by
    rw [← hPcard]; symm
    have hmk_mem : ∀ p ∈ Pset,
        ((0, (b2n (litAt x.matrix k.1 p.1).2, ((litAt x.matrix k.1 p.1).1, (k.1, 0)))) : RVert) ∈
          rvs := fun p hp => by
      have hlt : (litAt x.matrix k.1 p.1).1 < a := by
        simpa [isXGood] using (Finset.mem_filter.mp hp).2
      have hsgn : b2n (litAt x.matrix k.1 p.1).2 < 2 := by dsimp [b2n]; split <;> omega
      exact (hmem_iff _).mpr (.inl ⟨_, hsgn, _, hlt, k.1, k.2, rfl⟩)
    refine Finset.card_bij (fun p hp => posOf _ (hmk_mem p hp))
      (fun p hp => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hpos_val _ (hmk_mem p hp)]
        have hb2 : decide (b2n (litAt x.matrix k.1 p.1).2 = 1) = (litAt x.matrix k.1 p.1).2 := by
          cases (litAt x.matrix k.1 p.1).2 <;> rfl
        exact ⟨rfl, rfl, (clauseHasLit_iff _ _ _ _).mpr ⟨p, by dsimp only; rw [hb2]⟩⟩)
      (fun p₁ h₁ p₂ h₂ he => by
        have hv : rvs[(posOf _ (hmk_mem p₁ h₁)).1].2.2.1 =
            rvs[(posOf _ (hmk_mem p₂ h₂)).1].2.2.1 :=
          congrArg (fun z : Fin rvs.length => rvs[z.1].2.2.1) he
        rw [hpos_val _ (hmk_mem p₁ h₁), hpos_val _ (hmk_mem p₂ h₂)] at hv
        exact hlit_inj p₁ p₂ hv)
      fun u hu => ?_
    obtain ⟨ht0, hku, hcl_has⟩ := (Finset.mem_filter.mp hu).2
    rcases (hmem_iff _).mp (List.getElem_mem u.2) with
      ⟨sgn, hsgn, i, hi, r, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
      ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
    all_goals rw [e] at ht0; dsimp only at ht0; try omega
    rw [e] at hku hcl_has; dsimp only at hku hcl_has; subst hku
    obtain ⟨p, hpeq⟩ := (clauseHasLit_iff _ _ _ _).mp hcl_has
    have hpP : p ∈ Pset :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, decide_eq_true (by rw [hpeq]; exact hi)⟩
    have hbs : b2n (decide (sgn = 1)) = sgn := by
      dsimp only [b2n]; by_cases h1 : sgn = 1; · simp [h1]
      · simp [h1]; omega
    have hveq : rvs[(posOf _ (hmk_mem p hpP)).1] = rvs[u.1] := by
      rw [hpos_val _ (hmk_mem p hpP), e, hpeq]; simp [hbs]
    exact ⟨p, hpP, Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hveq)⟩
  have hgk3 : gk ≤ 3 := xGoodCount_le_three x.matrix a k.1
  have hQk_card : Qk.card = t - 1 + gk := by
    rw [hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      hQa_card, hXg_card, hXv_card]
    omega
  have hsdiff : Qk \ Xg = Qa ∪ Xv := by
    ext u
    simp only [hunion, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨(ha | hg) | hv, hng⟩
      · exact .inl ha
      · exact (hng hg).elim
      · exact .inr hv
    · rintro (ha | hv)
      · exact ⟨.inl (.inl ha), Finset.disjoint_left.mp hd12 ha⟩
      · exact ⟨.inr hv, fun hg => Finset.disjoint_right.mp hd123 hv (Finset.mem_union_right _ hg)⟩
  have hsd_card : (Qk \ Xg).card = t - 1 := by
    rw [hsdiff, Finset.card_union_of_disjoint
      (hd123.mono Finset.subset_union_left Finset.Subset.rfl), hQa_card, hXv_card]
    omega
  exact ⟨hunion, hQa_card, hXg_card, hXv_card, hQk_card, hsd_card⟩

private theorem rut_bipartite_cover {d t : ℕ} {rvs : List RVert}
    (hd : 2 ≤ d) (ht : 3 ≤
      t) {RG : _root_.SimpleGraph (Fin rvs.length)} {X : Finset (Fin rvs.length)}
    (hno : ∀ Q : Finset (Fin rvs.length), Disjoint Q X → ¬ RG.IsNClique t Q)
    (tv te sl sr idx : ℕ) (L R : Fin d → Fin rvs.length)
    (EC : Fin d → Fin d → Fin (t - 2) → Fin rvs.length)
    (hslr : sl ≠ sr) (htve : tv ≠ te)
    (hL : ∀ p, rvs[(L p).1] = (tv, (sl, (idx, (p.1, 0)))))
    (hR : ∀ q, rvs[(R q).1] = (tv, (sr, (idx, (q.1, 0)))))
    (hEC : ∀ p q h, rvs[(EC p q h).1] = (te, (idx, (p.1, (q.1, h.1)))))
    (hadj_LR : ∀ p q, RG.Adj (L p) (R q))
    (hadj_EL : ∀ p q h, RG.Adj (EC p q h) (L p))
    (hadj_ER : ∀ p q h, RG.Adj (EC p q h) (R q))
    (hadj_EE : ∀ p q (h₁ h₂ : Fin (t - 2)), h₁ ≠ h₂ → RG.Adj (EC p q h₁) (EC p q h₂)) :
    let full := Finset.univ.image L ∪ Finset.univ.image R ∪
      Finset.univ.biUnion fun pq : Fin d × Fin d => Finset.univ.image (EC pq.1 pq.2)
    d ≤ (X ∩ full).card ∧ ((X ∩ full).card = d →
      X ∩ full = Finset.univ.image L ∨ X ∩ full = Finset.univ.image R) := by
  classical
  let ecS : Fin d → Fin d → Finset (Fin rvs.length) := fun p q => Finset.univ.image (EC p q)
  have hLinj : Function.Injective L := fun p₁ p₂ he => Fin.ext (by
    have := congrArg (fun z : Fin rvs.length => rvs[z.1].2.2.2.1) he; rwa [hL, hL] at this)
  have hRinj : Function.Injective R := fun q₁ q₂ he => Fin.ext (by
    have := congrArg (fun z : Fin rvs.length => rvs[z.1].2.2.2.1) he; rwa [hR, hR] at this)
  have hLR : ∀ p q, L p ≠ R q := fun p q he => hslr (by
    have := congrArg (fun z : Fin rvs.length => rvs[z.1].2.1) he; rwa [hL, hR] at this)
  have hLE : ∀ p q₁ q₂, L p ∉ ecS q₁ q₂ := fun p q₁ q₂ hm => by
    obtain ⟨h, _, he⟩ := Finset.mem_image.mp hm
    have hv := congrArg (fun z : Fin rvs.length => rvs[z.1].1) he
    rw [hEC, hL] at hv; exact htve hv.symm
  have hRE : ∀ q p₁ p₂, R q ∉ ecS p₁ p₂ := fun q p₁ p₂ hm => by
    obtain ⟨h, _, he⟩ := Finset.mem_image.mp hm
    have hv := congrArg (fun z : Fin rvs.length => rvs[z.1].1) he
    rw [hEC, hR] at hv; exact htve hv.symm
  have hEE : ∀ p₁ q₁ p₂ q₂, (p₁, q₁) ≠ (p₂, q₂) → Disjoint (ecS p₁ q₁) (ecS p₂ q₂) :=
    fun p₁ q₁ p₂ q₂ hne => Finset.disjoint_left.mpr fun u h₁ h₂ => by
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨k₂, _, he⟩ := Finset.mem_image.mp h₂
      have hv := congrArg (fun z : Fin rvs.length => rvs[z.1]) he
      rw [hEC, hEC] at hv
      exact hne (Prod.ext (Fin.ext (congrArg (fun w : RVert => w.2.2.1) hv).symm)
        (Fin.ext (congrArg (fun w : RVert => w.2.2.2.1) hv).symm))
  refine bipartite_edge_cover hd L R ecS X hLinj hRinj hLR hLE hRE hEE fun p q => ?_
  by_contra hmiss
  have hm1 : L p ∉ X := fun h => hmiss (.inl h)
  have hm2 : R q ∉ X := fun h => hmiss (.inr (.inl h))
  have hm3 : ∀ h, EC p q h ∉ X := fun h hx => hmiss (.inr (.inr ⟨EC p q h,
    Finset.mem_inter.mpr ⟨hx, Finset.mem_image_of_mem _ (Finset.mem_univ h)⟩⟩))
  let Q := insert (L p) (insert (R q) (ecS p q))
  have hdj : Disjoint Q X := Finset.disjoint_left.mpr fun u hu hx => by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hm1 hx
    · rcases Finset.mem_insert.mp hu' with rfl | hu''
      · exact hm2 hx
      · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hu''; exact hm3 h hx
  have hn2 : L p ∉ insert (R q) (ecS p q) := fun hm =>
    (Finset.mem_insert.mp hm).elim (hLR p q) (hLE p p q)
  have hQc : Q.card = t := by
    rw [Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem (hRE q p q),
      Finset.card_image_of_injective _ fun h₁ h₂ he => Fin.ext (by
        have := congrArg (fun z : Fin rvs.length => rvs[z.1].2.2.2.2) he; rwa [hEC, hEC] at this),
      Finset.card_univ, Fintype.card_fin]
    omega
  refine hno Q hdj ⟨fun u hu v hv huv => ?_, hQc⟩
  rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
  · exact (huv rfl).elim
  · rcases Finset.mem_insert.mp hv' with rfl | hv''
    · exact hadj_LR p q
    · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hv''; exact (hadj_EL p q h).symm
  · rcases Finset.mem_insert.mp hu' with rfl | hu''
    · exact (hadj_LR p q).symm
    · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hu''; exact hadj_EL p q h
  · rcases Finset.mem_insert.mp hu' with rfl | hu'' <;>
      rcases Finset.mem_insert.mp hv' with rfl | hv''
    · exact (huv rfl).elim
    · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hv''; exact (hadj_ER p q h).symm
    · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hu''; exact hadj_ER p q h
    · obtain ⟨h₁, _, rfl⟩ := Finset.mem_image.mp hu''
      obtain ⟨h₂, _, rfl⟩ := Finset.mem_image.mp hv''
      exact hadj_EE p q h₁ h₂ fun e => huv (e ▸ rfl)

private theorem cover_sum_tight {V : Type*} [DecidableEq V] {a c : ℕ}
    (GX : Fin a → Finset V) (GC : Fin c → Finset V) (X : Finset V)
    (LX RX : Fin a → Finset V) (LC RC : Fin c → Finset V)
    (hXcard : X.card ≤ a * c + 3 * c)
    (hdX : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (GX i₁) (GX i₂))
    (hdC : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (GC k₁) (GC k₂))
    (hdXC : ∀ i k, Disjoint (GX i) (GC k))
    (hcX : ∀ i, c ≤ (X ∩ GX i).card ∧ ((X ∩ GX i).card = c → X ∩ GX i = LX i ∨ X ∩ GX i = RX i))
    (hcC : ∀ k, 3 ≤ (X ∩ GC k).card ∧ ((X ∩ GC k).card = 3 → X ∩ GC k = LC k ∨ X ∩ GC k = RC k)) :
    X = (Finset.univ.biUnion fun i => X ∩ GX i) ∪ (Finset.univ.biUnion fun k => X ∩ GC k) ∧
      (∀ i, X ∩ GX i = LX i ∨ X ∩ GX i = RX i) ∧
      (∀ k, X ∩ GC k = LC k ∨ X ∩ GC k = RC k) := by
  let allX := Finset.univ.biUnion fun i => X ∩ GX i
  let allC := Finset.univ.biUnion fun k => X ∩ GC k
  have hd : Disjoint allX allC := Finset.disjoint_left.mpr fun u huX huC => by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp huX
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp huC
    exact Finset.disjoint_left.mp (hdXC i k) (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hk).2
  have hc1 : allX.card = ∑ i, (X ∩ GX i).card := Finset.card_biUnion fun i₁ _ i₂ _ h =>
    (hdX i₁ i₂ h).mono Finset.inter_subset_right Finset.inter_subset_right
  have hc2 : allC.card = ∑ k, (X ∩ GC k).card := Finset.card_biUnion fun k₁ _ k₂ _ h =>
    (hdC k₁ k₂ h).mono Finset.inter_subset_right Finset.inter_subset_right
  have hsub : allX ∪ allC ⊆ X := fun u hu => (Finset.mem_union.mp hu).elim
    (fun h => let ⟨_, _, hi⟩ := Finset.mem_biUnion.mp h; (Finset.mem_inter.mp hi).1)
    fun h => let ⟨_, _, hk⟩ := Finset.mem_biUnion.mp h; (Finset.mem_inter.mp hk).1
  have hsX : a * c ≤ ∑ i, (X ∩ GX i).card := by
    simpa [Finset.sum_const,
      Fintype.card_fin] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hcX i).1
  have hsC : c * 3 ≤ ∑ k, (X ∩ GC k).card := by
    simpa [Finset.sum_const,
      Fintype.card_fin] using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hcC k).1
  have htot : (∑ i, (X ∩ GX i).card) + ∑ k, (X ∩ GC k).card ≤ a * c + 3 * c := by
    rw [← hc1, ← hc2, ← Finset.card_union_of_disjoint hd]
    exact (Finset.card_le_card hsub).trans hXcard
  refine ⟨(Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_union_of_disjoint hd, hc1, hc2]; omega)).symm, fun i => ?_, fun k => ?_⟩
  · refine (hcX i).2 (le_antisymm ?_ (hcX i).1)
    by_contra hgt
    have : a * c < ∑ i', (X ∩ GX i').card := by
      rw [show a * c = ∑ _i' : Fin a, c by simp]
      exact Finset.sum_lt_sum (fun i' _ => (hcX i').1) ⟨i, Finset.mem_univ i, by omega⟩
    omega
  · refine (hcC k).2 (le_antisymm ?_ (hcC k).1)
    by_contra hgt
    have : c * 3 < ∑ k', (X ∩ GC k').card := by
      rw [show c * 3 = ∑ _k' : Fin c, 3 by simp]
      exact Finset.sum_lt_sum (fun k' _ => (hcC k').1) ⟨k, Finset.mem_univ k, by omega⟩
    omega

private theorem rutenburg_fwd_cover {x : Sigma2ThreeCNF} (hc : 6 < x.matrix.length)
    {b : ℕ} (hb : 1 ≤ b) {rvs : List RVert}
    (hrvs : IsRutVertList x.matrix x.numExist b x.matrix.length rvs)
    {X : Finset (Fin rvs.length)} (hXcard : X.card ≤
      x.numExist * x.matrix.length + 3 * x.matrix.length)
    (hno : ∀ Q : Finset (Fin rvs.length), Disjoint Q X →
      ¬ (_root_.SimpleGraph.fromRel
        (fun u v : Fin rvs.length => rutAdj x.matrix x.numExist rvs[u.1] rvs[v.1] = true)).IsNClique
        (b + x.matrix.length) Q) :
    ∃ (ν : Fin x.numExist → Bool) (delGood : Fin x.matrix.length → Bool),
      (∀ (pol : Bool) (i : Fin x.numExist) (r : Fin x.matrix.length) (u : Fin rvs.length),
        rvs[u.1] = (0, (b2n pol, (i.1, (r.1, 0)))) → (u ∈ X ↔ ν i ≠ pol)) ∧
      (∀ (k : Fin x.matrix.length),
        (delGood k = false → ∀ (p : Fin 3) (u : Fin rvs.length),
          rvs[u.1] = (2, (0, (k.1, (p.1, 0)))) → u ∉ X) ∧
        (delGood k = true → ∀ (q : Fin 3) (u : Fin rvs.length),
          rvs[u.1] = (2, (1, (k.1, (q.1, 0)))) → u ∉ X)) ∧
      (∀ u ∈ X, rvs[u.1].1 ≠ 1 ∧ rvs[u.1].1 ≠ 5) := by
  classical
  let a := x.numExist; let c := x.matrix.length; let t := b + c
  let RG : _root_.SimpleGraph (Fin rvs.length) :=
    _root_.SimpleGraph.fromRel fun u v => rutAdj x.matrix a rvs[u.1] rvs[v.1] = true
  have hnd := hrvs.1
  have hmem_iff := hrvs.2
  have hadj : ∀ u v : Fin rvs.length, RG.Adj u v ↔ rutAdj x.matrix a rvs[u.1] rvs[v.1] = true :=
    fun u v => by
      simp only [RG, SimpleGraph.fromRel_adj]
      rw [rutAdj_symm x.matrix a rvs[v.1] rvs[u.1], or_self]
      exact ⟨And.right, fun h => ⟨fun e => Bool.false_ne_true (by rwa [e, rutAdj_irrefl] at h), h⟩⟩
  let posOf : ∀ p, p ∈ rvs → Fin rvs.length := fun p hp =>
    ⟨rvs.idxOf p, List.idxOf_lt_length_of_mem hp⟩
  have hpos_val : ∀ p (hp : p ∈ rvs), rvs[(posOf p hp).1] = p := fun p hp =>
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hp)
  have hpos_eq : ∀ {p₁ p₂} (h₁ : p₁ ∈ rvs) (h₂ : p₂ ∈ rvs), posOf p₁ h₁ = posOf p₂ h₂ → p₁ = p₂ :=
    fun h₁ h₂ he => by
      have := congrArg (fun u : Fin rvs.length => rvs[u.1]) he
      rwa [hpos_val, hpos_val] at this
  have hadj_dir : ∀ {u v : Fin rvs.length}, u ≠ v →
      rutDir x.matrix a rvs[u.1] rvs[v.1] = true → RG.Adj u v := fun hne hd => by
    rw [hadj]; refine Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true fun e => hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp e)),
        Bool.or_eq_true_iff.mpr (.inl hd)⟩
  obtain ⟨xV, hxV_val⟩ : ∃ xV : ℕ → Fin a → Fin c → Fin rvs.length,
      ∀ (sgn : ℕ), sgn < 2 → ∀ (i : Fin a) (r : Fin c),
        rvs[(xV sgn i r).1] = (0, (sgn, (i.1, (r.1, 0)))) :=
    ⟨fun sgn i r => if hs : sgn < 2 then posOf (0, (sgn, (i.1, (r.1, 0))))
        ((hmem_iff _).mpr (.inl ⟨sgn, hs, i.1, i.2, r.1, r.2, rfl⟩))
      else ⟨0, List.length_pos_of_mem
        ((hmem_iff _).mpr (.inr (.inl ⟨0, by omega, 0, hb, rfl⟩)))⟩,
      fun sgn hs _ _ => by simp only [hs, ↓reduceDIte, hpos_val]⟩
  obtain ⟨cV, hcV_val⟩ : ∃ cV : ℕ → Fin c → Fin 3 → Fin rvs.length,
      ∀ (kd : ℕ), kd < 2 → ∀ (k : Fin c) (p : Fin 3),
        rvs[(cV kd k p).1] = (2, (kd, (k.1, (p.1, 0)))) :=
    ⟨fun kd k p => if hs : kd < 2 then posOf (2, (kd, (k.1, (p.1, 0))))
        ((hmem_iff _).mpr (.inr (.inr (.inl ⟨kd, hs, k.1, k.2, p.1, p.2, rfl⟩))))
      else ⟨0, List.length_pos_of_mem ((hmem_iff _).mpr (.inr (.inl ⟨0, by omega, 0, hb, rfl⟩)))⟩,
      fun kd hs _ _ => by simp only [hs, ↓reduceDIte, hpos_val]⟩
  obtain ⟨mkXEC, hmkXEC⟩ : ∃ mkXEC : Fin a → Fin c → Fin c → Fin (t - 2) → Fin rvs.length,
      ∀ i r₁ r₂ h, rvs[(mkXEC i r₁ r₂ h).1] = (3, (i.1, (r₁.1, (r₂.1, h.1)))) :=
    ⟨fun i r₁ r₂ h => posOf (3, (i.1, (r₁.1, (r₂.1, h.1))))
      ((hmem_iff _).mpr (.inr (.inr (.inr (.inl ⟨i.1, i.2, r₁.1, r₁.2, r₂.1, r₂.2,
        h.1, h.2, rfl⟩))))), fun _ _ _ _ => List.getElem_idxOf _⟩
  let xEC : Fin a → Fin c → Fin c → Finset (Fin rvs.length) := fun i r₁ r₂ =>
    (Finset.univ : Finset (Fin (t - 2))).image (mkXEC i r₁ r₂)
  obtain ⟨mkCEC, hmkCEC⟩ : ∃ mkCEC : Fin c → Fin 3 → Fin 3 → Fin (t - 2) → Fin rvs.length,
      ∀ k p q h, rvs[(mkCEC k p q h).1] = (4, (k.1, (p.1, (q.1, h.1)))) :=
    ⟨fun k p q h => posOf (4, (k.1, (p.1, (q.1, h.1))))
      ((hmem_iff _).mpr (.inr (.inr (.inr (.inr (.inl ⟨k.1, k.2, p.1, p.2, q.1, q.2,
        h.1, h.2, rfl⟩)))))), fun _ _ _ _ => List.getElem_idxOf _⟩
  let cEC : Fin c → Fin 3 → Fin 3 → Finset (Fin rvs.length) := fun k p q =>
    (Finset.univ : Finset (Fin (t - 2))).image (mkCEC k p q)
  have hadj_mk : ∀ {u v : Fin rvs.length}, rvs[u.1] ≠ rvs[v.1] →
      rutDir x.matrix a rvs[u.1] rvs[v.1] = true → RG.Adj u v := fun hne hd =>
    hadj_dir (fun e => hne (e ▸ rfl)) hd
  have hcovX := fun i : Fin a => rut_bipartite_cover (by omega) (by omega) hno
    0 3 1 0 i.1 (xV 1 i) (xV 0 i) (mkXEC i) Nat.one_ne_zero (by omega)
    (hxV_val 1 (by omega) i) (hxV_val 0 (by omega) i) (hmkXEC i)
    (fun r₁ r₂ => hadj_mk (by rw [hxV_val 1 (by omega), hxV_val 0 (by omega)]; intro e; simp at e)
      (by rw [hxV_val 1 (by omega), hxV_val 0 (by omega)]; dsimp only [rutDir]; simp))
    (fun r₁ r₂ h => hadj_mk (by rw [hmkXEC, hxV_val 1 (by omega)]; intro e; simp at e)
      (by rw [hmkXEC, hxV_val 1 (by omega)]; dsimp only [rutDir]; simp))
    (fun r₁ r₂ h => hadj_mk (by rw [hmkXEC, hxV_val 0 (by omega)]; intro e; simp at e)
      (by rw [hmkXEC, hxV_val 0 (by omega)]; dsimp only [rutDir]; simp))
    (fun r₁ r₂ h₁ h₂ hne => hadj_mk
      (by rw [hmkXEC, hmkXEC]; intro e; exact hne (Fin.ext (by simpa using e)))
      (by rw [hmkXEC, hmkXEC]; dsimp only [rutDir]; simp))
  have hcovC := fun k : Fin c => rut_bipartite_cover (by omega) (by omega) hno
    2 4 0 1 k.1 (cV 0 k) (cV 1 k) (mkCEC k) Nat.zero_ne_one (by omega)
    (hcV_val 0 (by omega) k) (hcV_val 1 (by omega) k) (hmkCEC k)
    (fun p q => hadj_mk (by rw [hcV_val 0 (by omega), hcV_val 1 (by omega)]; intro e; simp at e)
      (by rw [hcV_val 0 (by omega), hcV_val 1 (by omega)]; dsimp only [rutDir]; simp))
    (fun p q h => hadj_mk (by rw [hmkCEC, hcV_val 0 (by omega)]; intro e; simp at e)
      (by rw [hmkCEC, hcV_val 0 (by omega)]; dsimp only [rutDir]; simp))
    (fun p q h => hadj_mk (by rw [hmkCEC, hcV_val 1 (by omega)]; intro e; simp at e)
      (by rw [hmkCEC, hcV_val 1 (by omega)]; dsimp only [rutDir]; simp))
    (fun p q h₁ h₂ hne => hadj_mk
      (by rw [hmkCEC, hmkCEC]; intro e; exact hne (Fin.ext (by simpa using e)))
      (by rw [hmkCEC, hmkCEC]; dsimp only [rutDir]; simp))
  let GX : Fin a → Finset (Fin rvs.length) := fun i =>
    Finset.univ.image (xV 1 i) ∪ Finset.univ.image (xV 0 i) ∪
      Finset.univ.biUnion fun pq : Fin c × Fin c => xEC i pq.1 pq.2
  let GC : Fin c → Finset (Fin rvs.length) := fun k =>
    Finset.univ.image (cV 0 k) ∪ Finset.univ.image (cV 1 k) ∪
      Finset.univ.biUnion fun pq : Fin 3 × Fin 3 => cEC k pq.1 pq.2
  have hGX_tag : ∀ i u, u ∈ GX i →
      (rvs[u.1].1 = 0 ∧ rvs[u.1].2.2.1 = i.1) ∨ (rvs[u.1].1 = 3 ∧ rvs[u.1].2.1 = i.1) := by
    intro i u hu
    rcases Finset.mem_union.mp hu with hLR | hE
    · rcases Finset.mem_union.mp hLR with hL | hR
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hL
        exact .inl ⟨by rw [hxV_val 1 (by omega)], by rw [hxV_val 1 (by omega)]⟩
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hR
        exact .inl ⟨by rw [hxV_val 0 (by omega)], by rw [hxV_val 0 (by omega)]⟩
    · obtain ⟨pq, _, h⟩ := Finset.mem_biUnion.mp hE
      obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp h
      exact .inr ⟨by rw [hmkXEC], by rw [hmkXEC]⟩
  have hGC_tag : ∀ k u, u ∈ GC k →
      (rvs[u.1].1 = 2 ∧ rvs[u.1].2.2.1 = k.1) ∨ (rvs[u.1].1 = 4 ∧ rvs[u.1].2.1 = k.1) := by
    intro k u hu
    rcases Finset.mem_union.mp hu with hLR | hE
    · rcases Finset.mem_union.mp hLR with hL | hR
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hL
        exact .inl ⟨by rw [hcV_val 0 (by omega)], by rw [hcV_val 0 (by omega)]⟩
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hR
        exact .inl ⟨by rw [hcV_val 1 (by omega)], by rw [hcV_val 1 (by omega)]⟩
    · obtain ⟨pq, _, h⟩ := Finset.mem_biUnion.mp hE
      obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp h
      exact .inr ⟨by rw [hmkCEC], by rw [hmkCEC]⟩
  obtain ⟨hX_eq_union, hGX_eq, hGC_eq⟩ := cover_sum_tight GX GC X
    (fun i => Finset.univ.image (xV 1 i)) (fun i => Finset.univ.image (xV 0 i))
    (fun k => Finset.univ.image (cV 0 k)) (fun k => Finset.univ.image (cV 1 k)) hXcard
    (fun i₁ i₂ hne => Finset.disjoint_left.mpr fun u h₁ h₂ => by
      rcases hGX_tag i₁ u h₁ with ⟨t1, e1⟩ | ⟨t1, e1⟩ <;>
        rcases hGX_tag i₂ u h₂ with ⟨t2, e2⟩ | ⟨t2, e2⟩ <;>
        first | exact hne (Fin.ext (e1.symm.trans e2)) | omega)
    (fun k₁ k₂ hne => Finset.disjoint_left.mpr fun u h₁ h₂ => by
      rcases hGC_tag k₁ u h₁ with ⟨t1, e1⟩ | ⟨t1, e1⟩ <;>
        rcases hGC_tag k₂ u h₂ with ⟨t2, e2⟩ | ⟨t2, e2⟩ <;>
        first | exact hne (Fin.ext (e1.symm.trans e2)) | omega)
    (fun i k => Finset.disjoint_left.mpr fun u h₁ h₂ => by
      rcases hGX_tag i u h₁ with ⟨t1, _⟩ | ⟨t1, _⟩ <;>
        rcases hGC_tag k u h₂ with ⟨t2, _⟩ | ⟨t2, _⟩ <;> omega)
    hcovX hcovC
  -- Read outer assignment ν from X: ν i = true iff all c negative vertices (xV 0 i) are in X
  let ν : Fin a → Bool := fun i => decide (X ∩ GX i = Finset.univ.image (xV 0 i))
  have hxV_in_X_iff : ∀ (pol : Bool) (i : Fin a) (r : Fin c),
      xV (b2n pol) i r ∈ X ↔ ν i ≠ pol := by
    intro pol i r
    have hmemG : xV (b2n pol) i r ∈ GX i := by
      cases pol
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
    have hiff : xV (b2n pol) i r ∈ X ↔ xV (b2n pol) i r ∈ X ∩ GX i :=
      ⟨fun h => Finset.mem_inter.mpr ⟨h, hmemG⟩, fun h => (Finset.mem_inter.mp h).1⟩
    rw [hiff]
    have hne10 : Finset.univ.image (xV 1 i) ≠ Finset.univ.image (xV 0 i) := fun he => by
      have hm : xV 1 i ⟨0, by omega⟩ ∈ Finset.univ.image (xV 0 i) :=
        he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp hm
      have := congrArg (fun u : Fin rvs.length => rvs[u.1].2.1) hr'
      rw [hxV_val 1 (by omega), hxV_val 0 (by omega)] at this; cases this
    rcases hGX_eq i with h1 | h0
    · have hν : ν i = false := decide_eq_false (h1 ▸ hne10)
      rw [h1, hν]
      cases pol
      · simp only [b2n, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, iff_false]
        intro hm; obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp hm
        have := congrArg (fun u : Fin rvs.length => rvs[u.1].2.1) hr'
        rw [hxV_val 1 (by omega), hxV_val 0 (by omega)] at this; cases this
      · simp only [b2n, ↓reduceIte, ne_eq, Bool.false_eq_true, not_false_eq_true, iff_true]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    · have hν : ν i = true := decide_eq_true h0
      rw [h0, hν]
      cases pol
      · simp only [b2n, Bool.false_eq_true, ↓reduceIte, ne_eq, Bool.true_eq_false,
          not_false_eq_true, iff_true]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
      · simp only [b2n, ↓reduceIte, ne_eq, not_true_eq_false, iff_false]
        intro hm; obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp hm
        have := congrArg (fun u : Fin rvs.length => rvs[u.1].2.1) hr'
        rw [hxV_val 1 (by omega), hxV_val 0 (by omega)] at this; cases this
  have hX_no_tag15 : ∀ u ∈ X, rvs[u.1].1 ≠ 1 ∧ rvs[u.1].1 ≠ 5 := fun u hu => by
    rw [hX_eq_union] at hu
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      rcases hGX_tag i u (Finset.mem_inter.mp hi).2 with ⟨ht, _⟩ | ⟨ht, _⟩ <;> omega
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
      rcases hGC_tag k u (Finset.mem_inter.mp hk).2 with ⟨ht, _⟩ | ⟨ht, _⟩ <;> omega
  refine ⟨ν, fun k => decide (X ∩ GC k = Finset.univ.image (cV 0 k)),
    fun pol i r u hu => ?_, fun k => ⟨fun hdg p u hu hm => ?_, fun hdg q u hu hm => ?_⟩,
    hX_no_tag15⟩
  · have hsgn : b2n pol < 2 := by dsimp [b2n]; split <;> omega
    have hueq : u = xV (b2n pol) i r := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp
      (hu.trans (hxV_val (b2n pol) hsgn i r).symm))
    rw [hueq]; exact hxV_in_X_iff pol i r
  · have hbad : X ∩ GC k = Finset.univ.image (cV 1 k) :=
      (hGC_eq k).resolve_left (of_decide_eq_false hdg)
    have hueq : u = cV 0 k p := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp
      (hu.trans (hcV_val 0 (by omega) k p).symm))
    have hmG : cV 0 k p ∈ X ∩ GC k := Finset.mem_inter.mpr ⟨hueq ▸ hm,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp)))⟩
    rw [hbad] at hmG; obtain ⟨q, _, he⟩ := Finset.mem_image.mp hmG
    have := congrArg (fun z : Fin rvs.length => rvs[z.1].2.1) he
    rw [hcV_val 0 (by omega), hcV_val 1 (by omega)] at this; cases this
  · have hgood : X ∩ GC k = Finset.univ.image (cV 0 k) := of_decide_eq_true hdg
    have hueq : u = cV 1 k q := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp
      (hu.trans (hcV_val 1 (by omega) k q).symm))
    have hmG : cV 1 k q ∈ X ∩ GC k := Finset.mem_inter.mpr ⟨hueq ▸ hm,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp)))⟩
    rw [hgood] at hmG; obtain ⟨p, _, he⟩ := Finset.mem_image.mp hmG
    have := congrArg (fun z : Fin rvs.length => rvs[z.1].2.1) he
    rw [hcV_val 0 (by omega), hcV_val 1 (by omega)] at this; cases this

/-- Forward direction of Rutenburg's reduction: a valid `CliqueNodeDeletion` solution on
`rutenburgReduction x` yields a valid `Existential-2-Level-3-CNF` witness `ν` for `x`
(`defensive_domination.tex:669–693`). -/
theorem rutenburg_fwd {x : Sigma2ThreeCNF} (hc : 6 < x.matrix.length)
    (hst : x.IsStrictThreeCNF) {b : ℕ} (hb : 1 ≤ b) (hbi : x.numInner ≤ b)
    {rvs : List RVert} (hrvs : IsRutVertList x.matrix x.numExist b x.matrix.length rvs) :
    let a := x.numExist; let c := x.matrix.length; let t := b + c
    let RG : _root_.SimpleGraph (Fin rvs.length) :=
      _root_.SimpleGraph.fromRel fun u v => rutAdj x.matrix a rvs[u.1] rvs[v.1] = true
    (∃ X : Finset (Fin rvs.length), X.card ≤ a * c + 3 * c ∧
      ∀ Q : Finset (Fin rvs.length), Disjoint Q X → ¬ RG.IsNClique t Q) →
    ∃ ν : Fin a → Bool, ¬ ∃ μ : Fin b → Bool, x.matrix.eval (sigma2Assign ν μ) = true := by
  classical
  rintro a c t RG ⟨X, hXcard, hno⟩
  obtain ⟨ν, delGood, hxV_in_X, hGC_surv, hX_no_tag15⟩ :=
    rutenburg_fwd_cover hc hb hrvs hXcard hno
  have hnd := hrvs.1
  have hmem_iff := hrvs.2
  let posOf : ∀ p, p ∈ rvs → Fin rvs.length := fun p hp =>
    ⟨rvs.idxOf p, List.idxOf_lt_length_of_mem hp⟩
  have hpos_val : ∀ p hp, rvs[(posOf p hp).1] = p := fun _ _ => List.getElem_idxOf _
  have hadj_dir : ∀ {u v : Fin rvs.length}, u ≠ v → rutDir x.matrix a rvs[u.1] rvs[v.1] = true →
      RG.Adj u v := fun {u v} hne hd =>
    ⟨hne, .inl (Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true fun e => hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp e)),
        Bool.or_eq_true_iff.mpr (.inl hd)⟩)⟩
  let xV : ℕ → Fin a → Fin c → Fin rvs.length := fun sgn i r =>
    if hs : sgn < 2 then posOf (0, (sgn, (i.1, (r.1, 0))))
      ((hmem_iff _).mpr (.inl ⟨sgn, hs, i.1, i.2, r.1, r.2, rfl⟩))
    else ⟨0, List.length_pos_of_mem ((hmem_iff _).mpr (.inr (.inl ⟨0, by omega, 0, hb, rfl⟩)))⟩
  have hxV_val : ∀ sgn (hs : sgn < 2) i r, rvs[(xV sgn i r).1] = (0, (sgn, (i.1, (r.1, 0)))) :=
    fun sgn hs _ _ => by simp only [xV, hs, ↓reduceDIte, hpos_val]
  let cV : ℕ → Fin c → Fin 3 → Fin rvs.length := fun kd k p =>
    if hs : kd < 2 then posOf (2, (kd, (k.1, (p.1, 0))))
      ((hmem_iff _).mpr (.inr (.inr (.inl ⟨kd, hs, k.1, k.2, p.1, p.2, rfl⟩))))
    else ⟨0, List.length_pos_of_mem ((hmem_iff _).mpr (.inr (.inl ⟨0, by omega, 0, hb, rfl⟩)))⟩
  have hcV_val : ∀ kd (hs : kd < 2) k p, rvs[(cV kd k p).1] = (2, (kd, (k.1, (p.1, 0)))) :=
    fun kd hs _ _ => by simp only [cV, hs, ↓reduceDIte, hpos_val]
  have hxV_in_X_iff : ∀ (pol : Bool) (i : Fin a) (r : Fin c), xV (b2n pol) i r ∈ X ↔ ν i ≠ pol :=
    fun pol i r => hxV_in_X pol i r _ (hxV_val _ (by dsimp [b2n]; split <;> omega) i r)
  -- If bad k are deleted (good k survive), no X-literal of C_k is satisfied by ν
  have hbad_del_no_Xsat : ∀ (k : Fin c), delGood k = false →
      ∀ (p : Fin 3) (hi : (litAt x.matrix k.1 p.1).1 < a),
        ν ⟨(litAt x.matrix k.1 p.1).1, hi⟩ ≠ (litAt x.matrix k.1 p.1).2 := by
    intro k hbad p hi hsat
    obtain ⟨hQunion, _, _, hXv_card, hQk_card, _⟩ := card_inQClique hst hc hb hrvs k
    set Qk : Finset (Fin rvs.length) := Finset.univ.filter fun u =>
      inQClique x.matrix a k.1 rvs[u.1] = true
    set Xv : Finset (Fin rvs.length) := Finset.univ.filter fun u =>
      rvs[u.1].1 = 0 ∧ rvs[u.1].2.2.2.1 = k.1 ∧
        clauseHasLit x.matrix k.1 rvs[u.1].2.2.1 (decide (rvs[u.1].2.1 = 1)) = true
    have hgood_not_X : ∀ p' : Fin 3, cV 0 k p' ∉ X := fun p' =>
      (hGC_surv k).1 hbad p' _ (hcV_val 0 (by omega) k p')
    have hinter_sub : Qk ∩ X ⊆ Xv := fun u hu => by
      obtain ⟨huQ, huX⟩ := Finset.mem_inter.mp hu
      rw [hQunion] at huQ
      rcases Finset.mem_union.mp huQ with hax | hxv
      · rcases Finset.mem_union.mp hax with hqa | hxg
        · exact ((hX_no_tag15 u huX).2 (Finset.mem_filter.mp hqa).2.1).elim
        · obtain ⟨ht2, hkd, hku, _⟩ := (Finset.mem_filter.mp hxg).2
          rcases (hmem_iff _).mp (List.getElem_mem u.2) with
            ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, p', hp', e⟩ |
            ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
          all_goals rw [e] at ht2; cases ht2
          rw [e] at hkd hku; dsimp only at hkd hku; subst hkd; subst hku
          have hueq : u = cV 0 k ⟨p', hp'⟩ := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp
            (e.trans (hcV_val 0 (by omega) k ⟨p', hp'⟩).symm))
          exact (hgood_not_X ⟨p', hp'⟩ (hueq ▸ huX)).elim
      · exact hxv
    let l := litAt x.matrix k.1 p.1
    let w := xV (b2n l.2) ⟨l.1, hi⟩ k
    have hw_Xv : w ∈ Xv := by
      have hsgn : b2n l.2 < 2 := by dsimp [b2n]; split <;> omega
      have hb2 : decide (b2n l.2 = 1) = l.2 := by cases l.2 <;> rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      rw [hxV_val (b2n l.2) hsgn, hb2]
      exact ⟨rfl, rfl, (clauseHasLit_iff _ _ _ _).mpr ⟨p, rfl⟩⟩
    have hw_not_X : w ∉ X := by rw [hxV_in_X_iff]; exact not_not.mpr hsat
    have hss : Qk ∩ X ⊂ Xv := (Finset.ssubset_iff_of_subset hinter_sub).mpr
      ⟨w, hw_Xv, fun hm => hw_not_X (Finset.mem_inter.mp hm).2⟩
    have hlt_gk : (Qk ∩ X).card < xGoodCount x.matrix a k.1 := hXv_card ▸ Finset.card_lt_card hss
    have hge_t : t ≤ (Qk \ X).card := by
      have hsd := Finset.card_sdiff_add_card_inter Qk X
      have hqc : Qk.card = t - 1 + xGoodCount x.matrix a k.1 := hQk_card
      have hgk := xGoodCount_le_three x.matrix a k.1
      omega
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hge_t
    have hQdisj : Disjoint Q X := Finset.disjoint_left.mpr fun u hu =>
      (Finset.mem_sdiff.mp (hQsub hu)).2
    refine hno Q hQdisj ⟨fun u hu v hv huv => hadj_dir huv ?_, hQcard⟩
    have huQ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hQsub hu)).1).2
    have hvQ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hQsub hv)).1).2
    have hqu := qClauseOf_eq_of_inQClique huQ
    have hqv := qClauseOf_eq_of_inQClique hvQ
    unfold rutDir
    simp [hqu, hqv, huQ, hvQ]
  -- Show no μ : Fin b → Bool satisfies x.matrix under ν
  refine ⟨ν, fun ⟨μ, hev⟩ => ?_⟩
  have hclauses := (strict_eval_eq_true_iff hst (sigma2Assign ν μ)).mp hev
  let yPick : Fin b → Fin rvs.length := fun j =>
    posOf (1, (b2n (μ j), (j.1, (0, 0))))
      ((hmem_iff _).mpr (.inr (.inl ⟨b2n (μ j), by dsimp [b2n]; split <;> omega,
        j.1, j.2, rfl⟩)))
  have hcPick_ex : ∀ k : Fin c, ∃ u : Fin rvs.length, u ∉ X ∧
      ((rvs[u.1] = (2, (1, (k.1, (0, 0))))) ∨
        (∃ p : Fin 3, rvs[u.1] = (2, (0, (k.1, (p.1, 0)))) ∧
          a ≤ (litAt x.matrix k.1 p.1).1 ∧
          ∃ hj : (litAt x.matrix k.1 p.1).1 - a < b,
            μ ⟨(litAt x.matrix k.1 p.1).1 - a, hj⟩ = (litAt x.matrix k.1 p.1).2)) := fun k => by
    cases hdg : delGood k; swap
    · refine ⟨cV 1 k 0, fun hm => ?_, .inl (hcV_val 1 (by omega) k 0)⟩
      exact (hGC_surv k).2 hdg 0 _ (hcV_val 1 (by omega) k 0) hm
    · obtain ⟨p, hpsat⟩ := hclauses k
      by_cases hxa : (litAt x.matrix k.1 p.1).1 < a
      · have hxa' : (litAt x.matrix k.1 p.1).1 < x.numExist := hxa
        rw [sigma2Assign_of_lt ν μ ⟨_, hxa'⟩] at hpsat
        exact (hbad_del_no_Xsat k hdg p hxa hpsat).elim
      · have hcl := List.getElem_mem k.2
        have hlt_ab : (litAt x.matrix k.1 p.1).1 < a + x.numInner := by
          have hp : p.1 < x.matrix[k.1].length := by rw [(hst _ hcl).1]; exact p.2
          have hle : litAt x.matrix k.1 p.1 = x.matrix[k.1][p.1] := by
            simp [litAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2,
              List.getElem?_eq_getElem hp]
          rw [hle]; exact (hst _ hcl).2.2 _ (List.getElem_mem hp)
        have hlt_ab' : (litAt x.matrix k.1 p.1).1 < a + b := by omega
        have hj : (litAt x.matrix k.1 p.1).1 - a < b := by omega
        have hxa' : ¬ (litAt x.matrix k.1 p.1).1 < x.numExist := hxa
        have hlt' : (litAt x.matrix k.1 p.1).1 < x.numExist + b := hlt_ab'
        have he_add : (litAt x.matrix k.1 p.1).1 =
            a + ((litAt x.matrix k.1 p.1).1 - a) := (Nat.add_sub_of_le (not_lt.mp hxa')).symm
        have hjlt : (litAt x.matrix k.1 p.1).1 - a < b := by omega
        have hpsat' : μ ⟨(litAt x.matrix k.1 p.1).1 - a, hjlt⟩ = (litAt x.matrix k.1 p.1).2 := by
          have hs := sigma2Assign_add ν μ ⟨(litAt x.matrix k.1 p.1).1 - a, hjlt⟩
          rw [← he_add, hpsat] at hs; exact hs.symm
        clear hpsat; rename' hpsat' => hpsat
        refine ⟨cV 0 k p, fun hm => ?_, .inr ⟨p, hcV_val 0 (by omega) k p, by omega, hj, hpsat⟩⟩
        exact (hGC_surv k).1 hdg p _ (hcV_val 0 (by omega) k p) hm
  let cPick : Fin c → Fin rvs.length := fun k => Classical.choose (hcPick_ex k)
  have hcPick_sp := fun k => Classical.choose_spec (hcPick_ex k)
  let QY := Finset.univ.image yPick
  let QC := Finset.univ.image cPick
  have hcPick_t2 : ∀ k : Fin c, rvs[(cPick k).1].1 = 2 ∧ rvs[(cPick k).1].2.2.1 = k.1 := fun k => by
    rcases (hcPick_sp k).2 with e | ⟨_, e, _⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩
  have hQcard : (QY ∪ QC).card = t := by
    have hd : Disjoint QY QC := Finset.disjoint_left.mpr fun u huY huC => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huY
      obtain ⟨k, _, he⟩ := Finset.mem_image.mp huC
      have h1 : rvs[(yPick j).1].1 = 1 := by simp [yPick, hpos_val]
      have h2 := congrArg (fun z : Fin rvs.length => rvs[z.1].1) he
      rw [(hcPick_t2 k).1, h1] at h2; omega
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective,
      Finset.card_image_of_injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    · intro k₁ k₂ he
      have h12 := congrArg (fun z : Fin rvs.length => rvs[z.1].2.2.1) he
      rw [(hcPick_t2 k₁).2, (hcPick_t2 k₂).2] at h12; exact Fin.ext h12
    · intro j₁ j₂ he
      have := congrArg (fun u : Fin rvs.length => rvs[u.1].2.2.1) he
      simp only [yPick, hpos_val] at this; exact Fin.ext this
  have hQdisj : Disjoint (QY ∪ QC) X := Finset.disjoint_left.mpr fun u hu huX => by
    rcases Finset.mem_union.mp hu with hY | hC
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hY
      exact (hX_no_tag15 _ huX).1 (by simp [yPick, hpos_val])
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hC
      exact (hcPick_sp k).1 huX
  have hadj_cy : ∀ (k : Fin c) (j : Fin b),
      rutDir x.matrix a rvs[(cPick k).1] rvs[(yPick j).1] = true := fun k j => by
    have hy : rvs[(yPick j).1] = (1, (b2n (μ j), (j.1, (0, 0)))) := List.getElem_idxOf _
    rcases (hcPick_sp k).2 with eu | ⟨p, eu, hge, hj, hμ⟩
    · rw [eu, hy]; simp [rutDir]
    · have hyg : isYGood x.matrix a k.1 p.1 = true := by
        simp [isYGood, isXGood, show ¬ (litAt x.matrix k.1 p.1).1 < a by omega]
      have hmatch : j.1 ≠ (litAt x.matrix k.1 p.1).1 - a ∨
          decide (b2n (μ j) = 1) = (litAt x.matrix k.1 p.1).2 := by
        by_cases he : j.1 = (litAt x.matrix k.1 p.1).1 - a
        · right
          have hj_eq : j = ⟨(litAt x.matrix k.1 p.1).1 - a, hj⟩ := Fin.ext he
          rw [hj_eq, hμ]; cases (litAt x.matrix k.1 p.1).2 <;> rfl
        · exact .inl he
      rw [eu, hy]; unfold rutDir; simp [hyg, hmatch]
  have hby_c : ∀ k : Fin c, isBadOrYGood x.matrix a rvs[(cPick k).1] = true := fun k => by
    rcases (hcPick_sp k).2 with eu | ⟨p, eu, hge, _⟩
    · rw [eu]; rfl
    · rw [eu]; simp [isBadOrYGood, isYGood, isXGood, show ¬ (litAt x.matrix k.1 p.1).1 < a by omega]
  refine hno (QY ∪ QC) hQdisj ⟨fun u hu v hv huv => ⟨huv, .inl ?_⟩, hQcard⟩
  have hne : rvs[u.1] ≠ rvs[v.1] := fun e =>
    huv (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp e))
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hne, ?_⟩
  rcases Finset.mem_union.mp hu with huY | huC <;> rcases Finset.mem_union.mp hv with hvY | hvC
  · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp huY
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hvY
    have hjne : j₁.1 ≠ j₂.1 := fun e => huv (congrArg yPick (Fin.ext e))
    refine Bool.or_eq_true_iff.mpr (.inl ?_)
    simp only [yPick, hpos_val]; unfold rutDir; simp [hjne]
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huY
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hvC
    exact Bool.or_eq_true_iff.mpr (.inr (hadj_cy k j))
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huC
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvY
    exact Bool.or_eq_true_iff.mpr (.inl (hadj_cy k j))
  · obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp huC
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hvC
    have hkne : rvs[(cPick k₁).1].2.2.1 ≠ rvs[(cPick k₂).1].2.2.1 := by
      rw [(hcPick_t2 k₁).2, (hcPick_t2 k₂).2]
      exact fun e => huv (congrArg cPick (Fin.ext e))
    refine Bool.or_eq_true_iff.mpr (.inl ?_)
    unfold rutDir; simp [hby_c k₁, hby_c k₂, hkne]


/-- Characterization of `rutDir` adjacency to a tag-`3` vertex. -/
theorem rutDir_tag3_iff {m : CNF ℕ} {a i r₁ r₂ h : ℕ} {w : RVert}
    (hor : rutDir m a (3, (i, (r₁, (r₂, h)))) w = true ∨
      rutDir m a w (3, (i, (r₁, (r₂, h)))) = true) :
    (w.1 = 3 ∧ w.2.1 = i ∧ w.2.2.1 = r₁ ∧ w.2.2.2.1 = r₂) ∨
      (w.1 = 0 ∧ w.2.2.1 = i ∧
        ((w.2.1 = 1 ∧ w.2.2.2.1 = r₁) ∨ (w.2.1 = 0 ∧ w.2.2.2.1 = r₂))) := by
  have hnq : ∀ k, inQClique m a k (3, (i, (r₁, (r₂, h)))) = false := fun _ => rfl
  have hnb : isBadOrYGood m a (3, (i, (r₁, (r₂, h)))) = false := rfl
  rcases hor with h1 | h2
  · have h1' : (((w.1 = 3 ∧ i = w.2.1) ∧ r₁ = w.2.2.1) ∧ r₂ = w.2.2.2.1) ∨
        (w.1 = 0 ∧ i = w.2.2.1) ∧ ((w.2.1 = 1 ∧ w.2.2.2.1 = r₁) ∨ (w.2.1 = 0 ∧
          w.2.2.2.1 = r₂)) := by
      dsimp only [rutDir] at h1; simpa [hnq, hnb] using h1
    rcases h1' with ⟨⟨⟨hw3, hwi⟩, hwr1⟩, hwr2⟩ | ⟨⟨hw0, hwi⟩, hsr⟩
    · exact .inl ⟨hw3, hwi.symm, hwr1.symm, hwr2.symm⟩
    · exact .inr ⟨hw0, hwi.symm, hsr⟩
  · have h2' : (((w.1 = 3 ∧ w.2.1 = i) ∧ w.2.2.1 = r₁) ∧ w.2.2.2.1 = r₂) := by
      dsimp only [rutDir] at h2; simpa [hnq, hnb] using h2
    exact .inl ⟨h2'.1.1.1, h2'.1.1.2, h2'.1.2, h2'.2⟩

/-- Characterization of `rutDir` adjacency to a tag-`4` vertex. -/
theorem rutDir_tag4_iff {m : CNF ℕ} {a k p q h : ℕ} {w : RVert}
    (hor : rutDir m a (4, (k, (p, (q, h)))) w = true ∨
      rutDir m a w (4, (k, (p, (q, h)))) = true) :
    (w.1 = 4 ∧ w.2.1 = k ∧ w.2.2.1 = p ∧ w.2.2.2.1 = q) ∨
      (w.1 = 2 ∧ w.2.2.1 = k ∧
        ((w.2.1 = 0 ∧ w.2.2.2.1 = p) ∨ (w.2.1 = 1 ∧ w.2.2.2.1 = q))) := by
  have hnq : ∀ k', inQClique m a k' (4, (k, (p, (q, h)))) = false := fun _ => rfl
  have hnb : isBadOrYGood m a (4, (k, (p, (q, h)))) = false := rfl
  rcases hor with h1 | h2
  · have h1' : (((w.1 = 4 ∧ k = w.2.1) ∧ p = w.2.2.1) ∧ q = w.2.2.2.1) ∨
        (w.1 = 2 ∧ k = w.2.2.1) ∧ ((w.2.1 = 0 ∧ w.2.2.2.1 = p) ∨ (w.2.1 = 1 ∧ w.2.2.2.1 = q)) := by
      dsimp only [rutDir] at h1; simpa [hnq, hnb] using h1
    rcases h1' with ⟨⟨⟨hw4, hwk⟩, hwp⟩, hwq⟩ | ⟨⟨hw2, hwk⟩, hsr⟩
    · exact .inl ⟨hw4, hwk.symm, hwp.symm, hwq.symm⟩
    · exact .inr ⟨hw2, hwk.symm, hsr⟩
  · have h2' : (((w.1 = 4 ∧ w.2.1 = k) ∧ w.2.2.1 = p) ∧ w.2.2.2.1 = q) := by
      dsimp only [rutDir] at h2; simpa [hnq, hnb] using h2
    exact .inl ⟨h2'.1.1.1, h2'.1.1.2, h2'.1.2, h2'.2⟩


/-- `b2n false = 0`. -/
@[simp] theorem b2n_false : b2n false = 0 := rfl
/-- `b2n true = 1`. -/
@[simp] theorem b2n_true : b2n true = 1 := rfl
/-- Every Boolean index `b2n z` is strictly less than `2`. -/
theorem b2n_lt_two (z : Bool) : b2n z < 2 := by cases z <;> decide
/-- A value `s < 2` distinct from `b2n (!z)` equals `b2n z`. -/
theorem b2n_ne_not (z : Bool) {s : ℕ} (hs : s < 2) (hne : s ≠ b2n (!z)) : s = b2n z := by
  cases z <;> simp only [Bool.not_false, Bool.not_true, b2n_true, b2n_false] at hne ⊢ <;> omega

/-- Indexing formula for `litAt` within bounds. -/
theorem litAt_eq_getElem {m : CNF ℕ} {k p : ℕ} (hk : k < m.length) (hp : p < m[k].length) :
    litAt m k p = m[k][p] := by simp [litAt, List.getD_eq_getElem?_getD, hk, hp]

/-- Conditional characterization of `qClauseOf`. -/
theorem qClauseOf_ite (u : RVert) :
    qClauseOf u = if u.1 = 5 then u.2.1 else if u.1 = 2 then u.2.2.1 else u.2.2.2.1 := rfl

/-- Every `X`-good tag-`2` vertex belongs to its clause clique `Q_k`. -/
theorem inQClique_tag2_xgood {m : CNF ℕ} {a : ℕ} {u : RVert}
    (ht2 : u.1 = 2) (hkd : u.2.1 = 0) (hxg : isXGood m a u.2.2.1 u.2.2.2.1 = true) :
    inQClique m a u.2.2.1 u = true := by simp [inQClique, ht2, hkd, hxg]

/-- Every tag-`5` auxiliary vertex `(5, k, h, 0, 0)` belongs to `Q_k`. -/
@[simp] theorem inQClique_tag5 (m : CNF ℕ) (a k h : ℕ) :
    inQClique m a k (5, (k, (h, (0, 0)))) = true := by simp [inQClique]

/-- Reassociated concatenation formula for `rutVerts`. -/
theorem rutVerts_assoc (m : CNF ℕ) (a b c : ℕ) :
    let t := b + c
    let v0 : List RVert := (List.range 2).flatMap fun sgn =>
      (List.range a).flatMap fun i => (List.range c).map fun r => (0, (sgn, (i, (r, 0))))
    let v1 : List RVert := (List.range 2).flatMap fun sgn =>
      (List.range b).map fun j => (1, (sgn, (j, (0, 0))))
    let v2 : List RVert := (List.range 2).flatMap fun kd =>
      (List.range c).flatMap fun k => (List.range 3).map fun p => (2, (kd, (k, (p, 0))))
    let v3 : List RVert := (List.range a).flatMap fun i =>
      (List.range c).flatMap fun r₁ => (List.range c).flatMap fun r₂ =>
        (List.range (t - 2)).map fun h => (3, (i, (r₁, (r₂, h))))
    let v4 : List RVert := (List.range c).flatMap fun k =>
      (List.range 3).flatMap fun p => (List.range 3).flatMap fun q =>
        (List.range (t - 2)).map fun h => (4, (k, (p, (q, h))))
    let v5 : List RVert := (List.range c).flatMap fun k =>
      (List.range (t - 1 - xGoodCount m a k)).map fun h => (5, (k, (h, (0, 0))))
    (((v0 ++ v1) ++ v2) ++ v3 ++ v4) ++ v5 = rutVerts m a b c := by
  simp only [rutVerts, List.append_assoc]

/-- Adjacency characterization for an `X`-good tag-`2` vertex. -/
theorem rutDir_of_xgood {m : CNF ℕ} {a : ℕ} {u v : RVert}
    (ht2 : u.1 = 2) (hkd : u.2.1 = 0) (hxg : isXGood m a u.2.2.1 u.2.2.2.1 = true)
    (hor : rutDir m a u v = true ∨ rutDir m a v u = true) :
    (v.1 = 2 ∧ v.2.1 ≠ 0 ∧ v.2.2.1 = u.2.2.1) ∨
      inQClique m a u.2.2.1 v = true ∨ v.1 = 4 := by
  have hnyg : isYGood m a u.2.2.1 u.2.2.2.1 = false := by simp [isYGood, hxg]
  have hnbg : isBadOrYGood m a u = false := by simp [isBadOrYGood, ht2, hkd, hnyg]
  have hqu : qClauseOf u = u.2.2.1 := by simp [qClauseOf, ht2]
  have hinu : inQClique m a u.2.2.1 u = true := by simp [inQClique, ht2, hkd, hxg]
  rcases hor with hl | hr
  · dsimp only [rutDir] at hl; simp only [ht2, hkd, hnyg, hnbg, hqu, hinu] at hl
    have hl' : ((v.1 = 2 ∧ ¬ 0 = v.2.1) ∧ u.2.2.1 = v.2.2.1) ∨
        (u.2.2.1 = qClauseOf v ∧ inQClique m a u.2.2.1 v = true) := by simpa using hl
    exact hl'.elim (fun ⟨⟨a1, a2⟩, a3⟩ => .inl ⟨a1, Ne.symm a2, a3.symm⟩) (.inr ∘ .inl ∘ And.right)
  · dsimp only [rutDir] at hr
    simp only [ht2, hkd, hnbg, hqu, Bool.false_and, Bool.and_false, Bool.or_false,
      Bool.false_or, decide_true, show ¬ (2 = 0) by decide, show ¬ (2 = 3) by decide,
      show ¬ (2 = 4) by decide, show ¬ (2 = 1) by decide, decide_false] at hr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with ((⟨⟨⟨hv2, _⟩, hne0⟩, hvk⟩ | ⟨⟨hv4, _⟩, _⟩) | ⟨⟨hqk, hvq⟩, _⟩)
    · exact .inl ⟨hv2, hne0, hvk⟩
    · exact .inr (.inr hv4.1)
    · exact .inr (.inl (by rwa [hqk] at hvq))

/-- Every neighbor of `(5, k, h, 0, 0)` lies in `Q_k`. -/
theorem rutDir_of_tag5 {m : CNF ℕ} {a k h0 : ℕ} {v : RVert}
    (hor : rutDir m a (5, (k, (h0, (0, 0)))) v = true ∨
      rutDir m a v (5, (k, (h0, (0, 0)))) = true) :
    inQClique m a k v = true := by
  have hnb : isBadOrYGood m a (5, (k, (h0, (0, 0)))) = false := rfl
  rcases hor with hl | hr
  · dsimp only [rutDir] at hl
    simp only [hnb, show qClauseOf (5, (k, (h0, (0, 0)))) = k from rfl, inQClique_tag5] at hl
    exact (by simpa using hl : k = qClauseOf v ∧ _).2
  · dsimp only [rutDir] at hr
    simp only [hnb, show qClauseOf (5, (k, (h0, (0, 0)))) = k from rfl] at hr
    have hr' : (qClauseOf v = k ∧ inQClique m a (qClauseOf v) v = true) ∧
        inQClique m a (qClauseOf v) (5, (k, (h0, (0, 0)))) = true := by simpa using hr
    have h2 := hr'.1.2; rwa [hr'.1.1] at h2

/-- Adjacency characterization for an `X`-variable (tag-`0`) vertex. -/
theorem rutDir_of_tag0 {m : CNF ℕ} {a sgn i r : ℕ} {v : RVert}
    (hor : rutDir m a (0, (sgn, (i, (r, 0)))) v = true ∨
      rutDir m a v (0, (sgn, (i, (r, 0)))) = true) :
    (v.1 = 0 ∧ v.2.1 ≠ sgn ∧ v.2.2.1 = i) ∨ v.1 = 3 ∨
      (inQClique m a r (0, (sgn, (i, (r, 0)))) = true ∧ inQClique m a r v = true) := by
  have hnb : isBadOrYGood m a (0, (sgn, (i, (r, 0)))) = false := rfl
  rcases hor with hl | hr
  · dsimp only [rutDir] at hl
    simp only [hnb, show qClauseOf (0, (sgn, (i, (r, 0)))) = r from rfl] at hl
    have hl' : ((v.1 = 0 ∧ ¬ sgn = v.2.1) ∧ i = v.2.2.1) ∨
        ((r = qClauseOf v ∧ inQClique m a r (0, (sgn, (i, (r, 0)))) = true) ∧
          inQClique m a r v = true) := by simpa using hl
    exact hl'.elim (fun ⟨⟨a1, a2⟩, a3⟩ => .inl ⟨a1, Ne.symm a2, a3.symm⟩)
      fun ⟨⟨_, huq⟩, hvq⟩ => .inr (.inr ⟨huq, hvq⟩)
  · dsimp only [rutDir] at hr
    simp only [hnb, show qClauseOf (0, (sgn, (i, (r, 0)))) = r from rfl, Bool.false_and,
      Bool.and_false, Bool.or_false, show ¬ (0 = 3) by decide, show ¬ (0 = 2) by decide,
      show ¬ (0 = 4) by decide, show ¬ (0 = 1) by decide, decide_true, decide_false] at hr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with ((⟨⟨hv0, hnes⟩, hvi⟩ | ⟨⟨hv3, _⟩, _⟩) | ⟨⟨hqr, hvq⟩, huq⟩)
    · exact .inl ⟨hv0.1, hnes, hvi⟩
    · exact .inr (.inl hv3.1)
    · rw [hqr] at huq hvq; exact .inr (.inr ⟨huq, hvq⟩)

/-- Two tag-`1` vertices for the same `Y`-variable are non-adjacent. -/
theorem not_rutDir_same_tag1 {m : CNF ℕ} {a : ℕ} {u v : RVert}
    (hu1 : u.1 = 1) (hv1 : v.1 = 1) (hj : u.2.2.1 = v.2.2.1) :
    ¬ (rutDir m a u v = true ∨ rutDir m a v u = true) := by
  have h1 : inQClique m a (qClauseOf u) u = false := by simp [inQClique, hu1]
  have h2 : inQClique m a (qClauseOf v) v = false := by simp [inQClique, hv1]
  dsimp only [rutDir, isBadOrYGood]; simp [hu1, hv1, hj, h1, h2]

/-- Non-`X`-good tag-`2` vertices of the same kind and clause are non-adjacent. -/
theorem not_rutDir_same_tag2 {m : CNF ℕ} {a : ℕ} {u v : RVert}
    (hu2 : u.1 = 2) (hv2 : v.1 = 2) (hkd : u.2.1 = v.2.1) (hk : u.2.2.1 = v.2.2.1)
    (hnu : ¬ (u.2.1 = 0 ∧ isXGood m a u.2.2.1 u.2.2.2.1 = true))
    (hnv : ¬ (v.2.1 = 0 ∧ isXGood m a v.2.2.1 v.2.2.2.1 = true)) :
    ¬ (rutDir m a u v = true ∨ rutDir m a v u = true) := by
  have h1 : inQClique m a (qClauseOf u) u = false := by
    by_cases h0 : u.2.1 = 0
    · simp [inQClique, qClauseOf, hu2, h0, Bool.eq_false_iff.mpr fun h => hnu ⟨h0, h⟩]
    · simp [inQClique, qClauseOf, hu2, h0]
  have h2 : inQClique m a (qClauseOf v) v = false := by
    by_cases h0 : v.2.1 = 0
    · simp [inQClique, qClauseOf, hv2, h0, Bool.eq_false_iff.mpr fun h => hnv ⟨h0, h⟩]
    · simp [inQClique, qClauseOf, hv2, h0]
  dsimp only [rutDir, isBadOrYGood]; simp [hu2, hv2, hkd, hk, h1, h2]

/-- A `Y`-good tag-`2` vertex adjacent to its `Y`-variable forces matching polarity. -/
theorem rutDir_ygood_tag1 {m : CNF ℕ} {a k : ℕ} {v u : RVert}
    (hv2 : v.1 = 2) (hvkd : v.2.1 = 0) (hu1 : u.1 = 1) (hvk : v.2.2.1 = k)
    (hnxg : ¬ (litAt m k v.2.2.2.1).1 < a)
    (huj : u.2.2.1 = (litAt m k v.2.2.2.1).1 - a)
    (hor : rutDir m a v u = true ∨ rutDir m a u v = true) :
    decide (u.2.1 = 1) = (litAt m k v.2.2.2.1).2 := by
  have hyg : isYGood m a k v.2.2.2.1 = true := by simp [isYGood, isXGood, hnxg]
  have hbg : isBadOrYGood m a u = false := by simp [isBadOrYGood, hu1]
  have hq1 : inQClique m a (qClauseOf v) u = false := by simp [inQClique, hu1]
  have hq2 : inQClique m a (qClauseOf u) u = false := by simp [inQClique, hu1]
  rcases hor with hl | hr
  · dsimp only [rutDir] at hl; simpa [hv2, hvkd, hu1, hvk, huj, hyg, hbg, hq1] using hl
  · dsimp only [rutDir] at hr; simp [hv2, hvkd, hu1, hbg, hq2] at hr

end Papers.arxiv_2504_14390
