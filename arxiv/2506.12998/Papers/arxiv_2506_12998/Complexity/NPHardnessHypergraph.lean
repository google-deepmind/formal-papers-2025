module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12998.Complexity.NPHardnessMath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Hypergraph Construction and Core Lemmas (`lem:enough`, `lem:bound`)

Constructs the Appendix A hypergraph `swampOfCubic` on vertex set `W ⊕ S = Fin n ⊕ Fin ℓ`
for any 3-regular graph `inst` (`inst.IsCubic`) and any non-corner, non-convex monotonic
reward `r` (`NPHardParams k r`), and proves:

* **Lemma `lem:enough`** (`lem_enough`): every `v ∈ O ∩ W` shares at least `K` vertices in `O ∩ S`
  via its attached `E_2'` hyperedges.
* **Lemma `lem:bound`** (`lem_bound`): `f_2(O) ≤ R (3 + b) d`.

## Main definitions

* `Papers.arxiv_2506_12998.swampOfCubic`: the Appendix A weighted `SWAMP(r)` hypergraph.

## Main results

* `Papers.arxiv_2506_12998.lem_enough`: Lemma `lem:enough` (`main.tex:801–821`).
* `Papers.arxiv_2506_12998.lem_bound`: Lemma `lem:bound` (`main.tex:823–842`).
-/

public section

namespace Papers.arxiv_2506_12998

/-! ### Edge index types and auxiliary `S`-partitions -/

/-- Index type for `E_1`: all `i`-element subsets of `Fin ℓ`. -/
abbrev NPHardEdge1 (ℓ i : ℕ) := {e : Finset (Fin ℓ) // e.card = i}

/-- Index type for `E_2 \ E_2'`: `K` parallel hyperedges per graph edge in `inst.edges`. -/
abbrev NPHardEdge2A (m K : ℕ) := Fin m × Fin K

/-- Index type for `E_2'`: `K * b` hyperedges per graph vertex in `Fin n`. -/
abbrev NPHardEdge2B (n K b : ℕ) := Fin n × Fin (K * b)

/-- Full edge index type `E_1 ⊕ ((E_2 \ E_2') ⊕ E_2')` for `swampOfCubic`. -/
abbrev NPHardEdge (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) (inst : CubicGraphInstance) :=
  NPHardEdge1 (P.ell inst.numVerts inst.edges.length) P.i ⊕
    (NPHardEdge2A inst.edges.length P.K ⊕ NPHardEdge2B inst.numVerts P.K P.b)

/-- Auxiliary `S`-vertex attached to edge `(ei, s) ∈ E_2 \ E_2'` at slot `t : Fin (j - 1)`. -/
def npSIdxA {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    (ei : Fin m) (s : Fin P.K) (t : Fin (P.j - 1)) : Fin (P.ell n m) :=
  ⟨(ei.val * P.K + s.val) * (P.j - 1) + t.val, by
    rw [P.ell_eq_split]
    have h1 : ei.val * P.K + s.val + 1 ≤ m * P.K := by
      have : (ei.val + 1) * P.K ≤ m * P.K := Nat.mul_le_mul_right P.K ei.isLt
      nlinarith [s.isLt]
    have h2 : (ei.val * P.K + s.val) * (P.j - 1) + t.val < m * P.K * (P.j - 1) := by
      have : (ei.val * P.K + s.val + 1) * (P.j - 1) ≤ m * P.K * (P.j - 1) :=
        Nat.mul_le_mul_right (P.j - 1) h1
      nlinarith [t.isLt]
    omega⟩

/-- Auxiliary `S`-vertex attached to edge `(u, s) ∈ E_2'` at slot `t : Fin (i - 1)`. -/
def npSIdxB {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    (u : Fin n) (s : Fin (P.K * P.b)) (t : Fin (P.i - 1)) : Fin (P.ell n m) :=
  ⟨m * P.K * (P.j - 1) + (u.val * (P.K * P.b) + s.val) * (P.i - 1) + t.val, by
    rw [P.ell_eq_split]
    have h1 : u.val * (P.K * P.b) + s.val + 1 ≤ n * (P.K * P.b) := by
      have : (u.val + 1) * (P.K * P.b) ≤ n * (P.K * P.b) :=
        Nat.mul_le_mul_right (P.K * P.b) u.isLt
      nlinarith [s.isLt]
    have h2 : (u.val * (P.K * P.b) + s.val) * (P.i - 1) + t.val <
        n * (P.K * P.b) * (P.i - 1) := by
      have : (u.val * (P.K * P.b) + s.val + 1) * (P.i - 1) ≤ n * (P.K * P.b) * (P.i - 1) :=
        Nat.mul_le_mul_right (P.i - 1) h1
      nlinarith [t.isLt]
    omega⟩

/-- `S`-part of edge `(ei, s) ∈ E_2 \ E_2'` (cardinality `j - 1`). -/
def npSPartA {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    (ei : Fin m) (s : Fin P.K) : Finset (Fin (P.ell n m)) :=
  Finset.univ.image (npSIdxA P n m ei s)

/-- `S`-part of edge `(u, s) ∈ E_2'` (cardinality `i - 1`). -/
def npSPartB {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    (u : Fin n) (s : Fin (P.K * P.b)) : Finset (Fin (P.ell n m)) :=
  Finset.univ.image (npSIdxB P n m u s)

/-- `W`-part of graph edge `ei : Fin inst.edges.length` (the two distinct endpoints). -/
def npWPartA (inst : CubicGraphInstance) (hC : inst.IsCubic)
    (ei : Fin inst.edges.length) : Finset (Fin inst.numVerts) :=
  have hv := hC.edges_valid _ (List.getElem_mem ei.isLt)
  {⟨(inst.edges[ei.val]).1, lt_trans hv.1 hv.2⟩, ⟨(inst.edges[ei.val]).2, hv.2⟩}

private theorem npSIdxA_inj {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    {ei₁ ei₂ : Fin m} {s₁ s₂ : Fin P.K} {t₁ t₂ : Fin (P.j - 1)}
    (h : npSIdxA P n m ei₁ s₁ t₁ = npSIdxA P n m ei₂ s₂ t₂) :
    ei₁ = ei₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have hval : (ei₁.val * P.K + s₁.val) * (P.j - 1) + t₁.val =
      (ei₂.val * P.K + s₂.val) * (P.j - 1) + t₂.val := congrArg Fin.val h
  have hq : ei₁.val * P.K + s₁.val = ei₂.val * P.K + s₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (ei₁.val * P.K + s₁.val + 1) * (P.j - 1) ≤ (ei₂.val * P.K + s₂.val) * (P.j - 1) :=
        Nat.mul_le_mul_right _ hlt
      nlinarith [t₁.isLt]
    · have : (ei₂.val * P.K + s₂.val + 1) * (P.j - 1) ≤ (ei₁.val * P.K + s₁.val) * (P.j - 1) :=
        Nat.mul_le_mul_right _ hgt
      nlinarith [t₂.isLt]
  have ht : t₁ = t₂ := Fin.ext (by nlinarith)
  have hei : ei₁ = ei₂ := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (ei₁.val + 1) * P.K ≤ ei₂.val * P.K := Nat.mul_le_mul_right _ hlt
      nlinarith [s₁.isLt]
    · have : (ei₂.val + 1) * P.K ≤ ei₁.val * P.K := Nat.mul_le_mul_right _ hgt
      nlinarith [s₂.isLt]
  have hs : s₁ = s₂ := Fin.ext (by rw [hei] at hq; omega)
  exact ⟨hei, hs, ht⟩

private theorem npSIdxB_inj {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    {u₁ u₂ : Fin n} {s₁ s₂ : Fin (P.K * P.b)} {t₁ t₂ : Fin (P.i - 1)}
    (h : npSIdxB P n m u₁ s₁ t₁ = npSIdxB P n m u₂ s₂ t₂) :
    u₁ = u₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have hval0 : m * P.K * (P.j - 1) + (u₁.val * (P.K * P.b) + s₁.val) * (P.i - 1) + t₁.val =
      m * P.K * (P.j - 1) + (u₂.val * (P.K * P.b) + s₂.val) * (P.i - 1) + t₂.val :=
    congrArg Fin.val h
  have hval : (u₁.val * (P.K * P.b) + s₁.val) * (P.i - 1) + t₁.val =
      (u₂.val * (P.K * P.b) + s₂.val) * (P.i - 1) + t₂.val := by omega
  have hq : u₁.val * (P.K * P.b) + s₁.val = u₂.val * (P.K * P.b) + s₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (u₁.val * (P.K * P.b) + s₁.val + 1) * (P.i - 1) ≤
          (u₂.val * (P.K * P.b) + s₂.val) * (P.i - 1) := Nat.mul_le_mul_right _ hlt
      nlinarith [t₁.isLt]
    · have : (u₂.val * (P.K * P.b) + s₂.val + 1) * (P.i - 1) ≤
          (u₁.val * (P.K * P.b) + s₁.val) * (P.i - 1) := Nat.mul_le_mul_right _ hgt
      nlinarith [t₂.isLt]
  have ht : t₁ = t₂ := Fin.ext (by nlinarith)
  have hu : u₁ = u₂ := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (u₁.val + 1) * (P.K * P.b) ≤ u₂.val * (P.K * P.b) := Nat.mul_le_mul_right _ hlt
      nlinarith [s₁.isLt]
    · have : (u₂.val + 1) * (P.K * P.b) ≤ u₁.val * (P.K * P.b) := Nat.mul_le_mul_right _ hgt
      nlinarith [s₂.isLt]
  have hs : s₁ = s₂ := Fin.ext (by rw [hu] at hq; omega)
  exact ⟨hu, hs, ht⟩

theorem card_npSPartA {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    (ei : Fin m) (s : Fin P.K) : (npSPartA P n m ei s).card = P.j - 1 := by
  unfold npSPartA
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (npSIdxA_inj P n m h).2.2),
    Finset.card_univ, Fintype.card_fin]

theorem card_npSPartB {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    (u : Fin n) (s : Fin (P.K * P.b)) : (npSPartB P n m u s).card = P.i - 1 := by
  unfold npSPartB
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (npSIdxB_inj P n m h).2.2),
    Finset.card_univ, Fintype.card_fin]

theorem card_npWPartA (inst : CubicGraphInstance) (hC : inst.IsCubic)
    (ei : Fin inst.edges.length) : (npWPartA inst hC ei).card = 2 := by
  unfold npWPartA
  have hv := hC.edges_valid _ (List.getElem_mem ei.isLt)
  exact Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)

private theorem disjoint_npSPartA {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    {p₁ p₂ : Fin m × Fin P.K} (hne : p₁ ≠ p₂) :
    Disjoint (npSPartA P n m p₁.1 p₁.2) (npSPartA P n m p₂.1 p₂.2) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp hx₂
  have ⟨h1, h2, _⟩ := npSIdxA_inj P n m heq.symm
  exact hne (Prod.ext h1 h2)

private theorem disjoint_npSPartB {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    {p₁ p₂ : Fin n × Fin (P.K * P.b)} (hne : p₁ ≠ p₂) :
    Disjoint (npSPartB P n m p₁.1 p₁.2) (npSPartB P n m p₂.1 p₂.2) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp hx₂
  have ⟨h1, h2, _⟩ := npSIdxB_inj P n m heq.symm
  exact hne (Prod.ext h1 h2)

private theorem disjoint_npSPartA_npSPartB {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    (ei : Fin m) (s₁ : Fin P.K) (u : Fin n) (s₂ : Fin (P.K * P.b)) :
    Disjoint (npSPartA P n m ei s₁) (npSPartB P n m u s₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp hx₂
  have hval := congrArg Fin.val heq
  dsimp [npSIdxA, npSIdxB] at hval
  have h1 : ei.val * P.K + s₁.val + 1 ≤ m * P.K := by
    have : (ei.val + 1) * P.K ≤ m * P.K := Nat.mul_le_mul_right P.K ei.isLt
    nlinarith [s₁.isLt]
  have h2 : (ei.val * P.K + s₁.val) * (P.j - 1) + t₁.val < m * P.K * (P.j - 1) := by
    have : (ei.val * P.K + s₁.val + 1) * (P.j - 1) ≤ m * P.K * (P.j - 1) :=
      Nat.mul_le_mul_right (P.j - 1) h1
    nlinarith [t₁.isLt]
  omega

/-- Hyperedge vertex set of `e ∈ NPHardEdge k r P inst` in `Fin n ⊕ Fin ℓ`. -/
def npHardEdgeSet {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (inst : CubicGraphInstance)
    (hC : inst.IsCubic) :
    NPHardEdge k r P inst →
      Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length))
  | Sum.inl e => e.1.map Function.Embedding.inr
  | Sum.inr (Sum.inl (ei, s)) =>
      (npWPartA inst hC ei).map Function.Embedding.inl ∪
        (npSPartA P inst.numVerts inst.edges.length ei s).map Function.Embedding.inr
  | Sum.inr (Sum.inr (u, s)) =>
      {Sum.inl u} ∪ (npSPartB P inst.numVerts inst.edges.length u s).map Function.Embedding.inr

private theorem disjoint_map_inl_inr {α β : Type*} (A : Finset α) (B : Finset β) :
    Disjoint (A.map Function.Embedding.inl) (B.map Function.Embedding.inr) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
  obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx₂
  exact Sum.inl_ne_inr h.symm

theorem card_npHardEdgeSet_le {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r)
    (inst : CubicGraphInstance) (hC : inst.IsCubic) (e : NPHardEdge k r P inst) :
    (npHardEdgeSet P inst hC e).card ≤ k := by
  rcases e with e1 | (⟨ei, s⟩ | ⟨u, s⟩)
  · simp only [npHardEdgeSet, Finset.card_map, e1.2]
    exact P.hik
  · simp only [npHardEdgeSet]
    rw [Finset.card_union_of_disjoint (disjoint_map_inl_inr _ _), Finset.card_map, Finset.card_map,
      card_npWPartA, card_npSPartA]
    have := P.hj1; have := P.hjk; omega
  · simp only [npHardEdgeSet]
    have hdisj : Disjoint ({Sum.inl u} : Finset _)
        ((npSPartB P inst.numVerts inst.edges.length u s).map Function.Embedding.inr) := by
      rw [Finset.disjoint_singleton_left]
      intro h; obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h; exact Sum.inr_ne_inl heq
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_map, card_npSPartB]
    have := P.hi2; have := P.hik; omega

/-- The Appendix A weighted `SWAMP(r)` hypergraph `G = (W ⊕ S, E_1 ∪ E_2)` constructed from a
3-regular graph `inst` and non-corner, non-convex reward `r`. -/
def swampOfCubic (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r) (P : NPHardParams k r)
    (inst : CubicGraphInstance) (hC : inst.IsCubic) :
    SwampHypergraph (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length))
      (NPHardEdge k r P inst) where
  edge := npHardEdgeSet P inst hC
  weight
    | Sum.inl _ => (P.alpha inst.numVerts inst.edges.length : ℝ)
    | Sum.inr _ => 1
  weight_nonneg e := by
    rcases e with _ | _
    · dsimp only
      exact_mod_cast le_of_lt (P.alpha_pos hr (m := inst.edges.length) hC.four_le)
    · norm_num
  reward _ a := (r a : ℝ)
  reward_zero _ := by simp [hr.zero]
  reward_mono e a b hab hbe := by
    exact_mod_cast hr.mono a b hab (le_trans hbe (card_npHardEdgeSet_le P inst hC e))

/-! ### Projections onto `W` and `S` and score decomposition -/

/-- `W`-projection `X ∩ W` of `X ⊆ W ⊕ S`. -/
def projW {n ℓ : ℕ} (X : Finset (Fin n ⊕ Fin ℓ)) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ Sum.inl u ∈ X

/-- `S`-projection `X ∩ S` of `X ⊆ W ⊕ S`. -/
def projS {n ℓ : ℕ} (X : Finset (Fin n ⊕ Fin ℓ)) : Finset (Fin ℓ) :=
  Finset.univ.filter fun s ↦ Sum.inr s ∈ X

/-- The full auxiliary vertex set `S ⊆ W ⊕ S`. -/
def auxVerts (n ℓ : ℕ) : Finset (Fin n ⊕ Fin ℓ) :=
  Finset.univ.map Function.Embedding.inr

theorem mem_projW {n ℓ : ℕ} {X : Finset (Fin n ⊕ Fin ℓ)} {u : Fin n} :
    u ∈ projW X ↔ Sum.inl u ∈ X := by
  simp [projW]

theorem mem_projS {n ℓ : ℕ} {X : Finset (Fin n ⊕ Fin ℓ)} {s : Fin ℓ} :
    s ∈ projS X ↔ Sum.inr s ∈ X := by
  simp [projS]

theorem eq_map_projW_union_projS {n ℓ : ℕ} (X : Finset (Fin n ⊕ Fin ℓ)) :
    X = (projW X).map Function.Embedding.inl ∪ (projS X).map Function.Embedding.inr := by
  ext x
  rcases x with u | s <;> simp [projW, projS]

theorem card_eq_projW_add_projS {n ℓ : ℕ} (X : Finset (Fin n ⊕ Fin ℓ)) :
    X.card = (projW X).card + (projS X).card := by
  conv_lhs => rw [eq_map_projW_union_projS X]
  rw [Finset.card_union_of_disjoint (disjoint_map_inl_inr _ _), Finset.card_map, Finset.card_map]

private theorem card_inter_map_inl {n ℓ : ℕ} (X : Finset (Fin n ⊕ Fin ℓ)) (A : Finset (Fin n)) :
    (X ∩ A.map Function.Embedding.inl).card = (projW X ∩ A).card := by
  have h : X ∩ A.map Function.Embedding.inl = (projW X ∩ A).map Function.Embedding.inl := by
    ext x
    rcases x with u | s <;> simp [projW]
  rw [h, Finset.card_map]

private theorem card_inter_map_inr {n ℓ : ℕ} (X : Finset (Fin n ⊕ Fin ℓ)) (B : Finset (Fin ℓ)) :
    (X ∩ B.map Function.Embedding.inr).card = (projS X ∩ B).card := by
  have h : X ∩ B.map Function.Embedding.inr = (projS X ∩ B).map Function.Embedding.inr := by
    ext x
    rcases x with u | s <;> simp [projS]
  rw [h, Finset.card_map]

private theorem card_inter_union_inl_inr {n ℓ : ℕ} (X : Finset (Fin n ⊕ Fin ℓ))
    (A : Finset (Fin n)) (B : Finset (Fin ℓ)) :
    (X ∩ (A.map Function.Embedding.inl ∪ B.map Function.Embedding.inr)).card =
      (projW X ∩ A).card + (projS X ∩ B).card := by
  rw [Finset.inter_union_distrib_left,
    Finset.card_union_of_disjoint
      ((disjoint_map_inl_inr A B).mono Finset.inter_subset_right Finset.inter_subset_right),
    card_inter_map_inl, card_inter_map_inr]

private theorem card_inter_edge2B {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r)
    (inst : CubicGraphInstance) (hC : inst.IsCubic)
    (X : Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length)))
    (u : Fin inst.numVerts) (s : Fin (P.K * P.b)) :
    (X ∩ npHardEdgeSet P inst hC (Sum.inr (Sum.inr (u, s)))).card =
      (if u ∈ projW X then 1 else 0) +
        (projS X ∩ npSPartB P inst.numVerts inst.edges.length u s).card := by
  have hsing : ({Sum.inl u} :
        Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length))) =
      ({u} : Finset (Fin inst.numVerts)).map Function.Embedding.inl := by simp
  dsimp only [npHardEdgeSet]
  rw [hsing, card_inter_union_inl_inr]
  congr 1
  by_cases hu : u ∈ projW X
  · simp only [hu, ↓reduceIte, Finset.inter_singleton_of_mem hu, Finset.card_singleton]
  · simp only [hu, ↓reduceIte, Finset.inter_singleton_of_notMem hu, Finset.card_empty]

/-- The `E_2` score `f_2(X) = ∑_{e ∈ E_2} r(|X ∩ e|)` (`main.tex:740`). -/
def npScore2 (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) (inst : CubicGraphInstance)
    (hC : inst.IsCubic)
    (X : Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length))) : ℝ :=
  (∑ p : Fin inst.edges.length × Fin P.K,
      (r ((projW X ∩ npWPartA inst hC p.1).card +
          (projS X ∩ npSPartA P inst.numVerts inst.edges.length p.1 p.2).card) : ℝ)) +
    (∑ p : Fin inst.numVerts × Fin (P.K * P.b),
      (r ((if p.1 ∈ projW X then 1 else 0) +
          (projS X ∩ npSPartB P inst.numVerts inst.edges.length p.1 p.2).card) : ℝ))

/-- Exact decomposition `f(X) = α · f_1(X ∩ S) + f_2(X)`. -/
theorem swampOfCubic_score_eq (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) (inst : CubicGraphInstance) (hC : inst.IsCubic)
    (X : Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length))) :
    (swampOfCubic k r hr P inst hC).score X =
      (P.alpha inst.numVerts inst.edges.length : ℝ) *
        score1Complete (P.ell inst.numVerts inst.edges.length) P.i (fun a ↦ (r a : ℝ)) (projS X) +
      npScore2 k r P inst hC X := by
  rw [SwampHypergraph.score_eq_sum, score1Complete_eq]; unfold swampOfCubic npScore2
  dsimp only
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  · rw [Finset.mul_sum]
    have hsub : ∀ e : NPHardEdge1 (P.ell inst.numVerts inst.edges.length) P.i,
        (P.alpha inst.numVerts inst.edges.length : ℝ) *
          (r (npHardEdgeSet P inst hC (Sum.inl e) ∩ X).card : ℝ) =
        (P.alpha inst.numVerts inst.edges.length : ℝ) * (r (projS X ∩ e.1).card : ℝ) := by
      intro e
      dsimp only [npHardEdgeSet]
      rw [Finset.inter_comm, card_inter_map_inr]
    simp_rw [hsub]
    exact (Finset.sum_subtype (Finset.powersetCard P.i Finset.univ)
      (fun s ↦ Finset.mem_powersetCard.trans (and_iff_right (Finset.subset_univ s)))
      (fun s ↦ (P.alpha inst.numVerts inst.edges.length : ℝ) * (r (projS X ∩ s).card : ℝ))).symm
  · congr 1
    · refine Finset.sum_congr rfl fun ⟨ei, s⟩ _ ↦ ?_
      dsimp only [npHardEdgeSet]
      rw [one_mul, Finset.inter_comm, card_inter_union_inl_inr]
    · refine Finset.sum_congr rfl fun ⟨u, s⟩ _ ↦ ?_
      rw [one_mul, Finset.inter_comm, card_inter_edge2B]

/-- Lower bound `Γ(S) ≥ β` (and exact value of `α · f_1(S) / ℓ = β`). -/
theorem swampOfCubic_density_auxVerts_ge_beta (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) (inst : CubicGraphInstance) (hC : inst.IsCubic) :
    (P.beta : ℝ) ≤
      (swampOfCubic k r hr P inst hC).density
        (auxVerts inst.numVerts (P.ell inst.numVerts inst.edges.length)) := by
  let n := inst.numVerts
  let m := inst.edges.length
  let ℓ := P.ell n m
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) :=
    Nat.cast_pos.mpr
      (by have := P.two_le_ell hr (m := inst.edges.length) hC.four_le; dsimp only [ℓ, n, m]; omega)
  have hcard : (auxVerts n ℓ).card = ℓ := by
    simp [auxVerts]
  have hprojS : projS (auxVerts n ℓ) = Finset.univ := by
    ext s; simp [projS, auxVerts]
  have hscore2_nn : 0 ≤ npScore2 k r P inst hC (auxVerts n ℓ) := by
    unfold npScore2
    refine add_nonneg (Finset.sum_nonneg fun p _ ↦ ?_) (Finset.sum_nonneg fun p _ ↦ ?_)
    · exact_mod_cast hr.nonneg (by
        have h1 : (projW (auxVerts n ℓ) ∩ npWPartA inst hC p.1).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (card_npWPartA inst hC p.1).le
        have h2 : (projS (auxVerts n ℓ) ∩ npSPartA P inst.numVerts inst.edges.length p.1 p.2).card ≤
            P.j - 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans
            (card_npSPartA P inst.numVerts inst.edges.length p.1 p.2).le
        have := P.hj1; have := P.hjk; omega)
    · exact_mod_cast hr.nonneg (by
        have h2 : (projS (auxVerts n ℓ) ∩ npSPartB P inst.numVerts inst.edges.length p.1 p.2).card ≤
            P.i - 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans
            (card_npSPartB P inst.numVerts inst.edges.length p.1 p.2).le
        have := P.hi2; have := P.hik; split_ifs <;> omega)
  rw [SwampHypergraph.density_eq_div]
  rw [swampOfCubic_score_eq, hprojS, score1Complete_univ, hcard]
  have hα : (P.alpha n m : ℝ) * ((Nat.choose ℓ P.i : ℝ) * (r P.i : ℝ)) =
      (P.beta : ℝ) * (ℓ : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast P.alpha_mul_choose_mul_r hr hC.four_le
  rw [hα, le_div_iff₀ hℓpos]
  linarith

/-! ### Degree counting in `inst.edges` -/

theorem card_incident_npWPartA (inst : CubicGraphInstance) (hC : inst.IsCubic)
    (u : Fin inst.numVerts) :
    (Finset.univ.filter fun ei : Fin inst.edges.length ↦ u ∈ npWPartA inst hC ei).card = 3 := by
  have hdeg := hC.deg_three u.val u.isLt
  rw [CubicGraphInstance.edgeDegree_eq] at hdeg
  rw [← hdeg]
  have hcard_eq : (Finset.univ.filter fun ei : Fin inst.edges.length ↦
        u ∈ npWPartA inst hC ei).card =
      ((List.finRange inst.edges.length).filter fun ei ↦
        decide (u ∈ npWPartA inst hC ei)).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1
    ext ei
    simp
  rw [hcard_eq]
  have hmap : inst.edges = (List.finRange inst.edges.length).map fun ei ↦ inst.edges[ei.val] := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp
  conv_rhs => rw [hmap, List.filter_map, List.length_map]
  congr 2
  funext ei
  simp only [Function.comp_apply, npWPartA, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    decide_eq_decide]
  tauto

theorem card_edges_meeting_indep (inst : CubicGraphInstance) (hC : inst.IsCubic)
    {I : Finset (Fin inst.numVerts)}
    (hI : ∀ ei : Fin inst.edges.length, ¬(npWPartA inst hC ei ⊆ I)) :
    (Finset.univ.filter fun ei : Fin inst.edges.length ↦
      (I ∩ npWPartA inst hC ei).Nonempty).card = 3 * I.card := by
  have hlhs : (Finset.univ.filter fun ei : Fin inst.edges.length ↦
      (I ∩ npWPartA inst hC ei).Nonempty).card =
      ∑ ei : Fin inst.edges.length, (I ∩ npWPartA inst hC ei).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun ei _ ↦ ?_
    by_cases hne : (I ∩ npWPartA inst hC ei).Nonempty
    · simp only [hne, ↓reduceIte]
      have hle2 : (I ∩ npWPartA inst hC ei).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (card_npWPartA inst hC ei).le
      have hlt2 : (I ∩ npWPartA inst hC ei).card < 2 := by
        refine lt_of_le_of_ne hle2 fun heq ↦ hI ei ?_
        have hsub := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [card_npWPartA inst hC ei, heq])
        exact hsub ▸ Finset.inter_subset_left
      have hpos : 0 < (I ∩ npWPartA inst hC ei).card := hne.card_pos
      omega
    · simp only [hne, ↓reduceIte]
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
  have hrhs : ∑ ei : Fin inst.edges.length, (I ∩ npWPartA inst hC ei).card = 3 * I.card := by
    have hrew : ∀ ei : Fin inst.edges.length,
        (I ∩ npWPartA inst hC ei).card = ∑ u ∈ I, if u ∈ npWPartA inst hC ei then 1 else 0 := by
      intro ei
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hdeg : ∀ u ∈ I,
        (∑ ei : Fin inst.edges.length, if u ∈ npWPartA inst hC ei then 1 else 0) = 3 := by
      intro u _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact card_incident_npWPartA inst hC u
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-! ### Lemma `lem:enough` (`main.tex:801–821`) -/

/-- Removing `Sum.inl v` from `X` changes `score` only on `E_2` edges incident to `v`. -/
theorem score_sub_inl_eq (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) (inst : CubicGraphInstance) (hC : inst.IsCubic)
    (X : Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length)))
    {v : Fin inst.numVerts} (hv : v ∈ projW X) :
    (swampOfCubic k r hr P inst hC).score X -
      (swampOfCubic k r hr P inst hC).score (X \ {Sum.inl v}) =
      (∑ ei ∈ Finset.univ.filter (fun ei : Fin inst.edges.length ↦ v ∈ npWPartA inst hC ei),
        ∑ s : Fin P.K,
          (deltaQ r ((projW X ∩ npWPartA inst hC ei).card +
            (projS X ∩ npSPartA P inst.numVerts inst.edges.length ei s).card) : ℝ)) +
      (∑ s : Fin (P.K * P.b),
        (deltaQ r (1 + (projS X ∩ npSPartB P inst.numVerts inst.edges.length v s).card) : ℝ)) := by
  let n := inst.numVerts
  let m := inst.edges.length
  let X' := X \ {Sum.inl v}
  have hprojS' : projS X' = projS X := by
    ext s; simp [X', projS]
  have hprojW' : projW X' = (projW X).erase v := by
    ext u
    simp only [X', projW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, Finset.mem_erase, Sum.inl.injEq]
    tauto
  rw [swampOfCubic_score_eq, swampOfCubic_score_eq, hprojS']
  have hcancel : ∀ a b c : ℝ, (a + b) - (a + c) = b - c := fun _ _ _ ↦ by ring
  rw [hcancel]
  unfold npScore2
  rw [hprojS']
  have hsplit : ∀ a₁ a₂ b₁ b₂ : ℝ, (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) :=
    fun _ _ _ _ ↦ by ring
  rw [hsplit]
  congr 1
  · rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ei : Fin m ↦ v ∈ npWPartA inst hC ei)]
    have hzero : ∑ ei ∈ Finset.univ.filter (fun ei : Fin m ↦ ¬v ∈ npWPartA inst hC ei),
        ∑ s : Fin P.K,
          ((r ((projW X ∩ npWPartA inst hC ei).card +
              (projS X ∩ npSPartA P n m ei s).card) : ℝ) -
           (r ((projW X' ∩ npWPartA inst hC ei).card +
              (projS X ∩ npSPartA P n m ei s).card) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun ei hei ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      have hv_not : v ∉ npWPartA inst hC ei := (Finset.mem_filter.mp hei).2
      have hinter : projW X' ∩ npWPartA inst hC ei = projW X ∩ npWPartA inst hC ei := by
        rw [hprojW']
        ext u
        simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨fun h ↦ hv_not (h ▸ h2), h1⟩, h2⟩⟩
      rw [hinter, sub_self]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun ei hei ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hv_in : v ∈ npWPartA inst hC ei := (Finset.mem_filter.mp hei).2
    have hmem : v ∈ projW X ∩ npWPartA inst hC ei := Finset.mem_inter.mpr ⟨hv, hv_in⟩
    have hinter : projW X' ∩ npWPartA inst hC ei = (projW X ∩ npWPartA inst hC ei).erase v := by
      rw [hprojW']; ext u; simp [Finset.mem_erase]
    have hcard : (projW X' ∩ npWPartA inst hC ei).card =
        (projW X ∩ npWPartA inst hC ei).card - 1 := by
      rw [hinter, Finset.card_erase_of_mem hmem]
    have hpos : 1 ≤ (projW X ∩ npWPartA inst hC ei).card := Finset.card_pos.mpr ⟨v, hmem⟩
    have hsub : (projW X' ∩ npWPartA inst hC ei).card + (projS X ∩ npSPartA P n m ei s).card =
        ((projW X ∩ npWPartA inst hC ei).card + (projS X ∩ npSPartA P n m ei s).card) - 1 := by
      omega
    rw [hsub]
    rw [deltaQ_eq]; push_cast
    rfl
  · rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hzero : ∑ u ∈ Finset.univ.erase v, ∑ s : Fin (P.K * P.b),
        ((r ((if u ∈ projW X then 1 else 0) + (projS X ∩ npSPartB P n m u s).card) : ℝ) -
         (r ((if u ∈ projW X' then 1 else 0) + (projS X ∩ npSPartB P n m u s).card) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      have hne : u ≠ v := (Finset.mem_erase.mp hu).1
      have hiff : u ∈ projW X' ↔ u ∈ projW X := by rw [hprojW', Finset.mem_erase]; simp [hne]
      simp [hiff]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hv_not : v ∉ projW (X \ {Sum.inl v}) := by
      change v ∉ projW X'; rw [hprojW']; exact Finset.notMem_erase v _
    simp only [hv, hv_not, ↓reduceIte, zero_add]
    rw [deltaQ_eq]
    have h1 : 1 + (projS X ∩ npSPartB P n m v s).card - 1 =
        (projS X ∩ npSPartB P n m v s).card := by omega
    rw [h1]
    push_cast
    rfl

/-- **Lemma `lem:enough`** (`main.tex:801–821`): for an optimal subhypergraph `O` of
`swampOfCubic` and any `v ∈ O ∩ W`, at least `K` of the `E_2'` hyperedges attached to `v`
contain a vertex of `O ∩ S` (and hence `O ∩ S` contains at least `K` vertices attached to `v`). -/
theorem lem_enough (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r) (P : NPHardParams k r)
    (inst : CubicGraphInstance) (hC : inst.IsCubic)
    {O : Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length))}
    (hO : (swampOfCubic k r hr P inst hC).IsOptimal O)
    {v : Fin inst.numVerts} (hv : v ∈ projW O) :
    P.K ≤ (Finset.univ.filter fun s : Fin (P.K * P.b) ↦
      (projS O ∩ npSPartB P inst.numVerts inst.edges.length v s).Nonempty).card := by
  let n := inst.numVerts
  let m := inst.edges.length
  let ℓ := P.ell n m
  let H := swampOfCubic k r hr P inst hC
  have hS_ne : (auxVerts n ℓ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard : (auxVerts n ℓ).card = ℓ := by simp [auxVerts]
    rw [hemp, Finset.card_empty] at hcard
    have := P.two_le_ell hr (m := inst.edges.length) hC.four_le
    dsimp only [ℓ, n, m] at hcard; omega
  have hdensO_ge_beta : (P.beta : ℝ) ≤ H.density O :=
    (swampOfCubic_density_auxVerts_ge_beta k r hr P inst hC).trans (hO.le_density _ hS_ne)
  have hbeta_ge : ((P.K : ℚ) * (P.b : ℚ) * deltaQ r P.i : ℝ) ≤ (P.beta : ℝ) := by
    exact_mod_cast P.beta_ge_K_b_delta hr
  -- First rule out O = {Sum.inl v} so Lemma lem:opt applies to {Sum.inl v} ⊂ O.
  have hss : ({Sum.inl v} : Finset _) ⊂ O := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr (mem_projW.mp hv), fun heq ↦ ?_⟩
    have hscore_sing : H.score ({Sum.inl v} : Finset _) =
        ((P.K * (3 + P.b) : ℕ) : ℝ) * (r 1 : ℝ) := by
      have hsub := score_sub_inl_eq k r hr P inst hC {Sum.inl v} (v := v)
        (by simp [projW])
      have hemp : ({Sum.inl v} : Finset (Fin n ⊕ Fin ℓ)) \ {Sum.inl v} = ∅ :=
        Finset.sdiff_self _
      have h0 : H.score ∅ = 0 := by
        rw [SwampHypergraph.score_eq_sum]; simp [H, swampOfCubic, hr.zero]
      rw [hemp, h0, sub_zero] at hsub
      rw [hsub]
      have hprojS0 : projS ({Sum.inl v} : Finset (Fin n ⊕ Fin ℓ)) = ∅ := by
        ext s; simp [projS]
      have hprojW0 : projW ({Sum.inl v} : Finset (Fin n ⊕ Fin ℓ)) = {v} := by
        ext u; simp [projW]
      rw [hprojS0, hprojW0]
      have htermA : ∀ ei ∈ Finset.univ.filter (fun ei : Fin m ↦ v ∈ npWPartA inst hC ei),
          ∑ s : Fin P.K,
            (deltaQ r (({v} ∩ npWPartA inst hC ei).card + (∅ ∩ npSPartA P n m ei s).card) : ℝ) =
          (P.K : ℝ) * (r 1 : ℝ) := by
        intro ei hei
        have hv_in : v ∈ npWPartA inst hC ei := (Finset.mem_filter.mp hei).2
        have hinter : ({v} ∩ npWPartA inst hC ei).card = 1 := by
          rw [Finset.singleton_inter_of_mem hv_in, Finset.card_singleton]
        simp only [hinter, Finset.empty_inter, Finset.card_empty, add_zero, deltaQ_eq,
          Nat.sub_self, hr.zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [Finset.sum_congr rfl htermA, Finset.sum_const, card_incident_npWPartA inst hC v,
        nsmul_eq_mul]
      have htermB : ∑ s : Fin (P.K * P.b),
          (deltaQ r (1 + (∅ ∩ npSPartB P n m v s).card) : ℝ) =
          ((P.K * P.b : ℕ) : ℝ) * (r 1 : ℝ) := by
        simp only [Finset.empty_inter, Finset.card_empty, add_zero, deltaQ_eq, Nat.sub_self,
          hr.zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [htermB]
      push_cast; ring
    have hdens_sing : H.density O = ((P.K * (3 + P.b) : ℕ) : ℝ) * (r 1 : ℝ) := by
      rw [← heq]; rw [SwampHypergraph.density_eq_div]; rw [hscore_sing, Finset.card_singleton]; simp
    have hlt_q : (P.K : ℚ) * (3 + (P.b : ℚ)) * r 1 < (P.K : ℚ) * (P.b : ℚ) * deltaQ r P.i := by
      have hKpos : (0 : ℚ) < (P.K : ℚ) := Nat.cast_pos.mpr (P.one_le_K hr)
      have hb := P.b_mul_ge
      have hΔ := P.maxDelta_gt_r1
      have h1 : 3 * r 1 < (P.b : ℚ) * (deltaQ r P.i - r 1) := by linarith
      nlinarith
    have hlt : ((P.K * (3 + P.b) : ℕ) : ℝ) * (r 1 : ℝ) <
        ((P.K : ℚ) * (P.b : ℚ) * deltaQ r P.i : ℝ) := by
      have : ((P.K * (3 + P.b) : ℕ) : ℚ) * r 1 < (P.K : ℚ) * (P.b : ℚ) * deltaQ r P.i := by
        push_cast; linarith
      exact_mod_cast this
    linarith
  -- Apply Lemma lem:opt to X = {Sum.inl v} ⊂ O.
  have hmarg : (H.score O - H.score (O \ {Sum.inl v})) / (({Sum.inl v} : Finset _).card : ℝ) ≥
      H.density O :=
    H.sub_marginal_ge_density_of_isOptimal hO (Finset.singleton_nonempty _) hss
  rw [Finset.card_singleton, Nat.cast_one, div_one] at hmarg
  -- Upper bound H.score O - H.score (O \ {Sum.inl v}) in terms of x.
  let nonempSet := Finset.univ.filter fun s : Fin (P.K * P.b) ↦
    (projS O ∩ npSPartB P n m v s).Nonempty
  let empSet := Finset.univ.filter fun s : Fin (P.K * P.b) ↦
    ¬(projS O ∩ npSPartB P n m v s).Nonempty
  have hsplit_card : nonempSet.card + empSet.card = P.K * P.b := by
    have hdisj : Disjoint nonempSet empSet :=
      Finset.disjoint_filter_filter_not Finset.univ _ _
    have hunion : nonempSet ∪ empSet = Finset.univ :=
      Finset.filter_union_filter_not_eq _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hupper : H.score O - H.score (O \ {Sum.inl v}) ≤
      (empSet.card : ℝ) * (r 1 : ℝ) +
        ((3 * P.K + nonempSet.card : ℕ) : ℝ) * (maxDeltaQ k r : ℝ) := by
    rw [score_sub_inl_eq k r hr P inst hC O hv]
    have hA_le : (∑ ei ∈ Finset.univ.filter (fun ei : Fin m ↦ v ∈ npWPartA inst hC ei),
        ∑ s : Fin P.K,
          (deltaQ r ((projW O ∩ npWPartA inst hC ei).card +
            (projS O ∩ npSPartA P n m ei s).card) : ℝ)) ≤
        ((3 * P.K : ℕ) : ℝ) * (maxDeltaQ k r : ℝ) := by
      have hterm : ∀ ei ∈ Finset.univ.filter (fun ei : Fin m ↦ v ∈ npWPartA inst hC ei),
          (∑ s : Fin P.K,
            (deltaQ r ((projW O ∩ npWPartA inst hC ei).card +
              (projS O ∩ npSPartA P n m ei s).card) : ℝ)) ≤
          (P.K : ℝ) * (maxDeltaQ k r : ℝ) := by
        intro ei hei
        have hv_in : v ∈ npWPartA inst hC ei := (Finset.mem_filter.mp hei).2
        have hpos : 1 ≤ (projW O ∩ npWPartA inst hC ei).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hv_in⟩⟩
        have hle2 : (projW O ∩ npWPartA inst hC ei).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (card_npWPartA inst hC ei).le
        calc _ ≤ ∑ _s : Fin P.K, (maxDeltaQ k r : ℝ) := Finset.sum_le_sum fun s _ ↦ by
              have hs_le : (projS O ∩ npSPartA P n m ei s).card ≤ P.j - 1 :=
                (Finset.card_le_card Finset.inter_subset_right).trans (card_npSPartA P n m ei s).le
              exact_mod_cast deltaQ_le_maxDeltaQ (k := k) (r := r) (by omega)
                (by have := P.hj1; have := P.hjk; omega)
          _ = (P.K : ℝ) * (maxDeltaQ k r : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc _ ≤ ∑ _ei ∈ Finset.univ.filter (fun ei : Fin m ↦ v ∈ npWPartA inst hC ei),
              (P.K : ℝ) * (maxDeltaQ k r : ℝ) := Finset.sum_le_sum hterm
        _ = ((3 * P.K : ℕ) : ℝ) * (maxDeltaQ k r : ℝ) := by
          rw [Finset.sum_const, card_incident_npWPartA inst hC v, nsmul_eq_mul]
          push_cast; ring
    have hB_le : (∑ s : Fin (P.K * P.b),
        (deltaQ r (1 + (projS O ∩ npSPartB P n m v s).card) : ℝ)) ≤
        (empSet.card : ℝ) * (r 1 : ℝ) + (nonempSet.card : ℝ) * (maxDeltaQ k r : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun s : Fin (P.K * P.b) ↦ (projS O ∩ npSPartB P n m v s).Nonempty)]
      rw [add_comm]
      refine add_le_add ?_ ?_
      · have heq : ∀ s ∈ empSet,
            (deltaQ r (1 + (projS O ∩ npSPartB P n m v s).card) : ℝ) = (r 1 : ℝ) := by
          intro s hs
          have h0 : (projS O ∩ npSPartB P n m v s).card = 0 := by
            rw [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hs).2, Finset.card_empty]
          simp [h0, deltaQ_eq, hr.zero]
        rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
      · calc _ ≤ ∑ _s ∈ nonempSet, (maxDeltaQ k r : ℝ) := Finset.sum_le_sum fun s _ ↦ by
              have hs_le : (projS O ∩ npSPartB P n m v s).card ≤ P.i - 1 :=
                (Finset.card_le_card Finset.inter_subset_right).trans (card_npSPartB P n m v s).le
              exact_mod_cast deltaQ_le_maxDeltaQ (k := k) (r := r) (by omega)
                (by have := P.hi2; have := P.hik; omega)
          _ = (nonempSet.card : ℝ) * (maxDeltaQ k r : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    dsimp only [n, m] at hA_le hB_le
    push_cast at hA_le hB_le ⊢
    linarith
  -- Combine lower and upper bounds to deduce P.K ≤ nonempSet.card.
  have hcomb : ((P.K : ℚ) * (P.b : ℚ) * deltaQ r P.i : ℝ) ≤
      (empSet.card : ℝ) * (r 1 : ℝ) +
        ((3 * P.K + nonempSet.card : ℕ) : ℝ) * (maxDeltaQ k r : ℝ) := by linarith
  have hdiff_pos : (0 : ℝ) < (maxDeltaQ k r : ℝ) - (r 1 : ℝ) := by
    exact_mod_cast sub_pos.mpr P.maxDelta_gt_r1
  have hb_real : (4 * (maxDeltaQ k r : ℝ) - (r 1 : ℝ)) ≤
      (P.b : ℝ) * ((deltaQ r P.i : ℝ) - (r 1 : ℝ)) := by exact_mod_cast P.b_mul_ge
  have hKnn : (0 : ℝ) ≤ (P.K : ℝ) := Nat.cast_nonneg _
  have hcast_split : (empSet.card : ℝ) = (P.K : ℝ) * (P.b : ℝ) - (nonempSet.card : ℝ) := by
    have : (nonempSet.card : ℝ) + (empSet.card : ℝ) = (P.K : ℝ) * (P.b : ℝ) := by
      exact_mod_cast hsplit_card
    linarith
  have hmul_le : (P.K : ℝ) * ((maxDeltaQ k r : ℝ) - (r 1 : ℝ)) ≤
      (nonempSet.card : ℝ) * ((maxDeltaQ k r : ℝ) - (r 1 : ℝ)) := by
    have hKb : (P.K : ℝ) * (4 * (maxDeltaQ k r : ℝ) - (r 1 : ℝ)) ≤
        (P.K : ℝ) * ((P.b : ℝ) * ((deltaQ r P.i : ℝ) - (r 1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hb_real hKnn
    push_cast at hcomb
    rw [hcast_split] at hcomb
    linarith
  have hle_real : (P.K : ℝ) ≤ (nonempSet.card : ℝ) :=
    le_of_mul_le_mul_right hmul_le hdiff_pos
  exact_mod_cast hle_real

/-! ### Lemma `lem:bound` (`main.tex:823–842`) -/

/-- **Lemma `lem:bound`** (`main.tex:823–842`): for an optimal subhypergraph `O` of `swampOfCubic`,
`f_2(O) ≤ R · (3 + b) · |O ∩ S|`. -/
theorem lem_bound (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r) (P : NPHardParams k r)
    (inst : CubicGraphInstance) (hC : inst.IsCubic)
    {O : Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length))}
    (hO : (swampOfCubic k r hr P inst hC).IsOptimal O) :
    npScore2 k r P inst hC O ≤
      (maxRewardQ k r : ℝ) * (3 + (P.b : ℝ)) * ((projS O).card : ℝ) := by
  let n := inst.numVerts
  let m := inst.edges.length
  let ℓ := P.ell n m
  -- Partition active E_2 edges into Y (meeting O ∩ W) and Z (disjoint from O ∩ W, meeting O ∩ S).
  let YA := Finset.univ.filter fun p : Fin m × Fin P.K ↦ (projW O ∩ npWPartA inst hC p.1).Nonempty
  let ZA := Finset.univ.filter fun p : Fin m × Fin P.K ↦
    ¬(projW O ∩ npWPartA inst hC p.1).Nonempty ∧ (projS O ∩ npSPartA P n m p.1 p.2).Nonempty
  let YB := Finset.univ.filter fun p : Fin n × Fin (P.K * P.b) ↦ p.1 ∈ projW O
  let ZB := Finset.univ.filter fun p : Fin n × Fin (P.K * P.b) ↦
    p.1 ∉ projW O ∧ (projS O ∩ npSPartB P n m p.1 p.2).Nonempty
  -- Bound npScore2 by R * (|YA| + |ZA| + |YB| + |ZB|).
  have hscore_le : npScore2 k r P inst hC O ≤
      (maxRewardQ k r : ℝ) * ((YA.card + ZA.card + YB.card + ZB.card : ℕ) : ℝ) := by
    unfold npScore2
    have hA_le : (∑ p : Fin m × Fin P.K,
        (r ((projW O ∩ npWPartA inst hC p.1).card +
            (projS O ∩ npSPartA P n m p.1 p.2).card) : ℝ)) ≤
        (maxRewardQ k r : ℝ) * ((YA.card + ZA.card : ℕ) : ℝ) := by
      have hpoint : ∀ p : Fin m × Fin P.K,
          (r ((projW O ∩ npWPartA inst hC p.1).card +
              (projS O ∩ npSPartA P n m p.1 p.2).card) : ℝ) ≤
          if p ∈ YA ∪ ZA then (maxRewardQ k r : ℝ) else 0 := by
        intro p
        by_cases hp : p ∈ YA ∪ ZA
        · simp only [hp, ↓reduceIte, maxRewardQ_eq]
          have hle : (projW O ∩ npWPartA inst hC p.1).card +
              (projS O ∩ npSPartA P n m p.1 p.2).card ≤ k := by
            have h1 : (projW O ∩ npWPartA inst hC p.1).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_right).trans
                (card_npWPartA inst hC p.1).le
            have h2 : (projS O ∩ npSPartA P n m p.1 p.2).card ≤ P.j - 1 :=
              (Finset.card_le_card Finset.inter_subset_right).trans
                (card_npSPartA P n m p.1 p.2).le
            have := P.hj1; have := P.hjk; omega
          exact_mod_cast hr.mono _ k hle le_rfl
        · simp only [hp, ↓reduceIte]
          have hnotY : ¬(projW O ∩ npWPartA inst hC p.1).Nonempty := by
            intro h
            exact hp (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          have hnotZ : ¬(projS O ∩ npSPartA P n m p.1 p.2).Nonempty := by
            intro h
            exact hp (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotY, h⟩))
          rw [Finset.not_nonempty_iff_eq_empty.mp hnotY, Finset.not_nonempty_iff_eq_empty.mp hnotZ]
          simp [hr.zero]
      have hdisj : Disjoint YA ZA := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
      calc _ ≤ ∑ p : Fin m × Fin P.K, if p ∈ YA ∪ ZA then (maxRewardQ k r : ℝ) else 0 :=
            Finset.sum_le_sum fun p _ ↦ hpoint p
        _ = ((YA ∪ ZA).card : ℝ) * (maxRewardQ k r : ℝ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
        _ = (maxRewardQ k r : ℝ) * ((YA.card + ZA.card : ℕ) : ℝ) := by
          rw [Finset.card_union_of_disjoint hdisj, mul_comm]
    have hB_le : (∑ p : Fin n × Fin (P.K * P.b),
        (r ((if p.1 ∈ projW O then 1 else 0) +
            (projS O ∩ npSPartB P n m p.1 p.2).card) : ℝ)) ≤
        (maxRewardQ k r : ℝ) * ((YB.card + ZB.card : ℕ) : ℝ) := by
      have hpoint : ∀ p : Fin n × Fin (P.K * P.b),
          (r ((if p.1 ∈ projW O then 1 else 0) +
              (projS O ∩ npSPartB P n m p.1 p.2).card) : ℝ) ≤
          if p ∈ YB ∪ ZB then (maxRewardQ k r : ℝ) else 0 := by
        intro p
        by_cases hp : p ∈ YB ∪ ZB
        · simp only [hp, ↓reduceIte, maxRewardQ_eq]
          have h2 : (projS O ∩ npSPartB P n m p.1 p.2).card ≤ P.i - 1 :=
            (Finset.card_le_card Finset.inter_subset_right).trans
              (card_npSPartB P n m p.1 p.2).le
          have hle : (if p.1 ∈ projW O then 1 else 0) +
              (projS O ∩ npSPartB P n m p.1 p.2).card ≤ k := by
            have := P.hi2; have := P.hik; split_ifs <;> omega
          exact_mod_cast hr.mono _ k hle le_rfl
        · simp only [hp, ↓reduceIte]
          have hnotY : p.1 ∉ projW O := by
            intro h
            exact hp (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          have hnotZ : ¬(projS O ∩ npSPartB P n m p.1 p.2).Nonempty := by
            intro h
            exact hp (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotY, h⟩))
          simp only [hnotY, ↓reduceIte, Finset.not_nonempty_iff_eq_empty.mp hnotZ]
          simp [hr.zero]
      have hdisj : Disjoint YB ZB := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
      calc _ ≤ ∑ p : Fin n × Fin (P.K * P.b), if p ∈ YB ∪ ZB then (maxRewardQ k r : ℝ) else 0 :=
            Finset.sum_le_sum fun p _ ↦ hpoint p
        _ = ((YB ∪ ZB).card : ℝ) * (maxRewardQ k r : ℝ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
        _ = (maxRewardQ k r : ℝ) * ((YB.card + ZB.card : ℕ) : ℝ) := by
          rw [Finset.card_union_of_disjoint hdisj, mul_comm]
    dsimp only [n, m] at hA_le hB_le
    push_cast at hA_le hB_le ⊢
    linarith
  -- Bound |YA| + |YB| ≤ (3 + b) * K * |O ∩ W|.
  have hYA_le : YA.card ≤ 3 * P.K * (projW O).card := by
    have hYA_eq : YA.card =
        (Finset.univ.filter fun ei : Fin m ↦
          (projW O ∩ npWPartA inst hC ei).Nonempty).card * P.K := by
      have hprod : YA = (Finset.univ.filter fun ei : Fin m ↦
          (projW O ∩ npWPartA inst hC ei).Nonempty) ×ˢ (Finset.univ : Finset (Fin P.K)) := by
        ext ⟨ei, s⟩; simp [YA]
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hE_le : (Finset.univ.filter fun ei : Fin m ↦
        (projW O ∩ npWPartA inst hC ei).Nonempty).card ≤ 3 * (projW O).card := by
      calc (Finset.univ.filter fun ei : Fin m ↦ (projW O ∩ npWPartA inst hC ei).Nonempty).card
          ≤ ∑ ei : Fin m, (projW O ∩ npWPartA inst hC ei).card := by
            rw [Finset.card_filter]
            refine Finset.sum_le_sum fun ei _ ↦ ?_
            split_ifs with h
            · exact h.card_pos
            · exact Nat.zero_le _
        _ = 3 * (projW O).card := by
            have hrew : ∀ ei : Fin m,
                (projW O ∩ npWPartA inst hC ei).card =
                  ∑ u ∈ projW O, if u ∈ npWPartA inst hC ei then 1 else 0 := by
              intro ei
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1
            simp_rw [hrew]
            rw [Finset.sum_comm]
            have hdeg : ∀ u ∈ projW O,
                (∑ ei : Fin m, if u ∈ npWPartA inst hC ei then 1 else 0) = 3 := by
              intro u _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              exact card_incident_npWPartA inst hC u
            rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm]
    calc YA.card = _ * P.K := hYA_eq
      _ ≤ (3 * (projW O).card) * P.K := Nat.mul_le_mul_right P.K hE_le
      _ = 3 * P.K * (projW O).card := by ring
  have hYB_eq : YB.card = P.K * P.b * (projW O).card := by
    have hprod : YB = projW O ×ˢ (Finset.univ : Finset (Fin (P.K * P.b))) := by
      ext ⟨u, s⟩; simp [YB]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  -- Define disjoint subsets S_YB, S_ZA, S_ZB of projS O to bound K * |O ∩ W| + |ZA| + |ZB| ≤ d.
  let S_YB : Finset (Fin ℓ) := YB.biUnion fun p ↦ projS O ∩ npSPartB P n m p.1 p.2
  let S_ZA : Finset (Fin ℓ) := ZA.biUnion fun p ↦ projS O ∩ npSPartA P n m p.1 p.2
  let S_ZB : Finset (Fin ℓ) := ZB.biUnion fun p ↦ projS O ∩ npSPartB P n m p.1 p.2
  have hS_YB_card : P.K * (projW O).card ≤ S_YB.card := by
    rw [Finset.card_biUnion]
    · have hprod : YB = projW O ×ˢ (Finset.univ : Finset (Fin (P.K * P.b))) := by
        ext ⟨u, s⟩; simp [YB]
      rw [hprod, Finset.sum_product]
      calc P.K * (projW O).card = ∑ _v ∈ projW O, P.K := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ projW O, ∑ s : Fin (P.K * P.b),
              (projS O ∩ npSPartB P n m v s).card := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hen := lem_enough k r hr P inst hC hO hv
            calc P.K ≤ (Finset.univ.filter fun s : Fin (P.K * P.b) ↦
                  (projS O ∩ npSPartB P n m v s).Nonempty).card := hen
              _ = ∑ s : Fin (P.K * P.b),
                    if (projS O ∩ npSPartB P n m v s).Nonempty then 1 else 0 :=
                  Finset.card_filter _ _
              _ ≤ ∑ s : Fin (P.K * P.b), (projS O ∩ npSPartB P n m v s).card := by
                  refine Finset.sum_le_sum fun s _ ↦ ?_
                  split_ifs with h
                  · exact h.card_pos
                  · exact Nat.zero_le _
    · intro p₁ _ p₂ _ hne
      rw [Function.onFun]
      exact (disjoint_npSPartB P n m hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hS_ZA_card : ZA.card ≤ S_ZA.card := by
    rw [Finset.card_biUnion]
    · calc ZA.card = ∑ _p ∈ ZA, 1 := by simp
        _ ≤ ∑ p ∈ ZA, (projS O ∩ npSPartA P n m p.1 p.2).card :=
          Finset.sum_le_sum fun p hp ↦ (Finset.mem_filter.mp hp).2.2.card_pos
    · intro p₁ _ p₂ _ hne
      rw [Function.onFun]
      exact (disjoint_npSPartA P n m hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hS_ZB_card : ZB.card ≤ S_ZB.card := by
    rw [Finset.card_biUnion]
    · calc ZB.card = ∑ _p ∈ ZB, 1 := by simp
        _ ≤ ∑ p ∈ ZB, (projS O ∩ npSPartB P n m p.1 p.2).card :=
          Finset.sum_le_sum fun p hp ↦ (Finset.mem_filter.mp hp).2.2.card_pos
    · intro p₁ _ p₂ _ hne
      rw [Function.onFun]
      exact (disjoint_npSPartB P n m hne).mono Finset.inter_subset_right Finset.inter_subset_right
  -- Pairwise disjointness of S_YB, S_ZA, S_ZB inside projS O.
  have hd_YB_ZA : Disjoint S_YB S_ZA := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨p1, _, hx1'⟩ := Finset.mem_biUnion.mp hx1
    obtain ⟨p2, _, hx2'⟩ := Finset.mem_biUnion.mp hx2
    exact Finset.disjoint_left.mp (disjoint_npSPartA_npSPartB P n m p2.1 p2.2 p1.1 p1.2)
      (Finset.mem_inter.mp hx2').2 (Finset.mem_inter.mp hx1').2
  have hd_YB_ZB : Disjoint S_YB S_ZB := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨p1, hp1, hx1'⟩ := Finset.mem_biUnion.mp hx1
    obtain ⟨p2, hp2, hx2'⟩ := Finset.mem_biUnion.mp hx2
    have hne : p1 ≠ p2 := by
      intro h; subst h
      exact (Finset.mem_filter.mp hp2).2.1 (Finset.mem_filter.mp hp1).2
    exact Finset.disjoint_left.mp (disjoint_npSPartB P n m hne)
      (Finset.mem_inter.mp hx1').2 (Finset.mem_inter.mp hx2').2
  have hd_ZA_ZB : Disjoint S_ZA S_ZB := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨p1, _, hx1'⟩ := Finset.mem_biUnion.mp hx1
    obtain ⟨p2, _, hx2'⟩ := Finset.mem_biUnion.mp hx2
    exact Finset.disjoint_left.mp (disjoint_npSPartA_npSPartB P n m p1.1 p1.2 p2.1 p2.2)
      (Finset.mem_inter.mp hx1').2 (Finset.mem_inter.mp hx2').2
  have hsub_S : S_YB ∪ (S_ZA ∪ S_ZB) ⊆ projS O := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hx1; exact (Finset.mem_inter.mp h).1
    · rcases Finset.mem_union.mp hx2 with hx2a | hx2b
      · obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hx2a; exact (Finset.mem_inter.mp h).1
      · obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hx2b; exact (Finset.mem_inter.mp h).1
  have hS_sum_le : S_YB.card + S_ZA.card + S_ZB.card ≤ (projS O).card := by
    have h1 := Finset.card_le_card hsub_S
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_YB_ZA, hd_YB_ZB⟩),
      Finset.card_union_of_disjoint hd_ZA_ZB] at h1
    omega
  -- Combine all cardinal bounds in ℕ.
  have hnat_bound : YA.card + ZA.card + YB.card + ZB.card ≤ (3 + P.b) * (projS O).card := by
    have h1 : YA.card + YB.card ≤ (3 + P.b) * (P.K * (projW O).card) := by nlinarith
    have h2 : (3 + P.b) * (P.K * (projW O).card) + ZA.card + ZB.card ≤
        (3 + P.b) * (S_YB.card + S_ZA.card + S_ZB.card) := by nlinarith
    have h3 : (3 + P.b) * (S_YB.card + S_ZA.card + S_ZB.card) ≤ (3 + P.b) * (projS O).card :=
      Nat.mul_le_mul_left _ hS_sum_le
    omega
  have hRnn : (0 : ℝ) ≤ (maxRewardQ k r : ℝ) := by exact_mod_cast le_of_lt (P.maxReward_pos hr)
  have hcast : ((YA.card + ZA.card + YB.card + ZB.card : ℕ) : ℝ) ≤
      (3 + (P.b : ℝ)) * ((projS O).card : ℝ) := by exact_mod_cast hnat_bound
  calc npScore2 k r P inst hC O
      ≤ (maxRewardQ k r : ℝ) * ((YA.card + ZA.card + YB.card + ZB.card : ℕ) : ℝ) := hscore_le
    _ ≤ (maxRewardQ k r : ℝ) * ((3 + (P.b : ℝ)) * ((projS O).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcast hRnn
    _ = (maxRewardQ k r : ℝ) * (3 + (P.b : ℝ)) * ((projS O).card : ℝ) := by ring


theorem npSIdxA_val {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    (ei : Fin m) (s : Fin P.K) (t : Fin (P.j - 1)) :
    (npSIdxA P n m ei s t).val = (ei.val * P.K + s.val) * (P.j - 1) + t.val := by rfl

theorem npSIdxB_val {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    (u : Fin n) (s : Fin (P.K * P.b)) (t : Fin (P.i - 1)) :
    (npSIdxB P n m u s t).val =
      m * P.K * (P.j - 1) + (u.val * (P.K * P.b) + s.val) * (P.i - 1) + t.val := by rfl

theorem npSPartA_eq {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    (ei : Fin m) (s : Fin P.K) :
    npSPartA P n m ei s = Finset.univ.image (npSIdxA P n m ei s) := by rfl

theorem npSPartB_eq {k : ℕ} {r : ℕ → ℚ} (P : NPHardParams k r) (n m : ℕ)
    (u : Fin n) (s : Fin (P.K * P.b)) :
    npSPartB P n m u s = Finset.univ.image (npSIdxB P n m u s) := by rfl

theorem npWPartA_eq (inst : CubicGraphInstance) (hC : inst.IsCubic)
    (ei : Fin inst.edges.length) :
    npWPartA inst hC ei =
      {⟨(inst.edges[ei.val]).1, lt_trans (hC.edges_valid _ (List.getElem_mem ei.isLt)).1
          (hC.edges_valid _ (List.getElem_mem ei.isLt)).2⟩,
       ⟨(inst.edges[ei.val]).2, (hC.edges_valid _ (List.getElem_mem ei.isLt)).2⟩} := by rfl

theorem projW_eq {n ℓ : ℕ} (X : Finset (Fin n ⊕ Fin ℓ)) :
    projW X = Finset.univ.filter (fun u ↦ Sum.inl u ∈ X) := by rfl

theorem projS_eq {n ℓ : ℕ} (X : Finset (Fin n ⊕ Fin ℓ)) :
    projS X = Finset.univ.filter (fun s ↦ Sum.inr s ∈ X) := by rfl

theorem auxVerts_eq (n ℓ : ℕ) :
    auxVerts n ℓ = Finset.univ.map Function.Embedding.inr := by rfl

theorem npScore2_eq (k : ℕ) (r : ℕ → ℚ) (P : NPHardParams k r) (inst : CubicGraphInstance)
    (hC : inst.IsCubic)
    (X : Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length))) :
    npScore2 k r P inst hC X =
      (∑ p : Fin inst.edges.length × Fin P.K,
          (r ((projW X ∩ npWPartA inst hC p.1).card +
              (projS X ∩ npSPartA P inst.numVerts inst.edges.length p.1 p.2).card) : ℝ)) +
        (∑ p : Fin inst.numVerts × Fin (P.K * P.b),
          (r ((if p.1 ∈ projW X then 1 else 0) +
              (projS X ∩ npSPartB P inst.numVerts inst.edges.length p.1 p.2).card) : ℝ)) := by rfl

end Papers.arxiv_2506_12998
