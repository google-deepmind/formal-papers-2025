module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric M. Schmid Jr., Fernando Tohmé, and
   William Chin, "Sheaf Subcategories of Quiver Representations", arXiv:2510.23580,
   https://arxiv.org/abs/2510.23580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
# Quivers, Paths, and Roots

Formalizes Section 2 of Schmid–Tohmé–Chin (`arXiv:2510.23580`), together with the vertex-set
combinatorics of paths used in Section 6:
- `roots`: the set $r(Q)$ of root vertices (vertices with no incoming arrows).
- `roots_nonempty` (Lemma 2.1): every nonempty finite acyclic quiver has at
  least one root.
- `wellFounded_incoming` and `dist` (Definition 2.2): distance from the roots
  defined recursively by $\mathrm{dist}(v) = 0$ on roots and
  $\mathrm{dist}(v) = 1 + \max \{ \mathrm{dist}(u) \mid u \to v \}$ otherwise, together with
  strict monotonicity along arrows and paths and the characterization $\mathrm{dist}(v) = 0 \iff
  v \in r(Q)$.
- `preTargetVertices` ($V^{\circ}(f)$ from Section 6.1) and `strictInteriorVertices` (vertices
  strictly between source and target, used in Section 6.3).
-/

namespace Papers.arxiv_2510_23580

public section

open Quiver TauCeti

universe u v

section RootsAndDistance

variable {Q : Type u} [Quiver.{v} Q]

/-- The set $r(Q)$ of roots of a quiver $Q$: vertices with no incoming arrows
(`sheaf-subcategories-quiver-representations.tex`, line 218). -/
@[expose] def roots (Q : Type u) [Quiver.{v} Q] : Set Q :=
  { r : Q | ∀ u : Q, IsEmpty (u ⟶ r) }

@[simp]
theorem mem_roots_iff {r : Q} : r ∈ roots Q ↔ ∀ u : Q, IsEmpty (u ⟶ r) :=
  Iff.rfl

theorem not_mem_roots_iff {v : Q} : v ∉ roots Q ↔ ∃ u : Q, Nonempty (u ⟶ v) := by
  simp [roots]

/-- In a quiver, the only path ending at a root $r \in r(Q)$ has source $r$. -/
theorem eq_of_path_to_root {u r : Q} (hr : r ∈ roots Q) (p : Path u r) : u = r := by
  cases p with
  | nil => rfl
  | cons _ a => exact False.elim ((hr _).false a)

/-- The only endopath at a root $r \in r(Q)$ is the empty path `Path.nil`. -/
theorem path_to_root_eq_nil {r : Q} (hr : r ∈ roots Q) (p : Path r r) : p = Path.nil := by
  cases p with
  | nil => rfl
  | cons _ a => exact False.elim ((hr _).false a)

/-- Predecessor relation $u \prec v$ given by existence of an arrow $u \to v$ in $Q$. -/
@[expose] def IncomingRel (Q : Type u) [Quiver.{v} Q] (u v : Q) : Prop :=
  Nonempty (u ⟶ v)

private theorem acc_incoming_of_length_le (n : ℕ) :
    ∀ (v : Q), (∀ (w : Q) (p : Path w v), p.length ≤ n) → Acc (IncomingRel Q) v := by
  induction n with
  | zero =>
    intro v hv
    refine Acc.intro v fun u ⟨a⟩ ↦ ?_
    have hlen := hv u a.toPath
    simp at hlen
  | succ m ih =>
    intro v hv
    refine Acc.intro v fun u ⟨a⟩ ↦ ih u fun w q ↦ ?_
    have hlen := hv w (q.cons a)
    simp at hlen
    omega

/-- On a finite acyclic quiver $Q$, the incoming-arrow relation $u \prec v$ is well-founded
(Definition 2.2, lines 257–260: there is no infinite descending chain of predecessors). -/
theorem wellFounded_incoming [Finite Q] (hQ : Quiver.IsAcyclic Q) :
    WellFounded (IncomingRel Q) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  refine ⟨fun v ↦ acc_incoming_of_length_le (Fintype.card Q) v fun w p ↦ ?_⟩
  exact Nat.le_of_lt (hQ.length_lt_card p)

/-- Lemma 2.1: if $Q$ is a nonempty finite quiver without cycles, then the
root set $r(Q)$ is nonempty. -/
theorem roots_nonempty [Finite Q] [Nonempty Q] (hQ : Quiver.IsAcyclic Q) :
    (roots Q).Nonempty := by
  obtain ⟨r, -, hr_min⟩ := (wellFounded_incoming hQ).has_min Set.univ Set.univ_nonempty
  exact ⟨r, fun u ↦ ⟨fun a ↦ hr_min u (Set.mem_univ u) ⟨a⟩⟩⟩

/-- Definition 2.2: distance $\mathrm{dist} : Q_0 \to \mathbb{N}$ from the
roots of a finite acyclic quiver $Q$, defined recursively by $\mathrm{dist}(v) = 0$ if $v \in r(Q)$
and $\mathrm{dist}(v) = 1 + \max \{ \mathrm{dist}(u) \mid u \to v \}$ otherwise. -/
noncomputable def dist [Finite Q] (hQ : Quiver.IsAcyclic Q) : Q → ℕ :=
  (wellFounded_incoming hQ).fix fun v rec ↦
    (@Finset.univ { u : Q // IncomingRel Q u v } (Fintype.ofFinite _)).sup
      fun u ↦ 1 + rec u.1 u.2

private theorem dist_unfold [Finite Q] (hQ : Quiver.IsAcyclic Q) (v : Q) :
    dist hQ v =
      (@Finset.univ { u : Q // IncomingRel Q u v } (Fintype.ofFinite _)).sup
        fun u ↦ 1 + dist hQ u.1 :=
  WellFounded.fix_eq (wellFounded_incoming hQ) _ v

/-- At a root $r \in r(Q)$, $\mathrm{dist}(r) = 0$ (Definition 2.2). -/
@[simp]
theorem dist_eq_zero_of_mem_roots [Finite Q] (hQ : Quiver.IsAcyclic Q) {r : Q}
    (hr : r ∈ roots Q) : dist hQ r = 0 := by
  rw [dist_unfold]
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le ?_
  rintro ⟨u, ⟨a⟩⟩ -
  exact False.elim ((hr u).false a)

/-- If $a : u \to v$ is an arrow in $Q$, then $\mathrm{dist}(u) < \mathrm{dist}(v)$
(Definition 2.2, line 257). -/
theorem dist_lt_of_arrow [Finite Q] (hQ : Quiver.IsAcyclic Q) {u v : Q} (a : u ⟶ v) :
    dist hQ u < dist hQ v := by
  rw [dist_unfold hQ v]
  let inst : Fintype { w : Q // IncomingRel Q w v } := Fintype.ofFinite _
  have hle : 1 + dist hQ u ≤
      (@Finset.univ { w : Q // IncomingRel Q w v } inst).sup (fun w ↦ 1 + dist hQ w.1) :=
    Finset.le_sup (f := fun w : { w : Q // IncomingRel Q w v } ↦ 1 + dist hQ w.1)
      (@Finset.mem_univ _ inst ⟨u, ⟨a⟩⟩)
  omega

/-- Along any path $p : u \to v$ of positive length, $\mathrm{dist}(u) < \mathrm{dist}(v)$. -/
theorem dist_lt_of_length_pos [Finite Q] (hQ : Quiver.IsAcyclic Q) {u v : Q}
    {p : Path u v} (hp : 0 < p.length) : dist hQ u < dist hQ v := by
  induction p with
  | nil => simp at hp
  | @cons b c q e ih =>
    cases q with
    | nil => exact dist_lt_of_arrow hQ e
    | cons q' e' =>
      exact Nat.lt_trans (ih (by simp)) (dist_lt_of_arrow hQ e)

/-- Definition 2.2 (line 260): roots are precisely the vertices of distance $0$.
-/
theorem dist_eq_zero_iff_mem_roots [Finite Q] (hQ : Quiver.IsAcyclic Q) {v : Q} :
    dist hQ v = 0 ↔ v ∈ roots Q := by
  refine ⟨fun h0 u ↦ ⟨fun a ↦ ?_⟩, dist_eq_zero_of_mem_roots hQ⟩
  have hlt := dist_lt_of_arrow hQ a
  omega

/-- Explicit recursive formula of Definition 2.2 (lines 251–253): if $v$ is not
a root, then $\mathrm{dist}(v) = 1 + \max \{ \mathrm{dist}(u) \mid u \to v \}$. -/
theorem dist_eq_one_add_sup_of_not_mem_roots [Fintype Q] (hQ : Quiver.IsAcyclic Q) {v : Q}
    [DecidablePred fun u : Q ↦ Nonempty (u ⟶ v)] (hv : v ∉ roots Q) :
    ∃ hne : (Finset.univ.filter fun u : Q ↦ Nonempty (u ⟶ v)).Nonempty,
      dist hQ v = 1 + (Finset.univ.filter fun u : Q ↦ Nonempty (u ⟶ v)).sup' hne (dist hQ) := by
  obtain ⟨u₀, hu₀⟩ := not_mem_roots_iff.mp hv
  have hne : (Finset.univ.filter fun u : Q ↦ Nonempty (u ⟶ v)).Nonempty :=
    ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩⟩
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · rw [dist_unfold hQ v]
    refine Finset.sup_le ?_
    rintro ⟨u, hu⟩ -
    have hmem : u ∈ Finset.univ.filter (fun w : Q ↦ Nonempty (w ⟶ v)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    exact Nat.add_le_add_left (Finset.le_sup' (dist hQ) hmem) 1
  · obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup' hne (dist hQ)
    rw [hsup]
    rcases (Finset.mem_filter.mp hu).2 with ⟨a⟩
    have hlt := dist_lt_of_arrow hQ a
    omega

end RootsAndDistance

section PathInteriors

variable {Q : Type u} [Quiver.{v} Q]

/-- The set $V^{\circ}(f)$ of vertices visited by a path $f : u \to w$ strictly before arriving at
its target $w$ (`sheaf-subcategories-quiver-representations.tex`, Section 6.1, line 657):
$V^{\circ}(1_w) = \varnothing$, and $V^{\circ}(g.\mathrm{cons}\ a) = \{v\} \cup V^{\circ}(g)$ for
$g : u \to v$ and $a : v \to w$. -/
@[expose] def preTargetVertices {u w : Q} (f : Path u w) : Set Q :=
  { x : Q | x ∈ f.toList }

@[simp]
theorem mem_preTargetVertices_iff {u w : Q} {f : Path u w} {x : Q} :
    x ∈ preTargetVertices f ↔ x ∈ f.toList :=
  Iff.rfl

@[simp]
theorem preTargetVertices_nil (w : Q) : preTargetVertices (Path.nil : Path w w) = ∅ := by
  ext x
  simp [preTargetVertices]

@[simp]
theorem preTargetVertices_cons {u v w : Q} (g : Path u v) (a : v ⟶ w) :
    preTargetVertices (g.cons a) = insert v (preTargetVertices g) := by
  ext x
  simp [preTargetVertices]

@[simp]
theorem preTargetVertices_toPath {u w : Q} (a : u ⟶ w) :
    preTargetVertices a.toPath = {u} := by
  ext x
  simp [Quiver.Hom.toPath]

theorem preTargetVertices_comp {u v w : Q} (f : Path u v) (g : Path v w) :
    preTargetVertices (f.comp g) = preTargetVertices g ∪ preTargetVertices f := by
  ext x
  simp [preTargetVertices]

/-- For every path $f : u \to w$ of positive length, its source $u$ belongs to $V^{\circ}(f)$
(Section 6.1, line 658). -/
theorem source_mem_preTargetVertices {u w : Q} {f : Path u w} (hf : 0 < f.length) :
    u ∈ preTargetVertices f := by
  induction f with
  | nil => simp at hf
  | @cons b c g a ih =>
    cases g with
    | nil => simp
    | cons g' a' =>
      rw [preTargetVertices_cons]
      exact Set.mem_insert_of_mem b (ih (by simp))

/-- If $x \in V^{\circ}(f)$ for $f : u \to w$, then $f$ splits as $f = p.\mathrm{comp}\ q$ through
$x : Q$ with $q : x \to w$ of positive length. -/
theorem exists_decomp_of_mem_preTargetVertices {u w x : Q} {f : Path u w}
    (hx : x ∈ preTargetVertices f) :
    ∃ (p : Path u x) (q : Path x w), 0 < q.length ∧ f = p.comp q := by
  induction f with
  | nil => simp at hx
  | @cons b c g a ih =>
    rw [preTargetVertices_cons, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx'
    · exact ⟨g, a.toPath, by simp, rfl⟩
    · obtain ⟨p, q, hq, rfl⟩ := ih hx'
      exact ⟨p, q.cons a, by simp, rfl⟩

/-- Conversely, if $f = p.\mathrm{comp}\ q$ with $q : x \to w$ of positive length, then
$x \in V^{\circ}(f)$. -/
theorem mem_preTargetVertices_of_decomp {u x w : Q} (p : Path u x) {q : Path x w}
    (hq : 0 < q.length) : x ∈ preTargetVertices (p.comp q) := by
  rw [preTargetVertices_comp]
  exact Or.inl (source_mem_preTargetVertices hq)

/-- In an acyclic quiver $Q$, $V^{\circ}(f)$ is literally the set of vertices visited by $f$ other
than its target $w$ (`sheaf-subcategories-quiver-representations.tex`, line 657). -/
theorem preTargetVertices_eq_vertices_diff_target (hQ : Quiver.IsAcyclic Q) {u w : Q}
    (f : Path u w) :
    preTargetVertices f = { x : Q | x ∈ f.vertices ∧ x ≠ w } := by
  induction f with
  | nil =>
    ext x
    simp
  | @cons b c g a ih =>
    ext x
    have hbc : b ≠ c := fun h ↦ by
      subst h
      exact (hQ.isEmpty_hom_self b).false a
    have hc_not : c ∉ preTargetVertices g := by
      intro hc
      obtain ⟨_, q, _, _⟩ := exists_decomp_of_mem_preTargetVertices hc
      exact (hQ.isEmpty_hom_of_path q).false a
    have hverts : (g.cons a).vertices = g.vertices ++ [c] :=
      (Path.vertices_cons g a).trans List.concat_eq_append
    constructor
    · intro hx
      rw [preTargetVertices_cons, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx'
      · refine ⟨?_, hbc⟩
        rw [hverts, List.mem_append]
        exact Or.inl g.end_mem_vertices
      · have hx_ih : x ∈ g.vertices ∧ x ≠ b := by
          simpa [ih] using hx'
        refine ⟨?_, ?_⟩
        · rw [hverts, List.mem_append]
          exact Or.inl hx_ih.1
        · rintro rfl
          exact hc_not hx'
    · rintro ⟨hx_v, hxc⟩
      rw [hverts, List.mem_append, List.mem_singleton] at hx_v
      rcases hx_v with hx_g | rfl
      · by_cases hxb : x = b
        · simp [hxb]
        · rw [preTargetVertices_cons, Set.mem_insert_iff]
          right
          rw [ih]
          exact ⟨hx_g, hxb⟩
      · exact False.elim (hxc rfl)

/-- The set of strict interior vertices of a path $f : u \to w$ (vertices strictly between source
$u$ and target $w$, Definition 6.3, line 729). -/
@[expose] def strictInteriorVertices {u w : Q} (f : Path u w) : Set Q :=
  { x : Q | x ∈ f.toList.dropLast }

@[simp]
theorem strictInteriorVertices_nil (w : Q) :
    strictInteriorVertices (Path.nil : Path w w) = ∅ := by
  ext x
  simp [strictInteriorVertices]

@[simp]
theorem strictInteriorVertices_toPath {u w : Q} (a : u ⟶ w) :
    strictInteriorVertices a.toPath = ∅ := by
  ext x
  simp [strictInteriorVertices, Quiver.Hom.toPath]

theorem strictInteriorVertices_cons_of_length_pos {u v w : Q} {g : Path u v} (hg : 0 < g.length)
    (a : v ⟶ w) :
    strictInteriorVertices (g.cons a) = insert v (strictInteriorVertices g) := by
  have hne : g.toList ≠ [] := by
    cases g with
    | nil => simp at hg
    | cons _ _ => simp
  ext x
  simp [strictInteriorVertices, List.dropLast_cons_of_ne_nil hne]

theorem preTargetVertices_eq_insert_strictInteriorVertices {u w : Q} {f : Path u w}
    (hf : 0 < f.length) :
    preTargetVertices f = insert u (strictInteriorVertices f) := by
  induction f with
  | nil => simp at hf
  | @cons b c g a ih =>
    cases g with
    | nil =>
      ext x
      simp [strictInteriorVertices]
    | cons g' a' =>
      have hg : 0 < (g'.cons a').length := by simp
      rw [preTargetVertices_cons, ih hg, strictInteriorVertices_cons_of_length_pos hg a]
      ext x
      simp [or_left_comm]

/-- In an acyclic quiver $Q$, `strictInteriorVertices f` is precisely the set of vertices of $f$
other than $u$ and $w$ (Definition 6.3, lines 729–730). -/
theorem strictInteriorVertices_eq_vertices_diff_endpoints (hQ : Quiver.IsAcyclic Q) {u w : Q}
    {f : Path u w} (hf : 0 < f.length) :
    strictInteriorVertices f = { x : Q | x ∈ f.vertices ∧ x ≠ u ∧ x ≠ w } := by
  have hu_not : u ∉ strictInteriorVertices f := by
    induction f with
    | nil => simp at hf
    | @cons b c g a ih =>
      cases g with
      | nil => simp [strictInteriorVertices]
      | cons g' a' =>
        have hg : 0 < (g'.cons a').length := by simp
        rw [strictInteriorVertices_cons_of_length_pos hg a, Set.mem_insert_iff]
        rintro (rfl | hu')
        · exact False.elim (hQ.not_length_pos (g'.cons a') hg)
        · exact ih hg hu'
  ext x
  constructor
  · intro hx
    have hx_pre : x ∈ preTargetVertices f := by
      rw [preTargetVertices_eq_insert_strictInteriorVertices hf]
      exact Set.mem_insert_of_mem u hx
    have hx_v : x ∈ f.vertices ∧ x ≠ w := by
      simpa [preTargetVertices_eq_vertices_diff_target hQ f] using hx_pre
    refine ⟨hx_v.1, ?_, hx_v.2⟩
    rintro rfl
    exact hu_not hx
  · rintro ⟨hx_v, hxu, hxw⟩
    have hx_pre : x ∈ preTargetVertices f := by
      rw [preTargetVertices_eq_vertices_diff_target hQ f]
      exact ⟨hx_v, hxw⟩
    rw [preTargetVertices_eq_insert_strictInteriorVertices hf, Set.mem_insert_iff] at hx_pre
    exact hx_pre.resolve_left hxu

end PathInteriors

end

end Papers.arxiv_2510_23580
