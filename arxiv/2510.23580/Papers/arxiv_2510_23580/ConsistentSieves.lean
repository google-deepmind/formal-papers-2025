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

public import «Papers».arxiv_2510_23580.QuiverRoots
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Sites.Grothendieck

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Set
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Consistent Assignments of Sieves and Grothendieck Topologies

Formalizes Sections 3 and 4 (and the topology-lattice half of Proposition 7.5) of
Schmid–Tohmé–Chin (`arXiv:2510.23580`):
- `arrowPush`, `incomingUnion`, and `IsConsistent` (Definition 3.1).
- `inter_mem_grothendieckTopology`, `superset_mem_grothendieckTopology`, `minCover`,
  `minCover_mem`, and `mem_grothendieckTopology_iff_minCover_le` (Lemma 3.2).
- `consistentOfBool`, `consistentEquivBool`, `consistentEquivSet`, and `card_consistent`
  (Proposition 3.3).
- `le_of_consistent_pullback` (Lemma 4.1).
- `grothendieckTopologyEquivConsistent` (Theorem 4.2).
- `topologyVertexSet`, `subcatTopology`, `grothendieckTopologyEquivSet`, and
  `card_grothendieckTopology` (Corollary 4.3), together with the Boolean
  anti-isomorphism `grothendieckTopologyOrderIsoSetDual` (Proposition 7.5).
-/

namespace Papers.arxiv_2510_23580

public section

open CategoryTheory Quiver TauCeti

universe u v

section MinimalCovers

variable {C : Type u} [Category.{v} C]

/-- Lemma 3.2(a): in any Grothendieck topology $G$, the intersection of two
covering sieves at $c$ is again a covering sieve. -/
theorem inter_mem_grothendieckTopology (G : GrothendieckTopology C) {c : C}
    {S T : Sieve c} (hS : S ∈ G c) (hT : T ∈ G c) : S ⊓ T ∈ G c :=
  G.intersection_covering hS hT

/-- Lemma 3.2(b): in any Grothendieck topology $G$, any sieve containing a
covering sieve at $c$ is again a covering sieve. -/
theorem superset_mem_grothendieckTopology (G : GrothendieckTopology C) {c : C}
    {S T : Sieve c} (hS : S ∈ G c) (hST : S ≤ T) : T ∈ G c :=
  G.superset_covering hST hS

/-- The intersection $J_G(c) := \bigcap_{S \in G(c)} S$ of all covering sieves at $c$
(Lemma 3.2, line 287). -/
@[expose] def minCover (G : GrothendieckTopology C) (c : C) : Sieve c :=
  sInf (G c)

/-- If $C$ has finitely many morphisms into $c$, then the lattice `Sieve c` is finite. -/
theorem finite_sieve_of_finite_incoming (c : C) [Finite (Σ d : C, d ⟶ c)] :
    Finite (Sieve c) := by
  refine Finite.of_injective (fun S : Sieve c ↦ { p : Σ d : C, d ⟶ c | S p.2 }) ?_
  intro S T h
  ext d f
  exact Set.ext_iff.mp h ⟨d, f⟩

/-- Lemma 3.2 consequence (line 287): when $C$ has finitely many morphisms into
each object, $J_G(c) = \bigcap_{S \in G(c)} S$ belongs to $G(c)$. -/
theorem minCover_mem [∀ c : C, Finite (Σ d : C, d ⟶ c)] (G : GrothendieckTopology C) (c : C) :
    minCover G c ∈ G c := by
  classical
  have _ : Finite (Sieve c) := finite_sieve_of_finite_incoming c
  let _ : Fintype (Sieve c) := Fintype.ofFinite (Sieve c)
  let s : Finset (Sieve c) := Finset.univ.filter fun S ↦ S ∈ G c
  have h_inf_eq : s.inf id = minCover G c :=
    le_antisymm
      (le_sInf fun S hS ↦ Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩))
      (Finset.le_inf fun S hS ↦ sInf_le (Finset.mem_filter.mp hS).2)
  rw [← h_inf_eq]
  suffices ∀ t : Finset (Sieve c), (∀ S ∈ t, S ∈ G c) → t.inf id ∈ G c by
    exact this s fun S hS ↦ (Finset.mem_filter.mp hS).2
  intro t
  induction t using Finset.induction_on with
  | empty => simp [G.top_mem c]
  | insert S t _ ih =>
    intro ht
    rw [Finset.inf_insert]
    exact G.intersection_covering (ht S (Finset.mem_insert_self S t))
      (ih fun T hT ↦ ht T (Finset.mem_insert_of_mem hT))

/-- Lemma 3.2 consequence: $J_G(c)$ is a lower bound for $G(c)$. -/
theorem minCover_le (G : GrothendieckTopology C) {c : C} {S : Sieve c} (hS : S ∈ G c) :
    minCover G c ≤ S :=
  sInf_le hS

/-- Lemma 3.2 consequence (lines 288–289): when $C$ has finitely many morphisms
into each object, $G(c) = \{ T \text{ sieve on } c \mid T \supseteq J_G(c) \}$. -/
theorem mem_grothendieckTopology_iff_minCover_le [∀ c : C, Finite (Σ d : C, d ⟶ c)]
    (G : GrothendieckTopology C) {c : C} {T : Sieve c} :
    T ∈ G c ↔ minCover G c ≤ T :=
  ⟨minCover_le G, fun hle ↦ G.superset_covering hle (minCover_mem G c)⟩

end MinimalCovers

section ConsistentAssignments

variable {Q : Type u} [Quiver.{v} Q]

/-- Pushforward $a \cdot S = \{ f \gg a \mid f \in S \}$ of a sieve $S$ at $v$ along an arrow
$a : v \to w$ of $Q$ (Definition 3.1, line 266; categorical composition in
`Paths Q` writes $af$ as `f ≫ (Paths.of Q).map a`). -/
@[expose] def arrowPush {v w : Q} (a : v ⟶ w) (S : Sieve ((Paths.of Q).obj v)) :
    Sieve ((Paths.of Q).obj w) where
  arrows u f := ∃ g : u ⟶ (Paths.of Q).obj v, S g ∧ g ≫ (Paths.of Q).map a = f
  downward_closed := by
    rintro u z f ⟨g, hg, rfl⟩ h
    exact ⟨h ≫ g, S.downward_closed hg h, Category.assoc h g ((Paths.of Q).map a)⟩

@[simp]
theorem arrowPush_apply {v w : Q} (a : v ⟶ w) (S : Sieve ((Paths.of Q).obj v))
    {u : Paths Q} (f : u ⟶ (Paths.of Q).obj w) :
    arrowPush a S f ↔ ∃ g : u ⟶ (Paths.of Q).obj v, S g ∧ g ≫ (Paths.of Q).map a = f :=
  Iff.rfl

/-- An identity morphism never lies in $a \cdot S$ because every element of $a \cdot S$ has path
length at least $1$ (Proposition 3.3 proof, lines 348–351). -/
theorem not_arrowPush_id {v w : Q} (a : v ⟶ w) (S : Sieve ((Paths.of Q).obj v)) :
    ¬ arrowPush a S (𝟙 ((Paths.of Q).obj w)) := by
  rw [arrowPush_apply]
  rintro ⟨g, -, h⟩
  have h' : Path.cons g a = Path.nil := h
  exact Path.cons_ne_nil g a h'

/-- Pulling back $a \cdot S$ along $a$ recovers $S$ because `Paths Q` is freely generated by $Q$.
-/
theorem pullback_arrowPush_self {v w : Q} (a : v ⟶ w) (S : Sieve ((Paths.of Q).obj v)) :
    (arrowPush a S).pullback ((Paths.of Q).map a) = S := by
  ext u g
  simp only [Sieve.pullback_apply, arrowPush_apply]
  constructor
  · rintro ⟨g', hg', heq⟩
    have hcons : Path.cons g' a = Path.cons g a := heq
    have hg_eq : g' = g := (Path.heq_of_cons_eq_cons hcons).eq
    exact hg_eq ▸ hg'
  · intro hg
    exact ⟨g, hg, rfl⟩

/-- Pulling back $a \cdot S$ along a path ending in a different final arrow $b : v' \to w$ yields
the empty sieve (Theorem 4.2 proof, lines 444–447). -/
theorem pullback_arrowPush_of_ne {v v' w : Q} {a : v ⟶ w} {b : v' ⟶ w}
    (hne : (⟨v', b⟩ : Σ q : Q, q ⟶ w) ≠ ⟨v, a⟩) (S : Sieve ((Paths.of Q).obj v))
    {u : Paths Q} (f' : u ⟶ (Paths.of Q).obj v') :
    (arrowPush a S).pullback (f' ≫ (Paths.of Q).map b) = ⊥ := by
  ext z h
  simp only [Sieve.pullback_apply, arrowPush_apply, Sieve.bot_apply, iff_false]
  rintro ⟨g, -, heq⟩
  have hcons : Path.cons g a = Path.cons (Path.comp h f') b := by
    change g ≫ (Paths.of Q).map a = (h ≫ f') ≫ (Paths.of Q).map b
    rw [Category.assoc]
    exact heq
  have hv : v = v' := Path.obj_eq_of_cons_eq_cons hcons
  subst hv
  have hab : a = b := (Path.hom_heq_of_cons_eq_cons hcons).eq
  subst hab
  exact hne rfl

/-- Decomposition of any morphism into `(Paths.of Q).obj w` in the free category `Paths Q`: it is
either the identity at $w$ or ends in a unique final arrow $b : v \to w$. -/
theorem eq_id_or_exists_last_arrow {u : Paths Q} {w : Q} (f : u ⟶ (Paths.of Q).obj w) :
    (∃ hu : u = (Paths.of Q).obj w, f = eqToHom hu) ∨
      ∃ (v : Q) (f' : u ⟶ (Paths.of Q).obj v) (b : v ⟶ w),
        f = f' ≫ (Paths.of Q).map b :=
  Paths.induction
    (fun {a b} (p : a ⟶ b) ↦
      (∃ hu : a = b, p = eqToHom hu) ∨
        ∃ (v : Q) (f' : a ⟶ (Paths.of Q).obj v) (b₀ : v ⟶ (b : Q)),
          p = f' ≫ (Paths.of Q).map b₀)
    (fun {_} ↦ Or.inl ⟨rfl, rfl⟩)
    (fun {_ v _} p q _ ↦ Or.inr ⟨v, p, q, rfl⟩)
    f

/-- The incoming pushforward union $\bigcup_{v \in Q_0} \bigcup_{a \in Q(v,w)} a \cdot J(v)$ at a
vertex $w$ (Definition 3.1, Equation (1), lines 270–274). -/
@[expose] def incomingUnion (J : ∀ v : Paths Q, Sieve v) (w : Q) :
    Sieve ((Paths.of Q).obj w) :=
  ⨆ p : Σ v : Q, v ⟶ w, arrowPush p.2 (J ((Paths.of Q).obj p.1))

@[simp]
theorem mem_incomingUnion_iff (J : ∀ v : Paths Q, Sieve v) (w : Q)
    {u : Paths Q} (f : u ⟶ (Paths.of Q).obj w) :
    incomingUnion J w f ↔
      ∃ (v : Q) (a : v ⟶ w), arrowPush a (J ((Paths.of Q).obj v)) f := by
  simp only [incomingUnion, iSup, Sieve.sSup_apply, Set.mem_range, Sigma.exists]
  constructor
  · rintro ⟨S, ⟨v, a, rfl⟩, hf⟩
    exact ⟨v, a, hf⟩
  · rintro ⟨v, a, hf⟩
    exact ⟨arrowPush a (J ((Paths.of Q).obj v)), ⟨v, a, rfl⟩, hf⟩

/-- At a root $r \in r(Q)$, the incoming union (Equation (1)) evaluates to $\varnothing$
(`⊥`, Definition 3.1, line 274). -/
@[simp]
theorem incomingUnion_eq_bot_of_mem_roots (J : ∀ v : Paths Q, Sieve v) {r : Q}
    (hr : r ∈ roots Q) : incomingUnion J r = ⊥ := by
  ext u f
  simp only [mem_incomingUnion_iff, Sieve.bot_apply, iff_false]
  rintro ⟨v, a, -⟩
  exact (hr v).false a

/-- The identity $1_w$ never lies in `incomingUnion J w`, so `incomingUnion J w` is always a proper
sieve (`≠ ⊤`, Proposition 3.3 proof, lines 348–352). -/
theorem not_incomingUnion_id (J : ∀ v : Paths Q, Sieve v) (w : Q) :
    ¬ incomingUnion J w (𝟙 ((Paths.of Q).obj w)) := by
  rw [mem_incomingUnion_iff]
  rintro ⟨v, a, ha⟩
  exact not_arrowPush_id a _ ha

theorem incomingUnion_ne_top (J : ∀ v : Paths Q, Sieve v) (w : Q) :
    incomingUnion J w ≠ ⊤ := by
  intro htop
  have hid : incomingUnion J w (𝟙 ((Paths.of Q).obj w)) := by
    rw [htop]
    exact Sieve.top_apply _
  exact not_incomingUnion_id J w hid

/-- At a root $r \in r(Q)$, the only sieves on $r$ in `Paths Q` are $\top = \{1_r\}$ and
$\bot = \varnothing$ (Proposition 3.3 proof, lines 319–321). -/
theorem sieve_eq_top_or_eq_bot_of_mem_roots {r : Q} (hr : r ∈ roots Q)
    (S : Sieve ((Paths.of Q).obj r)) : S = ⊤ ∨ S = ⊥ := by
  by_cases hid : S (𝟙 ((Paths.of Q).obj r))
  · exact Or.inl (Sieve.id_mem_iff_eq_top.mp hid)
  · right
    ext u f
    simp only [Sieve.bot_apply, iff_false]
    intro hf
    rcases eq_id_or_exists_last_arrow f with ⟨hu, hf_eq⟩ | ⟨v, -, b, -⟩
    · exact hid (by simpa [hf_eq] using S.downward_closed hf (eqToHom hu.symm))
    · exact (hr v).false b

/-- Definition 3.1: an assignment $J$ of a sieve $J(v)$ at each vertex $v$ is
**consistent** if for every vertex $w$, either $J(w) = t_w$ (`⊤`) or
$J(w) = \bigcup_{v \in Q_0} \bigcup_{a \in Q(v,w)} a \cdot J(v)$. -/
@[expose] def IsConsistent (J : ∀ v : Paths Q, Sieve v) : Prop :=
  ∀ w : Q, J ((Paths.of Q).obj w) = ⊤ ∨ J ((Paths.of Q).obj w) = incomingUnion J w

theorem IsConsistent.eq_incomingUnion_of_ne_top {J : ∀ v : Paths Q, Sieve v}
    (hJ : IsConsistent J) {w : Q} (hw : J ((Paths.of Q).obj w) ≠ ⊤) :
    J ((Paths.of Q).obj w) = incomingUnion J w :=
  (hJ w).resolve_left hw

theorem IsConsistent.arrowPush_le {J : ∀ v : Paths Q, Sieve v} (hJ : IsConsistent J)
    {v w : Q} (a : v ⟶ w) :
    arrowPush a (J ((Paths.of Q).obj v)) ≤ J ((Paths.of Q).obj w) := by
  rcases hJ w with htop | hunion
  · rw [htop]
    exact le_top
  · rw [hunion]
    intro u f hf
    exact (mem_incomingUnion_iff J w f).mpr ⟨v, a, hf⟩

theorem IsConsistent.le_pullback_arrow {J : ∀ v : Paths Q, Sieve v} (hJ : IsConsistent J)
    {v w : Q} (a : v ⟶ w) :
    J ((Paths.of Q).obj v) ≤ (J ((Paths.of Q).obj w)).pullback ((Paths.of Q).map a) := by
  intro u g hg
  exact hJ.arrowPush_le a _ ((arrowPush_apply a _ _).mpr ⟨g, hg, rfl⟩)

/-- Stability of a consistent assignment along arbitrary paths in `Paths Q` (Theorem 4.2 proof,
lines 464–467): $J(v) \subseteq f^*(J(w))$ for every morphism $f : v \to w$ of $C$. -/
theorem IsConsistent.le_pullback {J : ∀ v : Paths Q, Sieve v} (hJ : IsConsistent J)
    {v w : Paths Q} (f : v ⟶ w) :
    J v ≤ (J w).pullback f := by
  refine Paths.induction (fun {a b} p ↦ J a ≤ (J b).pullback p) (fun {_} ↦ by simp) ?_ f
  intro a b c p q hp
  rw [Sieve.pullback_comp]
  exact le_trans hp (Sieve.pullback_monotone _ (hJ.le_pullback_arrow q))

/-- Recursive construction of the consistent sieve assignment $J_g$ attached to an indicator
$g : Q \to \mathrm{Bool}$ (Proposition 3.3, Equation (2), lines 328–330, where
`false` represents $0$ with $J_g(w) = t_w$, and `true` represents $1$ with $J_g(w)$ given by the
incoming union). -/
noncomputable def consistentOfBool [Finite Q] (hQ : Quiver.IsAcyclic Q) (g : Q → Bool) :
    ∀ v : Paths Q, Sieve v :=
  fun w ↦
    (wellFounded_incoming hQ).fix (C := fun x : Q ↦ Sieve ((Paths.of Q).obj x))
      (fun x rec ↦
        if g x = false then
          ⊤
        else
          ⨆ p : Σ v : Q, v ⟶ x, arrowPush p.2 (rec p.1 ⟨p.2⟩))
      (w : Q)

theorem consistentOfBool_eq [Finite Q] (hQ : Quiver.IsAcyclic Q) (g : Q → Bool) (w : Q) :
    consistentOfBool hQ g ((Paths.of Q).obj w) =
      if g w = false then ⊤ else incomingUnion (consistentOfBool hQ g) w :=
  WellFounded.fix_eq (wellFounded_incoming hQ) _ w

theorem isConsistent_consistentOfBool [Finite Q] (hQ : Quiver.IsAcyclic Q) (g : Q → Bool) :
    IsConsistent (consistentOfBool hQ g) := by
  intro w
  rw [consistentOfBool_eq]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp]
theorem consistentOfBool_eq_top_iff [Finite Q] (hQ : Quiver.IsAcyclic Q) (g : Q → Bool) (w : Q) :
    consistentOfBool hQ g ((Paths.of Q).obj w) = ⊤ ↔ g w = false := by
  rw [consistentOfBool_eq]
  split_ifs with h
  · simp [h]
  · simp [h, incomingUnion_ne_top]

/-- Inverse map $J \mapsto g_J$ from consistent assignments to $\{0,1\}^{Q_0}$ (`Q → Bool`), sending
$w$ to `false` ($0$) if $J(w) = t_w$ and `true` ($1$) otherwise (Proposition 3.3, lines 334–335). -/
@[expose] noncomputable def boolOfConsistent (J : ∀ v : Paths Q, Sieve v) (w : Q) : Bool :=
  @decide (J ((Paths.of Q).obj w) ≠ ⊤) (Classical.propDecidable _)

@[simp]
theorem boolOfConsistent_eq_false_iff (J : ∀ v : Paths Q, Sieve v) (w : Q) :
    boolOfConsistent J w = false ↔ J ((Paths.of Q).obj w) = ⊤ := by
  simp [boolOfConsistent]

@[simp]
theorem boolOfConsistent_eq_true_iff (J : ∀ v : Paths Q, Sieve v) (w : Q) :
    boolOfConsistent J w = true ↔ J ((Paths.of Q).obj w) ≠ ⊤ := by
  simp [boolOfConsistent]

/-- Two consistent assignments agreeing on which vertices receive $t_w = \top$ are equal
(Proposition 3.3 proof, lines 337–345). -/
theorem IsConsistent.ext_of_eq_top_iff [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {J₁ J₂ : ∀ v : Paths Q, Sieve v} (hJ₁ : IsConsistent J₁) (hJ₂ : IsConsistent J₂)
    (htop : ∀ w : Q, J₁ ((Paths.of Q).obj w) = ⊤ ↔ J₂ ((Paths.of Q).obj w) = ⊤) :
    J₁ = J₂ := by
  funext w
  refine (wellFounded_incoming hQ).induction (C := fun x : Q ↦
      J₁ ((Paths.of Q).obj x) = J₂ ((Paths.of Q).obj x)) (w : Q) fun x ih ↦ ?_
  by_cases hx : J₁ ((Paths.of Q).obj x) = ⊤
  · rw [hx, (htop x).mp hx]
  · have hx₂ : J₂ ((Paths.of Q).obj x) ≠ ⊤ := fun h ↦ hx ((htop x).mpr h)
    rw [hJ₁.eq_incomingUnion_of_ne_top hx, hJ₂.eq_incomingUnion_of_ne_top hx₂]
    ext u f
    simp only [mem_incomingUnion_iff]
    refine exists_congr fun v ↦ exists_congr fun a ↦ ?_
    rw [ih v ⟨a⟩]

/-- Bijection between consistent sieve assignments on $Q$ and $\{0,1\}^{Q_0}$ (`Q → Bool`,
Proposition 3.3, lines 317–360). -/
noncomputable def consistentEquivBool [Finite Q] (hQ : Quiver.IsAcyclic Q) :
    { J : ∀ v : Paths Q, Sieve v // IsConsistent J } ≃ (Q → Bool) where
  toFun J := boolOfConsistent J.1
  invFun g := ⟨consistentOfBool hQ g, isConsistent_consistentOfBool hQ g⟩
  left_inv := by
    rintro ⟨J, hJ⟩
    refine Subtype.ext ?_
    exact IsConsistent.ext_of_eq_top_iff hQ (isConsistent_consistentOfBool hQ _) hJ fun v ↦ by
      rw [consistentOfBool_eq_top_iff, boolOfConsistent_eq_false_iff]
  right_inv := by
    intro g
    funext w
    cases hgw : g w
    · exact (boolOfConsistent_eq_false_iff _ w).mpr
        ((consistentOfBool_eq_top_iff hQ g w).mpr hgw)
    · exact (boolOfConsistent_eq_true_iff _ w).mpr
        (mt (consistentOfBool_eq_top_iff hQ g w).mp (by simp [hgw]))

/-- Bijection between consistent sieve assignments on $Q$ and subsets $\Sigma \subseteq Q_0$,
sending $J \mapsto \{ v \in Q_0 \mid J(v) = t_v \}$. -/
noncomputable def consistentEquivSet [Finite Q] (hQ : Quiver.IsAcyclic Q) :
    { J : ∀ v : Paths Q, Sieve v // IsConsistent J } ≃ Set Q where
  toFun J := { v : Q | J.1 ((Paths.of Q).obj v) = ⊤ }
  invFun U := ⟨consistentOfBool hQ (fun v ↦ @decide (v ∉ U) (Classical.propDecidable _)),
    isConsistent_consistentOfBool hQ _⟩
  left_inv := by
    rintro ⟨J, hJ⟩
    refine Subtype.ext ?_
    exact IsConsistent.ext_of_eq_top_iff hQ (isConsistent_consistentOfBool hQ _) hJ fun v ↦ by
      simp [consistentOfBool_eq_top_iff]
  right_inv := by
    intro U
    ext v
    simp [consistentOfBool_eq_top_iff]

/-- Proposition 3.3: if $Q$ is a finite acyclic quiver with $m$ vertices, there
are exactly $2^m$ consistent assignments of sieves. -/
theorem card_consistent [Fintype Q] (hQ : Quiver.IsAcyclic Q) :
    Nat.card { J : ∀ v : Paths Q, Sieve v // IsConsistent J } = 2 ^ Fintype.card Q := by
  classical
  rw [Nat.card_congr (consistentEquivBool hQ), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool]

end ConsistentAssignments

section BijectionWithTopologies

variable {Q : Type u} [Quiver.{v} Q]

/-- Unrestricted combinatorial transitivity for consistent assignments: if $J$ is consistent,
$T \supseteq J(w)$, and $h^* S \supseteq J(\mathrm{dom}\,h)$ for every $h \in T$, then
$J(w) \subseteq S$. -/
theorem consistent_le_of_forall_pullback [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {J : ∀ v : Paths Q, Sieve v} (hJ : IsConsistent J) {w : Paths Q}
    {T S : Sieve w} (hJT : J w ≤ T)
    (hTS : ∀ ⦃u : Paths Q⦄ (h : u ⟶ w), T h → J u ≤ S.pullback h) :
    J w ≤ S := by
  have hmain : ∀ x : Q,
      ∀ {T S : Sieve ((Paths.of Q).obj x)},
        J ((Paths.of Q).obj x) ≤ T →
        (∀ ⦃u : Paths Q⦄ (h : u ⟶ (Paths.of Q).obj x), T h → J u ≤ S.pullback h) →
        J ((Paths.of Q).obj x) ≤ S := by
    intro x
    refine (wellFounded_incoming hQ).induction
      (C := fun y : Q ↦ ∀ {T S : Sieve ((Paths.of Q).obj y)},
        J ((Paths.of Q).obj y) ≤ T →
        (∀ ⦃u : Paths Q⦄ (h : u ⟶ (Paths.of Q).obj y), T h → J u ≤ S.pullback h) →
        J ((Paths.of Q).obj y) ≤ S)
      x fun y ih T S hJT' hTS' ↦ ?_
    rcases hJ y with htop | hunion
    · have hid : T (𝟙 ((Paths.of Q).obj y)) := hJT' _ (by rw [htop]; exact Sieve.top_apply _)
      simpa using hTS' (𝟙 ((Paths.of Q).obj y)) hid
    · rw [hunion]
      intro u f hf
      rw [mem_incomingUnion_iff] at hf
      rcases hf with ⟨z, a, ha⟩
      rw [arrowPush_apply] at ha
      rcases ha with ⟨g, hg, rfl⟩
      have hJz : J ((Paths.of Q).obj z) ≤ S.pullback ((Paths.of Q).map a) := by
        refine ih z ⟨a⟩ (T := T.pullback ((Paths.of Q).map a))
          (S := S.pullback ((Paths.of Q).map a)) ?_ ?_
        · intro q p hp
          refine hJT' _ ?_
          rw [hunion, mem_incomingUnion_iff]
          exact ⟨z, a, (arrowPush_apply a _ _).mpr ⟨p, hp, rfl⟩⟩
        · intro q h hh
          rw [← Sieve.pullback_comp]
          exact hTS' (h ≫ (Paths.of Q).map a) hh
      exact hJz _ hg
  exact hmain (w : Q) hJT hTS

/-- Lemma 4.1 (lines 369–374): let $J$ be consistent and $w$ a vertex
with $J(w) \neq t_w$ and $J(w) \neq \varnothing$; if $T \supseteq J(w)$ and $S$ is a sieve at $w$
with $h^* S \supseteq J(\mathrm{dom}\,h)$ for every $h \in T$, then $J(w) \subseteq S$. -/
theorem le_of_consistent_pullback [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {J : ∀ v : Paths Q, Sieve v} (hJ : IsConsistent J) {w : Q}
    (_hw_top : J ((Paths.of Q).obj w) ≠ ⊤) (_hw_bot : J ((Paths.of Q).obj w) ≠ ⊥)
    {T S : Sieve ((Paths.of Q).obj w)} (hJT : J ((Paths.of Q).obj w) ≤ T)
    (hTS : ∀ ⦃u : Paths Q⦄ (h : u ⟶ (Paths.of Q).obj w), T h → J u ≤ S.pullback h) :
    J ((Paths.of Q).obj w) ≤ S :=
  consistent_le_of_forall_pullback hQ hJ hJT hTS

/-- Every consistent assignment $J$ on a finite acyclic quiver defines a Grothendieck topology
$G_J(v) = \{ T \mid T \supseteq J(v) \}$ on `Paths Q` (Theorem 4.2 proof, lines 457–477). -/
@[expose] def topologyOfConsistent [Finite Q] (hQ : Quiver.IsAcyclic Q)
    (J : ∀ v : Paths Q, Sieve v) (hJ : IsConsistent J) :
    GrothendieckTopology (Paths Q) where
  sieves v := { T : Sieve v | J v ≤ T }
  top_mem' _ := Set.mem_ofPred.mpr le_top
  pullback_stable' := by
    intro w v S f hS
    exact Set.mem_ofPred.mpr (le_trans (hJ.le_pullback f)
      (Sieve.pullback_monotone f (Set.mem_ofPred.mp hS)))
  transitive' := by
    intro w T hT S hS
    exact Set.mem_ofPred.mpr (consistent_le_of_forall_pullback hQ hJ (Set.mem_ofPred.mp hT)
      fun _ h hh ↦ Set.mem_ofPred.mp (hS hh))

@[simp]
theorem mem_topologyOfConsistent_iff [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {J : ∀ v : Paths Q, Sieve v} (hJ : IsConsistent J) {v : Paths Q} {T : Sieve v} :
    T ∈ topologyOfConsistent hQ J hJ v ↔ J v ≤ T :=
  Set.mem_ofPred

@[simp]
theorem minCover_topologyOfConsistent [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {J : ∀ v : Paths Q, Sieve v} (hJ : IsConsistent J) (v : Paths Q) :
    minCover (topologyOfConsistent hQ J hJ) v = J v := by
  refine le_antisymm ?_ ?_
  · exact minCover_le _ ((mem_topologyOfConsistent_iff hQ hJ).mpr (le_refl (J v)))
  · exact le_sInf fun T hT ↦ (mem_topologyOfConsistent_iff hQ hJ).mp hT

/-- In the path category of a finite acyclic quiver, every object has finitely many incoming
morphisms (`sheaf-subcategories-quiver-representations.tex`, lines 225–226). -/
theorem finite_incoming_paths [Finite Q] [∀ u w : Q, Finite (u ⟶ w)]
    (hQ : Quiver.IsAcyclic Q) (c : Paths Q) :
    Finite (Σ d : Paths Q, d ⟶ c) := by
  have _ : Finite (Σ a b : Q, Path a b) := TauCeti.finite_paths_of_isAcyclic hQ
  refine Finite.of_injective
    (fun p : Σ d : Paths Q, d ⟶ c ↦ (⟨p.1, c, p.2⟩ : Σ a b : Q, Path a b)) ?_
  rintro ⟨d₁, f₁⟩ ⟨d₂, f₂⟩ h
  have hd : d₁ = d₂ := congrArg Sigma.fst h
  subst hd
  have hf : f₁ = f₂ := by
    injection h with _ hrest
    injection hrest
  exact congrArg (Sigma.mk d₁) hf

/-- For any Grothendieck topology $G$ on `Paths Q` (with $Q$ finite and acyclic), its minimal-cover
assignment $J_G$ is consistent (Theorem 4.2 proof, lines 418–455). -/
theorem isConsistent_minCover [Finite Q] [∀ u w : Q, Finite (u ⟶ w)]
    (hQ : Quiver.IsAcyclic Q) (G : GrothendieckTopology (Paths Q)) :
    IsConsistent (minCover G) := by
  have _ : ∀ c : Paths Q, Finite (Σ d : Paths Q, d ⟶ c) := finite_incoming_paths hQ
  intro w
  by_cases hw : minCover G ((Paths.of Q).obj w) = ⊤
  · exact Or.inl hw
  · right
    let T := incomingUnion (minCover G) w
    have hT_le : T ≤ minCover G ((Paths.of Q).obj w) := by
      intro u f hf
      rw [mem_incomingUnion_iff] at hf
      rcases hf with ⟨v, a, ha⟩
      rw [arrowPush_apply] at ha
      rcases ha with ⟨g, hg, rfl⟩
      have hstab : (minCover G ((Paths.of Q).obj w)).pullback ((Paths.of Q).map a) ∈
          G ((Paths.of Q).obj v) :=
        G.pullback_stable ((Paths.of Q).map a) (minCover_mem G _)
      exact minCover_le G hstab _ hg
    refine le_antisymm ?_ hT_le
    refine minCover_le G (G.transitive (minCover_mem G ((Paths.of Q).obj w)) T ?_)
    intro u f hf
    rcases eq_id_or_exists_last_arrow f with ⟨hu, hf_eq⟩ | ⟨v, f', b, rfl⟩
    · have hid : minCover G ((Paths.of Q).obj w) (𝟙 ((Paths.of Q).obj w)) := by
        simpa [hf_eq] using (minCover G ((Paths.of Q).obj w)).downward_closed hf (eqToHom hu.symm)
      exact False.elim (hw (Sieve.id_mem_iff_eq_top.mp hid))
    · have hpull : T.pullback (f' ≫ (Paths.of Q).map b) =
          (minCover G ((Paths.of Q).obj v)).pullback f' := by
        ext z h
        have hmem_T :
            (T.pullback (f' ≫ (Paths.of Q).map b)) h ↔
              ∃ (q : Q) (a : q ⟶ w),
                arrowPush a (minCover G ((Paths.of Q).obj q))
                  (h ≫ f' ≫ (Paths.of Q).map b) := by
          exact mem_incomingUnion_iff (minCover G) w (h ≫ f' ≫ (Paths.of Q).map b)
        rw [hmem_T]
        constructor
        · rintro ⟨q, a, ha⟩
          by_cases heq : (⟨v, b⟩ : Σ q : Q, q ⟶ w) = ⟨q, a⟩
          · injection heq with hq hb
            subst hq
            have hb' : b = a := eq_of_heq hb
            subst hb'
            have hmem : (arrowPush b (minCover G ((Paths.of Q).obj v))).pullback
                ((Paths.of Q).map b) (h ≫ f') := by
              rw [Sieve.pullback_apply, Category.assoc]
              exact ha
            rw [pullback_arrowPush_self] at hmem
            exact hmem
          · have hbot := pullback_arrowPush_of_ne heq (minCover G ((Paths.of Q).obj q)) f'
            have hmem : (arrowPush a (minCover G ((Paths.of Q).obj q))).pullback
                (f' ≫ (Paths.of Q).map b) h := ha
            rw [hbot] at hmem
            exact False.elim hmem
        · intro hh
          refine ⟨v, b, ?_⟩
          rw [arrowPush_apply]
          exact ⟨h ≫ f', hh, Category.assoc h f' ((Paths.of Q).map b)⟩
      rw [hpull]
      exact G.pullback_stable f' (minCover_mem G ((Paths.of Q).obj v))

/-- Theorem 4.2: bijection between Grothendieck topologies on
$C = \mathrm{Paths}(Q)$ and consistent assignments of sieves on $Q$. -/
noncomputable def grothendieckTopologyEquivConsistent [Finite Q] [∀ u w : Q, Finite (u ⟶ w)]
    (hQ : Quiver.IsAcyclic Q) :
    GrothendieckTopology (Paths Q) ≃ { J : ∀ v : Paths Q, Sieve v // IsConsistent J } where
  toFun G := ⟨minCover G, isConsistent_minCover hQ G⟩
  invFun J := topologyOfConsistent hQ J.1 J.2
  left_inv := by
    have _ : ∀ c : Paths Q, Finite (Σ d : Paths Q, d ⟶ c) := finite_incoming_paths hQ
    intro G
    ext v T
    exact (mem_topologyOfConsistent_iff hQ _).trans
      (mem_grothendieckTopology_iff_minCover_le G).symm
  right_inv := by
    rintro ⟨J, hJ⟩
    refine Subtype.ext ?_
    funext v
    exact minCover_topologyOfConsistent hQ hJ v

/-- The subset $\{ v \in Q_0 \mid G(v) = \{t_v\} \}$ associated to a Grothendieck topology $G$ on
`Paths Q` (Corollary 4.3, line 490). -/
@[expose] def topologyVertexSet (G : GrothendieckTopology (Paths Q)) : Set Q :=
  { v : Q | G ((Paths.of Q).obj v) = {⊤} }

@[simp]
theorem mem_topologyVertexSet_iff [Finite Q] [∀ u w : Q, Finite (u ⟶ w)]
    (hQ : Quiver.IsAcyclic Q) (G : GrothendieckTopology (Paths Q)) {v : Q} :
    v ∈ topologyVertexSet G ↔ minCover G ((Paths.of Q).obj v) = ⊤ := by
  have _ : ∀ c : Paths Q, Finite (Σ d : Paths Q, d ⟶ c) := finite_incoming_paths hQ
  simp only [topologyVertexSet, Set.mem_ofPred]
  constructor
  · intro hv
    have hmem : minCover G ((Paths.of Q).obj v) ∈ G ((Paths.of Q).obj v) :=
      minCover_mem G _
    rw [hv, Set.mem_singleton_iff] at hmem
    exact hmem
  · intro htop
    ext S
    rw [Set.mem_singleton_iff, mem_grothendieckTopology_iff_minCover_le G, htop, top_le_iff]

/-- The consistent assignment $J_\Sigma$ indexed by a vertex subset $\Sigma \subseteq Q_0$, where
$J_\Sigma(v) = t_v$ iff $v \in \Sigma$ (Section 6.1, line 661). -/
noncomputable def subcatConsistent [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    ∀ v : Paths Q, Sieve v :=
  consistentOfBool hQ fun v ↦ @decide (v ∉ U) (Classical.propDecidable _)

theorem isConsistent_subcatConsistent [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    IsConsistent (subcatConsistent hQ U) :=
  isConsistent_consistentOfBool hQ _

@[simp]
theorem subcatConsistent_eq_top_iff [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) (v : Q) :
    subcatConsistent hQ U ((Paths.of Q).obj v) = ⊤ ↔ v ∈ U := by
  simp [subcatConsistent, consistentOfBool_eq_top_iff]

/-- The Grothendieck topology $G_\Sigma$ on `Paths Q` indexed by a subset $\Sigma \subseteq Q_0$
(Corollary 4.3, and Section 6.1, line 660). -/
@[expose] noncomputable def subcatTopology [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    GrothendieckTopology (Paths Q) :=
  topologyOfConsistent hQ (subcatConsistent hQ U) (isConsistent_subcatConsistent hQ U)

@[simp]
theorem minCover_subcatTopology [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q) (v : Paths Q) :
    minCover (subcatTopology hQ U) v = subcatConsistent hQ U v :=
  minCover_topologyOfConsistent hQ (isConsistent_subcatConsistent hQ U) v

@[simp]
theorem mem_subcatTopology_iff [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    {v : Paths Q} {T : Sieve v} :
    T ∈ subcatTopology hQ U v ↔ subcatConsistent hQ U v ≤ T :=
  mem_topologyOfConsistent_iff hQ (isConsistent_subcatConsistent hQ U)

@[simp]
theorem topologyVertexSet_subcatTopology [Finite Q] [∀ u w : Q, Finite (u ⟶ w)]
    (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    topologyVertexSet (subcatTopology hQ U) = U := by
  ext v
  rw [mem_topologyVertexSet_iff hQ, minCover_subcatTopology, subcatConsistent_eq_top_iff]

/-- Corollary 4.3 (lines 485–491): Grothendieck topologies on
$C = \mathrm{Paths}(Q)$ are in bijection with subsets of vertices via
$G \mapsto \{ v \in Q_0 \mid G(v) = \{t_v\} \}$. -/
@[expose] noncomputable def grothendieckTopologyEquivSet [Finite Q] [∀ u w : Q, Finite (u ⟶ w)]
    (hQ : Quiver.IsAcyclic Q) :
    GrothendieckTopology (Paths Q) ≃ Set Q where
  toFun := topologyVertexSet
  invFun := subcatTopology hQ
  left_inv := by
    have _ : ∀ c : Paths Q, Finite (Σ d : Paths Q, d ⟶ c) := finite_incoming_paths hQ
    intro G
    have hJ : subcatConsistent hQ (topologyVertexSet G) = minCover G := by
      refine IsConsistent.ext_of_eq_top_iff hQ (isConsistent_subcatConsistent hQ _)
        (isConsistent_minCover hQ G) ?_
      intro v
      rw [subcatConsistent_eq_top_iff, mem_topologyVertexSet_iff hQ]
    ext v T
    rw [mem_subcatTopology_iff, hJ, mem_grothendieckTopology_iff_minCover_le G]
  right_inv := topologyVertexSet_subcatTopology hQ

/-- Corollary 4.3: if $Q$ is a finite acyclic quiver with $m$ vertices, there
are exactly $2^m$ Grothendieck topologies on its path category $C$. -/
theorem card_grothendieckTopology [Fintype Q] [∀ u w : Q, Finite (u ⟶ w)]
    (hQ : Quiver.IsAcyclic Q) :
    Nat.card (GrothendieckTopology (Paths Q)) = 2 ^ Fintype.card Q := by
  rw [Nat.card_congr (grothendieckTopologyEquivSet hQ), Nat.card_eq_fintype_card, Fintype.card_set]

/-- Monotonicity of $J_\Sigma$ in $\Sigma$: if $\Sigma_1 \subseteq \Sigma_2$, then
$J_{\Sigma_1}(v) \subseteq J_{\Sigma_2}(v)$ for every vertex $v$ (Proposition 7.5 proof,
lines 1171–1176). -/
theorem subcatConsistent_mono [Finite Q] (hQ : Quiver.IsAcyclic Q) {U₁ U₂ : Set Q}
    (hU : U₁ ⊆ U₂) (v : Paths Q) :
    subcatConsistent hQ U₁ v ≤ subcatConsistent hQ U₂ v := by
  refine (wellFounded_incoming hQ).induction
    (C := fun w : Q ↦ subcatConsistent hQ U₁ ((Paths.of Q).obj w) ≤
      subcatConsistent hQ U₂ ((Paths.of Q).obj w))
    (v : Q) fun w ih ↦ ?_
  by_cases hw₂ : w ∈ U₂
  · rw [(subcatConsistent_eq_top_iff hQ U₂ w).mpr hw₂]
    exact le_top
  · have hw₁ : w ∉ U₁ := fun h ↦ hw₂ (hU h)
    have hne₁ : subcatConsistent hQ U₁ ((Paths.of Q).obj w) ≠ ⊤ :=
      mt (subcatConsistent_eq_top_iff hQ U₁ w).mp hw₁
    have hne₂ : subcatConsistent hQ U₂ ((Paths.of Q).obj w) ≠ ⊤ :=
      mt (subcatConsistent_eq_top_iff hQ U₂ w).mp hw₂
    rw [(isConsistent_subcatConsistent hQ U₁).eq_incomingUnion_of_ne_top hne₁,
      (isConsistent_subcatConsistent hQ U₂).eq_incomingUnion_of_ne_top hne₂]
    intro u f hf
    rw [mem_incomingUnion_iff] at hf ⊢
    rcases hf with ⟨q, a, ha⟩
    rw [arrowPush_apply] at ha
    rcases ha with ⟨g, hg, rfl⟩
    exact ⟨q, a, (arrowPush_apply a _ _).mpr ⟨g, ih q ⟨a⟩ _ hg, rfl⟩⟩

/-- Order-reversing iff for $\Sigma \mapsto G_\Sigma$ (Proposition 7.5,
lines 1170–1180): $\Sigma_1 \subseteq \Sigma_2 \iff G_{\Sigma_2} \le G_{\Sigma_1}$. -/
theorem subcatTopology_le_iff [Finite Q] (hQ : Quiver.IsAcyclic Q) {U₁ U₂ : Set Q} :
    subcatTopology hQ U₂ ≤ subcatTopology hQ U₁ ↔ U₁ ⊆ U₂ := by
  constructor
  · intro hle v hv₁
    have htop₁ : subcatConsistent hQ U₁ ((Paths.of Q).obj v) = ⊤ :=
      (subcatConsistent_eq_top_iff hQ U₁ v).mpr hv₁
    have hmem₂ : subcatConsistent hQ U₂ ((Paths.of Q).obj v) ∈
        subcatTopology hQ U₂ ((Paths.of Q).obj v) :=
      (mem_subcatTopology_iff hQ U₂).mpr le_rfl
    have hmem₁ : subcatConsistent hQ U₂ ((Paths.of Q).obj v) ∈
        subcatTopology hQ U₁ ((Paths.of Q).obj v) := hle _ hmem₂
    rw [mem_subcatTopology_iff, htop₁, top_le_iff] at hmem₁
    exact (subcatConsistent_eq_top_iff hQ U₂ v).mp hmem₁
  · intro hU v T hT
    exact (mem_subcatTopology_iff hQ U₁).mpr
      (le_trans (subcatConsistent_mono hQ hU v) ((mem_subcatTopology_iff hQ U₂).mp hT))

/-- Proposition 7.5, first half (lines 1162–1164): the assignment
$\Sigma \mapsto G_\Sigma$ is an anti-isomorphism from the Boolean lattice $2^{Q_0}$ (`Set Q`) onto
the lattice of Grothendieck topologies on $C = \mathrm{Paths}(Q)$. -/
noncomputable def grothendieckTopologyOrderIsoSetDual [Finite Q] [∀ u w : Q, Finite (u ⟶ w)]
    (hQ : Quiver.IsAcyclic Q) :
    (Set Q)ᵒᵈ ≃o GrothendieckTopology (Paths Q) where
  toEquiv := OrderDual.ofDual.trans (grothendieckTopologyEquivSet hQ).symm
  map_rel_iff' := by
    intro U₁ U₂
    exact subcatTopology_le_iff hQ

end BijectionWithTopologies

end

end Papers.arxiv_2510_23580
