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

public import Papers.arxiv_2510_23580.ComparisonProjectives
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic

/-!
# Worked Examples on Grothendieck Topologies and Reduced Quivers (Sections 5 & 6.7)

This module formalizes all concrete quiver, sieve, Grothendieck topology, reduced quiver, and
sheafified Yoneda examples and remarks from Sections 5.1, 5.2, 5.3, and 6.7 of arXiv:2510.23580
(while Proposition 7.4's counterexample and the linear / wide / Serre examples of Sections
6.6, 7.2, 7.4, and 8.4 are formalized in `WideClassification.lean`):

* **Section 5.1 — Single-Arrow Quiver `SingleArrowQuiver` ($1 \xrightarrow{a}
  2$)**:
  - Acyclicity, unique root $\{1\}$, sieve counts $(2, 3)$, $4$ Grothendieck topologies, and
    explicit failure of transitivity for $G(1) = \{\varnothing, t_1\}$, $G(2) = \{\{a\}, t_2\}$.
* **Section 5.2 & Section 6.7 — Kronecker Quiver
  `KroneckerQuiver` ($1 \rightrightarrows 2$)**:
  - Acyclicity, sieve counts $(2, 5)$, $4$ Grothendieck topologies, proof that singleton-arrow
    sieves $\{a\}$ and $\{b\}$ never arise as $J_G(2)$, and $a\,y(2) \cong a\,y(1) \amalg a\,y(1)$
    for $\Sigma = \{1\}$.
* **Section 5.3 & Section 6.7 — Equioriented $A_3$
  `EquiorientedA3` ($1 \xrightarrow{a} 2 \xrightarrow{b} 3$) and Alternate Orientations**:
  - Root $\{1\}$, distances $(0, 1, 2)$, sieve counts $(2, 3, 4)$, strict 4-element sieve chain at
    vertex $3$, $8$ Grothendieck topologies with every sieve at $3$ occurring as $J_G(3)$, $8$
    topologies on `SinkA3` ($1 \to 2 \leftarrow 3$) and `SourceA3` ($1 \leftarrow 2 \to 3$), and
    reduced quiver arrow structure for $\Sigma = \{1, 3\}$.
-/

public section

namespace Papers.arxiv_2510_23580

open CategoryTheory CategoryTheory.Limits Opposite Quiver TauCeti

/-! ### General Root-Sieve Helper -/

section RootSieve

@[simp]
theorem toVertex_paths_of_obj {Q : Type*} [Quiver Q] (v : Q) :
    toVertex ((Paths.of Q).obj v) = v :=
  rfl

/-- At any root vertex $r \in r(Q)$, the only sieves on $r$ in `Paths Q` are $\bot$ and $\top$. -/
theorem sieve_eq_bot_or_top_of_mem_roots {Q : Type*} [Quiver Q] {r : Q} (hr : r ∈ roots Q)
    (S : Sieve ((Paths.of Q).obj r)) : S = ⊥ ∨ S = ⊤ := by
  by_cases h_id : S (𝟙 ((Paths.of Q).obj r))
  · right
    ext u f
    simp only [Sieve.top_apply, iff_true]
    simpa only [Category.comp_id] using S.downward_closed h_id f
  · left
    ext u f
    simp only [Sieve.bot_apply, iff_false]
    intro hf
    let p : Path (toVertex u) r := homToOfVertexPath (z := u) (w := r) f
    have hu : toVertex u = r := eq_of_path_to_root hr p
    have hu_obj : u = (Paths.of Q).obj r := hu
    cases hu_obj
    have hp : homToOfVertexPath (z := (Paths.of Q).obj r) (w := r) f = Path.nil :=
      path_to_root_eq_nil hr _
    have hf_id : f = 𝟙 ((Paths.of Q).obj r) :=
      homToOfVertexPath_injective (R := Q) (z := (Paths.of Q).obj r) (w := r) hp
    exact h_id (hf_id ▸ hf)

theorem bot_ne_top_sieve_paths {Q : Type*} [Quiver Q] (v : Q) :
    (⊥ : Sieve ((Paths.of Q).obj v)) ≠ ⊤ := by
  intro h
  have h1 : (⊤ : Sieve ((Paths.of Q).obj v)) (𝟙 ((Paths.of Q).obj v)) := trivial
  rw [← h] at h1
  exact h1

/-- At any root vertex $r \in r(Q)$, `Sieve r` has cardinality $2$. -/
theorem card_sieve_of_mem_roots {Q : Type*} [Quiver Q] {r : Q} (hr : r ∈ roots Q) :
    Nat.card (Sieve ((Paths.of Q).obj r)) = 2 := by
  let _ : DecidablePred fun S : Sieve ((Paths.of Q).obj r) ↦ S = ⊤ :=
    Classical.decPred _
  let e : Sieve ((Paths.of Q).obj r) ≃ Bool :=
    { toFun := fun S ↦ decide (S = ⊤)
      invFun := fun b ↦ if b then ⊤ else ⊥
      left_inv := fun S ↦ by
        rcases sieve_eq_bot_or_top_of_mem_roots hr S with rfl | rfl
        · simp [bot_ne_top_sieve_paths r]
        · simp
      right_inv := fun b ↦ by
        cases b <;> simp [bot_ne_top_sieve_paths r] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

end RootSieve

/-! ### Section 5.1: Single-Arrow Quiver ($1 \xrightarrow{a} 2$) -/

section SingleArrowSection51

/-- The single-arrow quiver $1 \xrightarrow{a} 2$ (line 503). -/
inductive SingleArrowQuiver : Type
  | v1 : SingleArrowQuiver
  | v2 : SingleArrowQuiver
  deriving DecidableEq

instance instFintypeSingleArrow : Fintype SingleArrowQuiver where
  elems := {.v1, .v2}
  complete := by rintro (_ | _) <;> simp

instance instQuiverSingleArrow : Quiver.{0} SingleArrowQuiver where
  Hom a b :=
    match a, b with
    | .v1, .v2 => PUnit
    | _, _ => PEmpty

instance instFiniteHomSingleArrow (a b : SingleArrowQuiver) : Finite (a ⟶ b) := by
  cases a <;> cases b <;> dsimp [Quiver.Hom] <;> infer_instance

/-- The unique arrow $a : 1 \to 2$ of `SingleArrowQuiver`. -/
def singleArrowA : SingleArrowQuiver.v1 ⟶ SingleArrowQuiver.v2 := PUnit.unit

theorem isAcyclic_singleArrowQuiver : Quiver.IsAcyclic SingleArrowQuiver := by
  rw [Quiver.isAcyclic_iff_forall_not_length_pos]
  intro v p hp
  cases v with
  | v1 =>
    cases p with
    | nil => simp at hp
    | @cons b _ _ e => cases b <;> exact e.elim
  | v2 =>
    cases p with
    | nil => simp at hp
    | @cons b _ q e =>
      cases b with
      | v2 => exact e.elim
      | v1 =>
        cases q with
        | @cons c _ _ e' => cases c <;> exact e'.elim

theorem roots_singleArrowQuiver : roots SingleArrowQuiver = {.v1} := by
  ext v
  cases v with
  | v1 =>
    simp only [mem_roots_iff, Set.mem_singleton_iff, iff_true]
    intro u
    cases u <;> exact ⟨fun e ↦ e.elim⟩
  | v2 =>
    simp only [mem_roots_iff, Set.mem_singleton_iff, reduceCtorEq, iff_false, not_forall]
    exact ⟨.v1, fun h ↦ h.false singleArrowA⟩

/-- Section 5.1 (line 507): there are $2$ sieves at vertex $1$ of `SingleArrowQuiver`. -/
theorem card_sieve_singleArrow_v1 :
    Nat.card (Sieve ((Paths.of SingleArrowQuiver).obj .v1)) = 2 := by
  apply card_sieve_of_mem_roots
  rw [roots_singleArrowQuiver]
  rfl

/-- The intermediate sieve $\{a\}$ at vertex $2$ of `SingleArrowQuiver` (line 509). -/
def singleArrowSieveA : Sieve (ofVertex SingleArrowQuiver.v2) where
  arrows u _ := toVertex u = .v1
  downward_closed {u z} _ hu g := by
    have hp : Path (toVertex z) .v1 := hu ▸ homToPath g
    have hr : SingleArrowQuiver.v1 ∈ roots SingleArrowQuiver := by
      rw [roots_singleArrowQuiver]
      rfl
    exact eq_of_path_to_root hr hp

theorem sieve_singleArrow_v2_trichotomy
    (S : Sieve (ofVertex SingleArrowQuiver.v2)) :
    S = ⊥ ∨ S = singleArrowSieveA ∨ S = ⊤ := by
  let aHom : ofVertex SingleArrowQuiver.v1 ⟶ ofVertex SingleArrowQuiver.v2 :=
    pathToHom singleArrowA.toPath
  have hpath_v2 : ∀ (u : Paths SingleArrowQuiver)
      (f : u ⟶ ofVertex SingleArrowQuiver.v2),
      (∃ h : u = ofVertex SingleArrowQuiver.v2,
        f = eqToHom h) ∨
      (∃ h : u = ofVertex SingleArrowQuiver.v1,
        f = eqToHom h ≫ aHom) := by
    intro u f
    let p : Path (toVertex u) .v2 := homToOfVertexPath (z := u) (w := .v2) f
    cases hp_eq : p with
    | nil =>
      left
      refine ⟨rfl, ?_⟩
      exact homToOfVertexPath_injective (R := SingleArrowQuiver)
        (z := ofVertex SingleArrowQuiver.v2) (w := .v2) hp_eq
    | @cons b _ q e =>
      cases b with
      | v2 => exact e.elim
      | v1 =>
        cases e
        have hr : SingleArrowQuiver.v1 ∈ roots SingleArrowQuiver := by
          rw [roots_singleArrowQuiver]
          rfl
        have hzu : toVertex u = .v1 := eq_of_path_to_root hr q
        have hu_obj : u = ofVertex SingleArrowQuiver.v1 := hzu
        right
        refine ⟨hu_obj, ?_⟩
        cases hu_obj
        have hq : q = Path.nil := path_to_root_eq_nil hr q
        subst hq
        rw [eqToHom_refl, Category.id_comp]
        exact homToOfVertexPath_injective (R := SingleArrowQuiver)
          (z := ofVertex SingleArrowQuiver.v1) (w := .v2) hp_eq
  by_cases h_id : S (𝟙 _)
  · right
    right
    ext u f
    simp only [Sieve.top_apply, iff_true]
    simpa only [Category.comp_id] using S.downward_closed h_id f
  · by_cases ha : S aHom
    · right
      left
      ext u f
      rcases hpath_v2 u f with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [singleArrowSieveA, h_id]
      · simp [singleArrowSieveA, ha]
    · left
      ext u f
      rcases hpath_v2 u f with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [h_id]
      · simp [ha]

/-- Section 5.1 (lines 507–510): there are $3$ sieves at vertex $2$ of `SingleArrowQuiver`. -/
theorem card_sieve_singleArrow_v2 :
    Nat.card (Sieve ((Paths.of SingleArrowQuiver).obj .v2)) = 3 := by
  change Nat.card (Sieve (ofVertex SingleArrowQuiver.v2)) = 3
  let aHom : ofVertex SingleArrowQuiver.v1 ⟶ ofVertex SingleArrowQuiver.v2 :=
    pathToHom singleArrowA.toPath
  let _ : DecidablePred fun S : Sieve (ofVertex SingleArrowQuiver.v2) ↦
      S (𝟙 _) := Classical.decPred _
  let _ : DecidablePred fun S : Sieve (ofVertex SingleArrowQuiver.v2) ↦
      S aHom := Classical.decPred _
  let e : Sieve (ofVertex SingleArrowQuiver.v2) ≃ Fin 3 :=
    { toFun := fun S ↦ if S (𝟙 _) then 2 else if S aHom then 1 else 0
      invFun := fun i ↦
        match i with
        | ⟨0, _⟩ => ⊥
        | ⟨1, _⟩ => singleArrowSieveA
        | ⟨2, _⟩ => ⊤
      left_inv := fun S ↦ by
        rcases sieve_singleArrow_v2_trichotomy S with rfl | rfl | rfl
        · simp
        · have h1 : ¬ singleArrowSieveA (𝟙 (ofVertex SingleArrowQuiver.v2)) := by
            simp [singleArrowSieveA]
          have h2 : singleArrowSieveA aHom := by simp [singleArrowSieveA]
          simp [h1, h2]
        · simp
      right_inv := fun i ↦ by
        rcases i with ⟨_ | _ | _ | n, hn⟩
        · simp
        · have h1 : ¬ singleArrowSieveA (𝟙 (ofVertex SingleArrowQuiver.v2)) := by
            simp [singleArrowSieveA]
          have h2 : singleArrowSieveA aHom := by simp [singleArrowSieveA]
          simp [h1, h2]
        · simp
        · omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Section 5.1 (line 504): `SingleArrowQuiver` admits exactly $4$ Grothendieck topologies. -/
theorem card_grothendieckTopology_singleArrow :
    Nat.card (GrothendieckTopology (Paths SingleArrowQuiver)) = 4 := by
  rw [card_grothendieckTopology isAcyclic_singleArrowQuiver]
  decide

/-- Section 5.1 (lines 525–528): the assignment $G_{\mathrm{bad}}(1) = \{\varnothing, t_1\}$,
$G_{\mathrm{bad}}(2) = \{\{a\}, t_2\}$ satisfies maximality and pullback-stability, yet fails the
transitivity axiom of a Grothendieck topology. -/
theorem singleArrow_badAssignment_fails_transitivity :
    let Gbad : ∀ X : Paths SingleArrowQuiver, Set (Sieve X) := fun X ↦
      if toVertex X = .v1 then Set.univ else {S : Sieve X | S ≠ ⊥}
    Gbad (ofVertex .v1) = {⊥, ⊤} ∧
    Gbad (ofVertex .v2) = {singleArrowSieveA, ⊤} ∧
    (∀ X, ⊤ ∈ Gbad X) ∧
    (∀ {X Y : Paths SingleArrowQuiver} {S : Sieve X} (f : Y ⟶ X),
      S ∈ Gbad X → S.pullback f ∈ Gbad Y) ∧
    ¬ (∀ {X : Paths SingleArrowQuiver} {S : Sieve X},
        S ∈ Gbad X → ∀ R : Sieve X, (∀ ⦃Y⦄ ⦃f : Y ⟶ X⦄, S f → R.pullback f ∈ Gbad Y) →
          R ∈ Gbad X) := by
  intro Gbad
  let aHom : ofVertex SingleArrowQuiver.v1 ⟶ ofVertex SingleArrowQuiver.v2 :=
    pathToHom singleArrowA.toPath
  have hG1 : Gbad (ofVertex .v1) = {⊥, ⊤} := by
    have hr : SingleArrowQuiver.v1 ∈ roots SingleArrowQuiver := by
      rw [roots_singleArrowQuiver]
      rfl
    ext S
    simp only [Gbad, toVertex_ofVertex, ↓reduceIte, Set.mem_univ, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_iff]
    exact sieve_eq_bot_or_top_of_mem_roots hr S
  have hG2 : Gbad (ofVertex .v2) = {singleArrowSieveA, ⊤} := by
    ext S
    simp only [Gbad, toVertex_ofVertex, reduceCtorEq, ↓reduceIte, Set.mem_ofPred,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hne
      rcases sieve_singleArrow_v2_trichotomy S with rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · intro hbot
        have ha : singleArrowSieveA aHom := by simp [singleArrowSieveA]
        rw [hbot] at ha
        exact ha
      · exact (bot_ne_top_sieve_paths SingleArrowQuiver.v2).symm
  refine ⟨hG1, hG2, ?_, ?_, ?_⟩
  · intro X
    by_cases hX : toVertex X = .v1
    · simp [Gbad, hX]
    · dsimp only [Gbad]
      simp only [hX, ↓reduceIte, Set.mem_ofPred]
      exact (bot_ne_top_sieve_paths (toVertex X)).symm
  · intro X Y S f hS
    by_cases hY : toVertex Y = .v1
    · simp [Gbad, hY]
    · have hY2 : toVertex Y = .v2 := by
        cases hYt : toVertex Y with
        | v1 => exact False.elim (hY hYt)
        | v2 => rfl
      have hX2 : toVertex X = .v2 := by
        cases hXt : toVertex X with
        | v2 => rfl
        | v1 =>
          have hr : SingleArrowQuiver.v1 ∈ roots SingleArrowQuiver := by
            rw [roots_singleArrowQuiver]
            rfl
          have hY1 : toVertex Y = .v1 :=
            eq_of_path_to_root hr (hXt ▸ homToPath f)
          exact False.elim (hY hY1)
      have hY_obj : Y = ofVertex .v2 := hY2
      have hX_obj : X = ofVertex .v2 := hX2
      cases hY_obj
      cases hX_obj
      let p : Path SingleArrowQuiver.v2 SingleArrowQuiver.v2 := homToPath f
      have hp : p = Path.nil := isAcyclic_singleArrowQuiver.eq_nil p
      have hf : f = 𝟙 _ :=
        ofVertexHomToPath_injective (R := SingleArrowQuiver)
          (u := SingleArrowQuiver.v2) (w := SingleArrowQuiver.v2) hp
      rw [hf, Sieve.pullback_id]
      exact hS
  · intro htrans
    have hA_mem : singleArrowSieveA ∈ Gbad (ofVertex .v2) := by
      rw [hG2]
      simp
    have hbot_mem : (⊥ : Sieve (ofVertex SingleArrowQuiver.v2)) ∈ Gbad (ofVertex .v2) := by
      refine htrans hA_mem ⊥ fun Y f hf ↦ ?_
      have hY1 : toVertex Y = .v1 := hf
      simp [Gbad, hY1]
    simp [Gbad] at hbot_mem

end SingleArrowSection51

/-! ### Sections 5.2 & 6.7: Kronecker Quiver ($1 \rightrightarrows 2$) -/

section KroneckerSection52And67

/-- The Kronecker quiver $1 \rightrightarrows 2$ with two parallel arrows (line
532). -/
inductive KroneckerQuiver : Type
  | v1 : KroneckerQuiver
  | v2 : KroneckerQuiver
  deriving DecidableEq

instance instFintypeKronecker : Fintype KroneckerQuiver where
  elems := {.v1, .v2}
  complete := by rintro (_ | _) <;> simp

instance instQuiverKronecker : Quiver.{0} KroneckerQuiver where
  Hom a b :=
    match a, b with
    | .v1, .v2 => Bool
    | _, _ => PEmpty

instance instFiniteHomKronecker (a b : KroneckerQuiver) : Finite (a ⟶ b) := by
  cases a <;> cases b <;> dsimp [Quiver.Hom] <;> infer_instance

theorem isAcyclic_kroneckerQuiver : Quiver.IsAcyclic KroneckerQuiver := by
  rw [Quiver.isAcyclic_iff_forall_not_length_pos]
  intro v p hp
  cases v with
  | v1 =>
    cases p with
    | nil => simp at hp
    | @cons b _ _ e => cases b <;> exact e.elim
  | v2 =>
    cases p with
    | nil => simp at hp
    | @cons b _ q e =>
      cases b with
      | v2 => exact e.elim
      | v1 =>
        cases q with
        | @cons c _ _ e' => cases c <;> exact e'.elim

theorem roots_kroneckerQuiver : roots KroneckerQuiver = {.v1} := by
  ext v
  cases v with
  | v1 =>
    simp only [mem_roots_iff, Set.mem_singleton_iff, iff_true]
    intro u
    cases u <;> exact ⟨fun e ↦ e.elim⟩
  | v2 =>
    simp only [mem_roots_iff, Set.mem_singleton_iff, reduceCtorEq, iff_false, not_forall]
    exact ⟨.v1, fun h ↦ h.false true⟩

/-- Section 5.2 (line 539): $2$ sieves at vertex $1$ of `KroneckerQuiver`. -/
theorem card_sieve_kronecker_v1 :
    Nat.card (Sieve ((Paths.of KroneckerQuiver).obj .v1)) = 2 := by
  apply card_sieve_of_mem_roots
  rw [roots_kroneckerQuiver]
  rfl

/-- Extracts the `Bool` label from any arrow in `KroneckerQuiver`. -/
def kroneckerArrowOfHom : ∀ {c d : KroneckerQuiver}, (c ⟶ d) → Option Bool
  | .v1, .v2, b => some b
  | .v1, .v1, e => e.elim
  | .v2, .v1, e => e.elim
  | .v2, .v2, e => e.elim

/-- Classifier extracting which arrow `b : Bool` (if any) a morphism into vertex $2$ of
`KroneckerQuiver` represents. -/
def kroneckerIncomingArrow? {u : Paths KroneckerQuiver}
    (f : u ⟶ ofVertex KroneckerQuiver.v2) : Option Bool :=
  match homToOfVertexPath (z := u) (w := .v2) f with
  | .nil => none
  | .cons _ e => kroneckerArrowOfHom e

theorem kroneckerIncomingArrow?_comp {z u : Paths KroneckerQuiver}
    (g : z ⟶ u) (f : u ⟶ ofVertex KroneckerQuiver.v2) {b : Bool}
    (hf : kroneckerIncomingArrow? f = some b) :
    kroneckerIncomingArrow? (g ≫ f) = some b := by
  let p : Path (toVertex u) .v2 := homToOfVertexPath (z := u) (w := .v2) f
  change (match p with
    | .nil => none
    | .cons _ e => kroneckerArrowOfHom e) = some b at hf
  cases hp : p with
  | nil =>
    rw [hp] at hf
    cases hf
  | @cons c _ q e =>
    cases c with
    | v2 => exact e.elim
    | v1 =>
      rw [hp] at hf
      injection hf with hbe
      subst hbe
      have h_comp : homToOfVertexPath (z := z) (w := .v2) (g ≫ f) =
          ((homToPath g).comp q).cons e := by
        change (homToPath g).comp p = _
        rw [hp, Path.comp_cons]
      unfold kroneckerIncomingArrow?
      rw [h_comp]
      rfl

/-- Proper sieve on vertex $2$ of `KroneckerQuiver` determined by a subset `B : Set Bool` of the two
parallel arrows $\{a, b\}$ (lines 540–545). -/
def kroneckerArrowSieve (B : Set Bool) : Sieve (ofVertex KroneckerQuiver.v2) where
  arrows _ f := ∃ b ∈ B, kroneckerIncomingArrow? f = some b
  downward_closed := by
    rintro u z f ⟨b, hb, hf⟩ g
    exact ⟨b, hb, kroneckerIncomingArrow?_comp g f hf⟩

/-- Equivalence `Sieve v2 ≃ Set Bool ⊕ Unit` on `KroneckerQuiver`: $4$ proper arrow-subset sieves
plus $\top$ (lines 540–545). -/
noncomputable def kroneckerSieveV2Equiv :
    Sieve (ofVertex KroneckerQuiver.v2) ≃ Set Bool ⊕ Unit :=
  let _ : DecidablePred fun S : Sieve (ofVertex KroneckerQuiver.v2) ↦ S (𝟙 _) :=
    Classical.decPred _
  let arrowHom (b : Bool) :
      ofVertex KroneckerQuiver.v1 ⟶ ofVertex KroneckerQuiver.v2 :=
    pathToHom (Quiver.Hom.toPath (show KroneckerQuiver.v1 ⟶ .v2 from b))
  { toFun := fun S ↦
      if S (𝟙 _) then Sum.inr () else Sum.inl { b : Bool | S (arrowHom b) }
    invFun := fun x ↦
      match x with
      | Sum.inl B => kroneckerArrowSieve B
      | Sum.inr () => ⊤
    left_inv := fun S ↦ by
      by_cases h_id : S (𝟙 _)
      · simp only [h_id, ↓reduceIte]
        ext u f
        simp only [Sieve.top_apply, true_iff]
        simpa only [Category.comp_id] using S.downward_closed h_id f
      · simp only [h_id, ↓reduceIte]
        ext u f
        let p : Path (toVertex u) .v2 := homToOfVertexPath (z := u) (w := .v2) f
        cases hp : p with
        | nil =>
          have hf_id : f = 𝟙 _ :=
            homToOfVertexPath_injective (R := KroneckerQuiver)
              (z := ofVertex KroneckerQuiver.v2) (w := .v2) hp
          subst hf_id
          have hn : ¬ kroneckerArrowSieve {b : Bool | S (arrowHom b)} (𝟙 _) := by
            rintro ⟨b', -, hb'⟩
            cases hb'
          exact iff_of_false hn h_id
        | @cons c _ q b =>
          cases c with
          | v2 => exact b.elim
          | v1 =>
            have hr : KroneckerQuiver.v1 ∈ roots KroneckerQuiver := by
              rw [roots_kroneckerQuiver]
              rfl
            have hu : toVertex u = .v1 := eq_of_path_to_root hr q
            have hu_obj : u = ofVertex KroneckerQuiver.v1 := hu
            cases hu_obj
            have hq : q = Path.nil := path_to_root_eq_nil hr q
            subst hq
            let b₀ : Bool := b
            have hf_eq : f = arrowHom b₀ :=
              homToOfVertexPath_injective (R := KroneckerQuiver)
                (z := ofVertex KroneckerQuiver.v1) (w := .v2) hp
            subst hf_eq
            have hinc : ∀ x : Bool, kroneckerIncomingArrow? (arrowHom x) = some x := fun _ ↦ rfl
            cases b₀ <;> simp [kroneckerArrowSieve, hinc]
    right_inv := fun x ↦ by
      rcases x with B | ⟨⟩
      · have h_nid : ¬ kroneckerArrowSieve B (𝟙 _) := by
          rintro ⟨b, -, h⟩
          cases h
        simp only [h_nid, ↓reduceIte, Sum.inl.injEq]
        ext b
        have hinc : ∀ y : Bool, kroneckerIncomingArrow? (arrowHom y) = some y := fun _ ↦ rfl
        cases b <;> simp [kroneckerArrowSieve, hinc]
      · simp }

/-- Section 5.2 (line 544): there are $5$ sieves at vertex $2$ of `KroneckerQuiver`. -/
theorem card_sieve_kronecker_v2 :
    Nat.card (Sieve ((Paths.of KroneckerQuiver).obj .v2)) = 5 := by
  change Nat.card (Sieve (ofVertex KroneckerQuiver.v2)) = 5
  rw [Nat.card_congr kroneckerSieveV2Equiv, Nat.card_eq_fintype_card]
  simp

/-- Section 5.2 (line 534): `KroneckerQuiver` still admits exactly $4$ Grothendieck topologies. -/
theorem card_grothendieckTopology_kronecker :
    Nat.card (GrothendieckTopology (Paths KroneckerQuiver)) = 4 := by
  rw [card_grothendieckTopology isAcyclic_kroneckerQuiver]
  decide

/-- Section 5.2 (lines 558–560): neither singleton-arrow sieve $\{a\}$ nor $\{b\}$ at vertex $2$ of
`KroneckerQuiver` ever occurs as the minimal covering sieve $J_G(2)$ of any Grothendieck topology
$G$. -/
theorem kroneckerSingletonSieve_ne_minCover
    (G : GrothendieckTopology (Paths KroneckerQuiver)) (b : Bool) :
    minCover G (ofVertex KroneckerQuiver.v2) ≠ kroneckerArrowSieve {b} := by
  obtain ⟨U, rfl⟩ := (grothendieckTopologyEquivSet isAcyclic_kroneckerQuiver).symm.surjective G
  change minCover (subcatTopology isAcyclic_kroneckerQuiver U)
      (ofVertex KroneckerQuiver.v2) ≠ kroneckerArrowSieve {b}
  intro h_eq
  by_cases hv2 : KroneckerQuiver.v2 ∈ U
  · have hv2' : toVertex (ofVertex KroneckerQuiver.v2) ∈ U := hv2
    rw [minCover_subcatTopology_eq_top_of_toVertex_mem isAcyclic_kroneckerQuiver hv2'] at h_eq
    have h_id : (⊤ : Sieve (ofVertex KroneckerQuiver.v2)) (𝟙 _) := trivial
    rw [h_eq] at h_id
    rcases h_id with ⟨b', -, hb'⟩
    cases hb'
  · by_cases hv1 : KroneckerQuiver.v1 ∈ U
    · let otherHom : ofVertex KroneckerQuiver.v1 ⟶ ofVertex KroneckerQuiver.v2 :=
        pathToHom (Quiver.Hom.toPath (show KroneckerQuiver.v1 ⟶ .v2 from !b))
      have hmem : minCover (subcatTopology isAcyclic_kroneckerQuiver U)
          (ofVertex KroneckerQuiver.v2) otherHom := by
        rw [mem_minCover_subcatTopology_ofVertex_iff_of_not_mem isAcyclic_kroneckerQuiver hv2]
        refine ⟨.v1, ?_, hv1⟩
        change KroneckerQuiver.v1 ∈
          preTargetVertices (Quiver.Hom.toPath (show KroneckerQuiver.v1 ⟶ .v2 from !b))
        simp [Quiver.Hom.toPath]
      have h_eq' : minCover (subcatTopology isAcyclic_kroneckerQuiver U)
          (ofVertex KroneckerQuiver.v2) = kroneckerArrowSieve {b} := h_eq
      have hmem' : kroneckerArrowSieve {b} otherHom := h_eq' ▸ hmem
      rcases hmem' with ⟨b', rfl, hb'⟩
      have hinc : kroneckerIncomingArrow? otherHom = some (!b') := rfl
      rw [hinc] at hb'
      injection hb' with hbb
      exact Bool.not_ne_self b' hbb
    · let bHom : ofVertex KroneckerQuiver.v1 ⟶ ofVertex KroneckerQuiver.v2 :=
        pathToHom (Quiver.Hom.toPath (show KroneckerQuiver.v1 ⟶ .v2 from b))
      have hmem_rhs : kroneckerArrowSieve {b} bHom := ⟨b, rfl, rfl⟩
      have h_eq' : minCover (subcatTopology isAcyclic_kroneckerQuiver U)
          (ofVertex KroneckerQuiver.v2) = kroneckerArrowSieve {b} := h_eq
      have hmem_lhs : minCover (subcatTopology isAcyclic_kroneckerQuiver U)
          (ofVertex KroneckerQuiver.v2) bHom := h_eq'.symm ▸ hmem_rhs
      rw [mem_minCover_subcatTopology_ofVertex_iff_of_not_mem isAcyclic_kroneckerQuiver hv2]
        at hmem_lhs
      rcases hmem_lhs with ⟨z, hz_pre, hzU⟩
      cases z with
      | v1 => exact hv1 hzU
      | v2 => exact hv2 hzU

/-- Section 6.7, Kronecker example (lines 994–997): for $\Sigma = \{1\}$, $\mathrm{Red}_{\{1\}}(2)$
has cardinality $2$ and $a\,y(2) \cong a\,y(1) \amalg a\,y(1)$ in $\mathrm{Sh}(C, G_{\{1\}})$. -/
noncomputable def kroneckerSheafifiedYonedaV2IsoCoprod :
    sheafifiedYoneda.{0, 0} isAcyclic_kroneckerQuiver {.v1} .v2 ≅
      sheafifiedYoneda.{0, 0} isAcyclic_kroneckerQuiver {.v1} .v1 ⨿
        sheafifiedYoneda.{0, 0} isAcyclic_kroneckerQuiver {.v1} .v1 := by
  have hv2_not : KroneckerQuiver.v2 ∉ ({.v1} : Set KroneckerQuiver) := by simp
  let boolOfArrow : ∀ {c d : KroneckerQuiver}, (c ⟶ d) → Bool
    | .v1, .v2, b => b
    | .v1, .v1, e => e.elim
    | .v2, .v1, e => e.elim
    | .v2, .v2, e => e.elim
  let redEquivBool : RedPath KroneckerQuiver {.v1} .v2 ≃ Bool :=
    { toFun := fun r ↦
        let p : Path KroneckerQuiver.v1 .v2 := r.src.prop ▸ r.path
        match p with
        | .cons _ e => boolOfArrow e
      invFun := fun b ↦
        { src := ⟨.v1, rfl⟩
          path := Quiver.Hom.toPath (show KroneckerQuiver.v1 ⟶ .v2 from b)
          length_pos := by simp
          disjoint_interior := by simp }
      left_inv := fun r ↦ by
        rcases r with ⟨⟨u, hu⟩, p, hp, hdisj⟩
        have hu1 : u = .v1 := hu
        subst hu1
        cases p with
        | @cons c _ q b =>
          cases c with
          | v2 => exact b.elim
          | v1 =>
            have hq : q = Path.nil := isAcyclic_kroneckerQuiver.eq_nil q
            subst hq
            rfl
      right_inv := fun b ↦ rfl }
  let fam : RedPath KroneckerQuiver {.v1} .v2 →
      Sheaf (subcatTopology isAcyclic_kroneckerQuiver {.v1}) (Type 0) :=
    fun r ↦ sheafifiedYoneda.{0, 0} isAcyclic_kroneckerQuiver {.v1} r.src.val
  let Y1 := sheafifiedYoneda.{0, 0} isAcyclic_kroneckerQuiver {.v1} .v1
  let famBool : Bool → Sheaf (subcatTopology isAcyclic_kroneckerQuiver {.v1}) (Type 0) :=
    fun _ ↦ Y1
  let isoSigma : (∐ fam) ≅ (∐ famBool) :=
    (Sigma.mapIso (f := fam) (g := famBool ∘ redEquivBool) fun r ↦ eqToIso (by
      dsimp [fam, famBool, Y1]
      rw [r.src.prop])) ≪≫
    Sigma.reindex redEquivBool famBool
  let isoBin : (∐ famBool) ≅ Y1 ⨿ Y1 :=
    { hom := Sigma.desc fun b ↦ if b then coprod.inl else coprod.inr
      inv := coprod.desc (Sigma.ι famBool true) (Sigma.ι famBool false)
      hom_inv_id := by
        refine Sigma.hom_ext _ _ fun b ↦ ?_
        cases b <;> simp [famBool]
      inv_hom_id :=
        coprod.hom_ext (by simp [famBool]) (by simp [famBool]) }
  exact sheafifiedYonedaIsoCoproductOfNotMem isAcyclic_kroneckerQuiver hv2_not ≪≫
    isoSigma ≪≫ isoBin

end KroneckerSection52And67

/-! ### Sections 5.3, 6.7 & Proposition 7.4 Counterexample: Type $A_3$ -/

section TypeA3Section53And67

/-- The equioriented $A_3$ quiver $1 \xrightarrow{a} 2 \xrightarrow{b} 3$ (line
569). -/
inductive EquiorientedA3 : Type
  | v1 : EquiorientedA3
  | v2 : EquiorientedA3
  | v3 : EquiorientedA3
  deriving DecidableEq

instance instFintypeEquiorientedA3 : Fintype EquiorientedA3 where
  elems := {.v1, .v2, .v3}
  complete := by rintro (_ | _ | _) <;> simp

/-- Numerical index $0, 1, 2$ of the vertices of `EquiorientedA3`. -/
@[expose] def EquiorientedA3.idx : EquiorientedA3 → ℕ
  | .v1 => 0
  | .v2 => 1
  | .v3 => 2

instance instQuiverEquiorientedA3 : Quiver.{0} EquiorientedA3 where
  Hom a b := PLift (a.idx + 1 = b.idx)

instance instFiniteHomEquiorientedA3 (a b : EquiorientedA3) : Finite (a ⟶ b) := by
  dsimp [Quiver.Hom]
  infer_instance

instance instSubsingletonHomEquiorientedA3 (a b : EquiorientedA3) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift _))

/-- Arrow $a : 1 \to 2$ of `EquiorientedA3`. -/
def a3ArrowA : EquiorientedA3.v1 ⟶ EquiorientedA3.v2 := ⟨rfl⟩

/-- Arrow $b : 2 \to 3$ of `EquiorientedA3`. -/
def a3ArrowB : EquiorientedA3.v2 ⟶ EquiorientedA3.v3 := ⟨rfl⟩

theorem equiorientedA3_idx_add_length {u w : EquiorientedA3} (p : Path u w) :
    u.idx + p.length = w.idx := by
  induction p with
  | nil => simp
  | @cons c d q e ih =>
    have he : c.idx + 1 = d.idx := e.down
    simp only [Path.length_cons]
    omega

theorem isAcyclic_equiorientedA3 : Quiver.IsAcyclic EquiorientedA3 := by
  rw [Quiver.isAcyclic_iff_forall_not_length_pos]
  intro v p hp
  have h := equiorientedA3_idx_add_length p
  omega

theorem subsingleton_path_equiorientedA3 (u w : EquiorientedA3) :
    Subsingleton (Path u w) := by
  refine ⟨fun p₁ p₂ ↦ ?_⟩
  induction p₁ with
  | nil =>
    have hlen : p₂.length = 0 := by
      have h := equiorientedA3_idx_add_length p₂
      omega
    exact (Path.eq_nil_of_length_zero p₂ hlen).symm
  | @cons b₁ c q₁ e₁ ih =>
    cases p₂ with
    | nil =>
      have h := equiorientedA3_idx_add_length (q₁.cons e₁)
      simp at h
    | @cons b₂ _ q₂ e₂ =>
      have hb_idx : b₁.idx = b₂.idx := by
        have h₁ : b₁.idx + 1 = c.idx := e₁.down
        have h₂ : b₂.idx + 1 = c.idx := e₂.down
        omega
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp [EquiorientedA3.idx] at hb_idx <;> rfl
      subst hb
      have he : e₁ = e₂ := Subsingleton.elim _ _
      subst he
      rw [ih q₂]

theorem roots_equiorientedA3 : roots EquiorientedA3 = {.v1} := by
  ext v
  cases v with
  | v1 =>
    simp only [mem_roots_iff, Set.mem_singleton_iff, iff_true]
    intro u
    exact ⟨fun e ↦ by have h := e.down; simp [EquiorientedA3.idx] at h⟩
  | v2 =>
    simp only [mem_roots_iff, Set.mem_singleton_iff, reduceCtorEq, iff_false, not_forall]
    exact ⟨.v1, fun h ↦ h.false a3ArrowA⟩
  | v3 =>
    simp only [mem_roots_iff, Set.mem_singleton_iff, reduceCtorEq, iff_false, not_forall]
    exact ⟨.v2, fun h ↦ h.false a3ArrowB⟩

/-- Section 5.3 (lines 571–572): distances from the root on `EquiorientedA3` are $(0, 1, 2)$. -/
theorem dist_equiorientedA3 :
    dist isAcyclic_equiorientedA3 .v1 = 0 ∧
      dist isAcyclic_equiorientedA3 .v2 = 1 ∧
      dist isAcyclic_equiorientedA3 .v3 = 2 := by
  have hd1 : dist isAcyclic_equiorientedA3 .v1 = 0 := by
    apply dist_eq_zero_of_mem_roots
    rw [roots_equiorientedA3]
    rfl
  have h12 : dist isAcyclic_equiorientedA3 .v1 < dist isAcyclic_equiorientedA3 .v2 :=
    dist_lt_of_arrow isAcyclic_equiorientedA3 a3ArrowA
  have h23 : dist isAcyclic_equiorientedA3 .v2 < dist isAcyclic_equiorientedA3 .v3 :=
    dist_lt_of_arrow isAcyclic_equiorientedA3 a3ArrowB
  have hle : ∀ w : EquiorientedA3, dist isAcyclic_equiorientedA3 w ≤ w.idx := by
    intro w
    refine (wellFounded_incoming isAcyclic_equiorientedA3).induction
      (C := fun z ↦ dist isAcyclic_equiorientedA3 z ≤ z.idx) w fun z ih ↦ ?_
    by_cases hz : z ∈ roots EquiorientedA3
    · rw [dist_eq_zero_of_mem_roots isAcyclic_equiorientedA3 hz]
      exact Nat.zero_le _
    · let _ : DecidablePred fun u : EquiorientedA3 ↦ Nonempty (u ⟶ z) := Classical.decPred _
      obtain ⟨hne, hdist⟩ := dist_eq_one_add_sup_of_not_mem_roots isAcyclic_equiorientedA3 hz
      obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup' hne (dist isAcyclic_equiorientedA3)
      rcases (Finset.mem_filter.mp hu).2 with ⟨e⟩
      have hiu := ih u ⟨e⟩
      have he : u.idx + 1 = z.idx := e.down
      omega
  have hle2 : dist isAcyclic_equiorientedA3 .v2 ≤ 1 := hle .v2
  have hle3 : dist isAcyclic_equiorientedA3 .v3 ≤ 2 := hle .v3
  exact ⟨hd1, by omega, by omega⟩

/-- Threshold sieve on `w : EquiorientedA3` consisting of paths into `w` of length at least `k`. -/
def a3LengthThresholdSieve (w : EquiorientedA3) (k : ℕ) :
    Sieve ((Paths.of EquiorientedA3).obj w) where
  arrows u f := k ≤ (homToOfVertexPath (z := u) (w := w) f).length
  downward_closed {u z} f hf g := by
    have hcomp : (homToOfVertexPath (z := z) (w := w) (g ≫ f)).length =
        (homToPath g).length + (homToOfVertexPath (z := u) (w := w) f).length := by
      change ((homToPath g).comp (homToOfVertexPath (z := u) (w := w) f)).length = _
      rw [Path.length_comp]
    change k ≤ (homToOfVertexPath (z := z) (w := w) (g ≫ f)).length
    change k ≤ (homToOfVertexPath (z := u) (w := w) f).length at hf
    omega

theorem exists_path_equiorientedA3_of_idx_le {u w : EquiorientedA3} (h : u.idx ≤ w.idx) :
    ∃ p : Path u w, p.length = w.idx - u.idx := by
  match u, w with
  | .v1, .v1 => exact ⟨Path.nil, rfl⟩
  | .v1, .v2 => exact ⟨a3ArrowA.toPath, rfl⟩
  | .v1, .v3 => exact ⟨(a3ArrowA.toPath).cons a3ArrowB, rfl⟩
  | .v2, .v1 => simp [EquiorientedA3.idx] at h
  | .v2, .v2 => exact ⟨Path.nil, rfl⟩
  | .v2, .v3 => exact ⟨a3ArrowB.toPath, rfl⟩
  | .v3, .v1 => simp [EquiorientedA3.idx] at h
  | .v3, .v2 => simp [EquiorientedA3.idx] at h
  | .v3, .v3 => exact ⟨Path.nil, rfl⟩

/-- Order-reversing bijection `Fin (w.idx + 2) ≃ Sieve w` on `EquiorientedA3`: $k \in \{0, \dots,
w.\mathrm{idx} + 1\}$ corresponds to `a3LengthThresholdSieve w k` (Section 5.3, lines 574–590). -/
noncomputable def equiorientedA3SieveEquivFin (w : EquiorientedA3) :
    Sieve ((Paths.of EquiorientedA3).obj w) ≃ Fin (w.idx + 2) := by
  let toThreshold (S : Sieve ((Paths.of EquiorientedA3).obj w)) : Fin (w.idx + 2) := by
    let _ : DecidablePred fun k : Fin (w.idx + 1) ↦
        a3LengthThresholdSieve w k.val ≤ S := Classical.decPred _
    exact
      if h : ∃ k : Fin (w.idx + 1), a3LengthThresholdSieve w k.val ≤ S then
        let k₀ := Finset.min' (Finset.univ.filter fun k : Fin (w.idx + 1) ↦
          a3LengthThresholdSieve w k.val ≤ S)
          (let ⟨k, hk⟩ := h; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
        ⟨k₀.val, by omega⟩
      else
        ⟨w.idx + 1, by omega⟩
  refine
    { toFun := toThreshold
      invFun := fun m ↦ a3LengthThresholdSieve w m.val
      left_inv := fun S ↦ ?_
      right_inv := fun m ↦ ?_ }
  · let _ : DecidablePred fun k : Fin (w.idx + 1) ↦
        a3LengthThresholdSieve w k.val ≤ S := Classical.decPred _
    have h_step : ∀ {u z : Paths EquiorientedA3}
        (f : u ⟶ (Paths.of EquiorientedA3).obj w)
        (g : z ⟶ (Paths.of EquiorientedA3).obj w),
        S f →
        (homToOfVertexPath (z := u) (w := w) f).length ≤
          (homToOfVertexPath (z := z) (w := w) g).length →
        S g := by
      intro u z f g hf hlen
      have hu := equiorientedA3_idx_add_length (homToOfVertexPath (z := u) (w := w) f)
      have hz := equiorientedA3_idx_add_length (homToOfVertexPath (z := z) (w := w) g)
      have hle_idx : (toVertex z).idx ≤ (toVertex u).idx := by omega
      obtain ⟨q, -⟩ := exists_path_equiorientedA3_of_idx_le hle_idx
      let qHom : z ⟶ u := homOfPath (u := z) (w := u) q
      have hgf : qHom ≫ f = g := by
        apply homToOfVertexPath_injective (R := EquiorientedA3) (z := z) (w := w)
        exact (subsingleton_path_equiorientedA3 (toVertex z) w).elim _ _
      rw [← hgf]
      exact S.downward_closed hf qHom
    by_cases hex : ∃ k : Fin (w.idx + 1), a3LengthThresholdSieve w k.val ≤ S
    · dsimp only [toThreshold]
      simp only [hex, ↓reduceDIte]
      let filt := Finset.univ.filter fun k : Fin (w.idx + 1) ↦
        a3LengthThresholdSieve w k.val ≤ S
      have hne : filt.Nonempty :=
        let ⟨k, hk⟩ := hex; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      let k₀ := filt.min' hne
      have hk₀_le : a3LengthThresholdSieve w k₀.val ≤ S :=
        (Finset.mem_filter.mp (Finset.min'_mem filt hne)).2
      apply le_antisymm hk₀_le
      intro u f hf
      let len := (homToOfVertexPath (z := u) (w := w) f).length
      have hlen_le : len ≤ w.idx := by
        have h := equiorientedA3_idx_add_length (homToOfVertexPath (z := u) (w := w) f)
        omega
      let k_f : Fin (w.idx + 1) := ⟨len, by omega⟩
      have hk_f_mem : k_f ∈ filt := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun z g hg ↦ ?_⟩
        have hg' : len ≤ (homToOfVertexPath (z := z) (w := w) g).length := hg
        exact h_step f g hf hg'
      exact Finset.min'_le filt k_f hk_f_mem
    · dsimp only [toThreshold]
      simp only [hex, ↓reduceDIte]
      ext u f
      have hnS : ¬ S f := by
        intro hf
        let len := (homToOfVertexPath (z := u) (w := w) f).length
        have hlen_le : len ≤ w.idx := by
          have h := equiorientedA3_idx_add_length (homToOfVertexPath (z := u) (w := w) f)
          omega
        refine hex ⟨⟨len, by omega⟩, fun z g hg ↦ ?_⟩
        have hg' : len ≤ (homToOfVertexPath (z := z) (w := w) g).length := hg
        exact h_step f g hf hg'
      have hnTh : ¬ a3LengthThresholdSieve w (w.idx + 1) f := by
        change ¬ (w.idx + 1 ≤ (homToOfVertexPath (z := u) (w := w) f).length)
        have h := equiorientedA3_idx_add_length (homToOfVertexPath (z := u) (w := w) f)
        omega
      simp [hnS, hnTh]
  · let _ : DecidablePred fun k : Fin (w.idx + 1) ↦
        a3LengthThresholdSieve w k.val ≤ a3LengthThresholdSieve w m.val := Classical.decPred _
    by_cases hm : m.val ≤ w.idx
    · have hex : ∃ k : Fin (w.idx + 1),
          a3LengthThresholdSieve w k.val ≤ a3LengthThresholdSieve w m.val :=
        ⟨⟨m.val, by omega⟩, le_rfl⟩
      dsimp only [toThreshold]
      simp only [hex, ↓reduceDIte]
      ext
      dsimp only
      let filt := Finset.univ.filter fun k : Fin (w.idx + 1) ↦
        a3LengthThresholdSieve w k.val ≤ a3LengthThresholdSieve w m.val
      have hne : filt.Nonempty :=
        ⟨⟨m.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      have hm_mem : (⟨m.val, by omega⟩ : Fin (w.idx + 1)) ∈ filt :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      apply le_antisymm
      · exact Fin.le_iff_val_le_val.mp (Finset.min'_le filt ⟨m.val, by omega⟩ hm_mem)
      · let k₀ := filt.min' hne
        have hk₀_le : a3LengthThresholdSieve w k₀.val ≤ a3LengthThresholdSieve w m.val :=
          (Finset.mem_filter.mp (Finset.min'_mem filt hne)).2
        have h_u_idx : w.idx - k₀.val ≤ w.idx := Nat.sub_le _ _
        have h_ex_u : ∃ u : EquiorientedA3, u.idx = w.idx - k₀.val := by
          match w, k₀ with
          | .v1, ⟨0, _⟩ => exact ⟨.v1, rfl⟩
          | .v1, ⟨_ + 1, isLt⟩ => simp [EquiorientedA3.idx] at isLt
          | .v2, ⟨0, _⟩ => exact ⟨.v2, rfl⟩
          | .v2, ⟨1, _⟩ => exact ⟨.v1, rfl⟩
          | .v2, ⟨_ + 2, isLt⟩ => simp [EquiorientedA3.idx] at isLt
          | .v3, ⟨0, _⟩ => exact ⟨.v3, rfl⟩
          | .v3, ⟨1, _⟩ => exact ⟨.v2, rfl⟩
          | .v3, ⟨2, _⟩ => exact ⟨.v1, rfl⟩
          | .v3, ⟨_ + 3, isLt⟩ => simp [EquiorientedA3.idx] at isLt
        obtain ⟨u, hu_idx⟩ := h_ex_u
        obtain ⟨p, hp_len⟩ := exists_path_equiorientedA3_of_idx_le (hu_idx ▸ h_u_idx)
        let f : ofVertex u ⟶ (Paths.of EquiorientedA3).obj w := pathToHom p
        have hf_k₀ : a3LengthThresholdSieve w k₀.val f := by
          change k₀.val ≤ p.length
          omega
        have hf_m : m.val ≤ p.length := hk₀_le f hf_k₀
        change m.val ≤ k₀.val
        omega
    · have hm_eq : m.val = w.idx + 1 := by omega
      have hnot : ¬ ∃ k : Fin (w.idx + 1),
          a3LengthThresholdSieve w k.val ≤ a3LengthThresholdSieve w m.val := by
        rintro ⟨k, hk⟩
        have h_ex_u : ∃ u : EquiorientedA3, u.idx = w.idx - k.val := by
          match w, k with
          | .v1, ⟨0, _⟩ => exact ⟨.v1, rfl⟩
          | .v1, ⟨_ + 1, isLt⟩ => simp [EquiorientedA3.idx] at isLt
          | .v2, ⟨0, _⟩ => exact ⟨.v2, rfl⟩
          | .v2, ⟨1, _⟩ => exact ⟨.v1, rfl⟩
          | .v2, ⟨_ + 2, isLt⟩ => simp [EquiorientedA3.idx] at isLt
          | .v3, ⟨0, _⟩ => exact ⟨.v3, rfl⟩
          | .v3, ⟨1, _⟩ => exact ⟨.v2, rfl⟩
          | .v3, ⟨2, _⟩ => exact ⟨.v1, rfl⟩
          | .v3, ⟨_ + 3, isLt⟩ => simp [EquiorientedA3.idx] at isLt
        obtain ⟨u, hu_idx⟩ := h_ex_u
        obtain ⟨p, hp_len⟩ := exists_path_equiorientedA3_of_idx_le (hu_idx ▸ Nat.sub_le w.idx k.val)
        let f : ofVertex u ⟶ (Paths.of EquiorientedA3).obj w := pathToHom p
        have hf_k : a3LengthThresholdSieve w k.val f := by
          change k.val ≤ p.length
          omega
        have hf_m : m.val ≤ p.length := hk f hf_k
        omega
      dsimp only [toThreshold]
      simp only [hnot, ↓reduceDIte]
      ext
      exact hm_eq.symm

/-- Section 5.3 (lines 574–586): sieve counts on `EquiorientedA3` are $(2, 3, 4)$. -/
theorem card_sieves_equiorientedA3 :
    Nat.card (Sieve ((Paths.of EquiorientedA3).obj .v1)) = 2 ∧
      Nat.card (Sieve ((Paths.of EquiorientedA3).obj .v2)) = 3 ∧
      Nat.card (Sieve ((Paths.of EquiorientedA3).obj .v3)) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_congr (equiorientedA3SieveEquivFin .v1), Nat.card_eq_fintype_card]
    rfl
  · rw [Nat.card_congr (equiorientedA3SieveEquivFin .v2), Nat.card_eq_fintype_card]
    rfl
  · rw [Nat.card_congr (equiorientedA3SieveEquivFin .v3), Nat.card_eq_fintype_card]
    rfl

/-- Section 5.3 (lines 579–586): the $4$ sieves at vertex $3$ of `EquiorientedA3` form a strict
4-element chain $\varnothing < \{ba\} < \{ba, b\} < t_3$. -/
theorem strict_chain_sieves_equiorientedA3_v3 :
    a3LengthThresholdSieve .v3 3 = ⊥ ∧
      a3LengthThresholdSieve .v3 0 = ⊤ ∧
      a3LengthThresholdSieve .v3 3 < a3LengthThresholdSieve .v3 2 ∧
      a3LengthThresholdSieve .v3 2 < a3LengthThresholdSieve .v3 1 ∧
      a3LengthThresholdSieve .v3 1 < a3LengthThresholdSieve .v3 0 := by
  have hne : ∀ i j : Fin 4, i ≠ j →
      a3LengthThresholdSieve .v3 i.val ≠ a3LengthThresholdSieve .v3 j.val :=
    fun i j hij h ↦ hij ((equiorientedA3SieveEquivFin .v3).symm.injective h)
  have hle : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      a3LengthThresholdSieve .v3 k₂ ≤ a3LengthThresholdSieve .v3 k₁ := by
    intro k₁ k₂ h u f hf
    have hf' : k₂ ≤ (homToOfVertexPath (z := u) (w := .v3) f).length := hf
    exact show k₁ ≤ (homToOfVertexPath (z := u) (w := .v3) f).length from le_trans h hf'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext u f
    simp only [Sieve.bot_apply, iff_false]
    change ¬ (3 ≤ (homToOfVertexPath (z := u) (w := .v3) f).length)
    have h := equiorientedA3_idx_add_length (homToOfVertexPath (z := u) (w := .v3) f)
    change (toVertex u).idx + _ = 2 at h
    omega
  · ext u f
    simp only [Sieve.top_apply, iff_true]
    exact Nat.zero_le _
  · exact lt_of_le_of_ne (hle 2 3 (by omega)) (hne ⟨3, by omega⟩ ⟨2, by omega⟩ (by decide))
  · exact lt_of_le_of_ne (hle 1 2 (by omega)) (hne ⟨2, by omega⟩ ⟨1, by omega⟩ (by decide))
  · exact lt_of_le_of_ne (hle 0 1 (by omega)) (hne ⟨1, by omega⟩ ⟨0, by omega⟩ (by decide))

/-- Section 5.3 (line 571): `EquiorientedA3` admits $8$ Grothendieck topologies. -/
theorem card_grothendieckTopology_equiorientedA3 :
    Nat.card (GrothendieckTopology (Paths EquiorientedA3)) = 8 := by
  rw [card_grothendieckTopology isAcyclic_equiorientedA3]
  decide

theorem a3_preTarget_v2_iff {v : EquiorientedA3} (p : Path v .v3) :
    EquiorientedA3.v2 ∈ preTargetVertices p ↔ 1 ≤ p.length := by
  cases p with
  | nil => simp
  | @cons b _ q e =>
    have hb2 : b = .v2 := by
      have he : b.idx + 1 = 2 := e.down
      cases b <;> simp [EquiorientedA3.idx] at he; rfl
    subst hb2
    simp

theorem a3_preTarget_v1_iff {v : EquiorientedA3} (p : Path v .v3) :
    EquiorientedA3.v1 ∈ preTargetVertices p ↔ 2 ≤ p.length := by
  cases p with
  | nil => simp
  | @cons b _ q e =>
    have hb2 : b = .v2 := by
      have he : b.idx + 1 = 2 := e.down
      cases b <;> simp [EquiorientedA3.idx] at he; rfl
    subst hb2
    cases q with
    | nil => simp
    | @cons c _ r e' =>
      have hc1 : c = .v1 := by
        have he' : c.idx + 1 = 1 := e'.down
        cases c <;> simp [EquiorientedA3.idx] at he'; rfl
      subst hc1
      simp

/-- Section 5.3 (lines 612–615): every sieve $S$ on vertex $3$ of `EquiorientedA3` arises as
$J_G(3)$ for some Grothendieck topology $G$ (unlike `KroneckerQuiver`). -/
theorem surjective_minCover_equiorientedA3_v3 :
    Function.Surjective
      (fun G : GrothendieckTopology (Paths EquiorientedA3) ↦
        minCover G ((Paths.of EquiorientedA3).obj .v3)) := by
  intro S
  let m := equiorientedA3SieveEquivFin .v3 S
  have hS : a3LengthThresholdSieve .v3 m.val = S :=
    (equiorientedA3SieveEquivFin .v3).symm_apply_apply S
  rw [← hS]
  rcases m with ⟨_ | _ | _ | _ | n, hn⟩
  · refine ⟨subcatTopology isAcyclic_equiorientedA3 {.v3}, ?_⟩
    dsimp only
    have hv3_mem : toVertex (ofVertex EquiorientedA3.v3) ∈
        ({.v3} : Set EquiorientedA3) := by simp
    change minCover (subcatTopology isAcyclic_equiorientedA3 {.v3}) (ofVertex .v3) =
      a3LengthThresholdSieve .v3 0
    rw [minCover_subcatTopology_eq_top_of_toVertex_mem isAcyclic_equiorientedA3 hv3_mem,
      strict_chain_sieves_equiorientedA3_v3.2.1]
    rfl
  · refine ⟨subcatTopology isAcyclic_equiorientedA3 {.v2}, ?_⟩
    change minCover (subcatTopology isAcyclic_equiorientedA3 {.v2}) (ofVertex .v3) =
      a3LengthThresholdSieve .v3 1
    ext u f
    have hv3 : EquiorientedA3.v3 ∉ ({.v2} : Set EquiorientedA3) := by simp
    change minCover (subcatTopology isAcyclic_equiorientedA3 {.v2}) (ofVertex .v3) f ↔ _
    rw [mem_minCover_subcatTopology_ofVertex_iff_of_not_mem isAcyclic_equiorientedA3 hv3]
    let p := homToOfVertexPath (z := u) (w := .v3) f
    change (∃ x ∈ preTargetVertices p, x ∈ ({.v2} : Set EquiorientedA3)) ↔ 1 ≤ p.length
    simpa only [Set.mem_singleton_iff, exists_eq_right] using a3_preTarget_v2_iff p
  · refine ⟨subcatTopology isAcyclic_equiorientedA3 {.v1}, ?_⟩
    change minCover (subcatTopology isAcyclic_equiorientedA3 {.v1}) (ofVertex .v3) =
      a3LengthThresholdSieve .v3 2
    ext u f
    have hv3 : EquiorientedA3.v3 ∉ ({.v1} : Set EquiorientedA3) := by simp
    change minCover (subcatTopology isAcyclic_equiorientedA3 {.v1}) (ofVertex .v3) f ↔ _
    rw [mem_minCover_subcatTopology_ofVertex_iff_of_not_mem isAcyclic_equiorientedA3 hv3]
    let p := homToOfVertexPath (z := u) (w := .v3) f
    change (∃ x ∈ preTargetVertices p, x ∈ ({.v1} : Set EquiorientedA3)) ↔ 2 ≤ p.length
    simpa only [Set.mem_singleton_iff, exists_eq_right] using a3_preTarget_v1_iff p
  · refine ⟨subcatTopology isAcyclic_equiorientedA3 ∅, ?_⟩
    dsimp only
    rw [strict_chain_sieves_equiorientedA3_v3.1]
    change minCover (subcatTopology isAcyclic_equiorientedA3 ∅) (ofVertex .v3) = ⊥
    ext u f
    have hv3 : EquiorientedA3.v3 ∉ (∅ : Set EquiorientedA3) := by simp
    change minCover (subcatTopology isAcyclic_equiorientedA3 ∅) (ofVertex .v3) f ↔ False
    rw [mem_minCover_subcatTopology_ofVertex_iff_of_not_mem isAcyclic_equiorientedA3 hv3]
    simp
  · simp [EquiorientedA3.idx] at hn; omega

/-- Sink-oriented $A_3$ quiver $1 \to 2 \leftarrow 3$ (Remark in Section 5.3, lines 621–626). -/
inductive SinkA3 : Type
  | v1 : SinkA3
  | v2 : SinkA3
  | v3 : SinkA3
  deriving DecidableEq

instance instFintypeSinkA3 : Fintype SinkA3 where
  elems := {.v1, .v2, .v3}
  complete := by rintro (_ | _ | _) <;> simp

instance instQuiverSinkA3 : Quiver.{0} SinkA3 where
  Hom a b := PLift ((a = .v1 ∨ a = .v3) ∧ b = .v2)

instance instFiniteHomSinkA3 (a b : SinkA3) : Finite (a ⟶ b) := by
  dsimp [Quiver.Hom]
  infer_instance

theorem isAcyclic_sinkA3 : Quiver.IsAcyclic SinkA3 := by
  let rk : SinkA3 → ℕ | .v1 => 0 | .v3 => 0 | .v2 => 1
  have hrk : ∀ {a b : SinkA3} (p : Path a b), 0 < p.length → rk a < rk b := by
    intro a b p hp
    induction p with
    | nil => simp at hp
    | @cons c d q e _ =>
      rcases e.down with ⟨hc1 | hc3, rfl⟩
      · subst hc1
        cases q with
        | nil => decide
        | @cons x _ _ e' => rcases e'.down with ⟨_, hx⟩; cases hx
      · subst hc3
        cases q with
        | nil => decide
        | @cons x _ _ e' => rcases e'.down with ⟨_, hx⟩; cases hx
  rw [Quiver.isAcyclic_iff_forall_not_length_pos]
  exact fun v p hp ↦ Nat.lt_irrefl _ (hrk p hp)

/-- Source-oriented $A_3$ quiver $1 \leftarrow 2 \to 3$ (Remark in Section 5.3, lines 621–626). -/
inductive SourceA3 : Type
  | v1 : SourceA3
  | v2 : SourceA3
  | v3 : SourceA3
  deriving DecidableEq

instance instFintypeSourceA3 : Fintype SourceA3 where
  elems := {.v1, .v2, .v3}
  complete := by rintro (_ | _ | _) <;> simp

instance instQuiverSourceA3 : Quiver.{0} SourceA3 where
  Hom a b := PLift (a = .v2 ∧ (b = .v1 ∨ b = .v3))

instance instFiniteHomSourceA3 (a b : SourceA3) : Finite (a ⟶ b) := by
  dsimp [Quiver.Hom]
  infer_instance

theorem isAcyclic_sourceA3 : Quiver.IsAcyclic SourceA3 := by
  let rk : SourceA3 → ℕ | .v2 => 0 | .v1 => 1 | .v3 => 1
  have hrk : ∀ {a b : SourceA3} (p : Path a b), 0 < p.length → rk a < rk b := by
    intro a b p hp
    induction p with
    | nil => simp at hp
    | @cons c d q e _ =>
      rcases e.down with ⟨rfl, hd1 | hd3⟩ <;> subst d
      · cases q with
        | nil => decide
        | @cons x _ _ e' => rcases e'.down with ⟨_, hx | hx⟩ <;> cases hx
      · cases q with
        | nil => decide
        | @cons x _ _ e' => rcases e'.down with ⟨_, hx | hx⟩ <;> cases hx
  rw [Quiver.isAcyclic_iff_forall_not_length_pos]
  exact fun v p hp ↦ Nat.lt_irrefl _ (hrk p hp)

/-- Remark in Section 5.3 (lines 621–626): `SinkA3` (with two roots $\{1, 3\}$) and `SourceA3`
(with one root $\{2\}$) both still admit $8$ Grothendieck topologies. -/
theorem remark_alternate_orientations_A3 :
    roots SinkA3 = {.v1, .v3} ∧
      roots SourceA3 = {.v2} ∧
      Nat.card (GrothendieckTopology (Paths SinkA3)) = 8 ∧
      Nat.card (GrothendieckTopology (Paths SourceA3)) = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v
    cases v with
    | v1 =>
      simp only [mem_roots_iff, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
      exact fun _ ↦ ⟨fun e ↦ by rcases e.down with ⟨_, h⟩; cases h⟩
    | v3 =>
      simp only [mem_roots_iff, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_true,
        iff_true]
      exact fun _ ↦ ⟨fun e ↦ by rcases e.down with ⟨_, h⟩; cases h⟩
    | v2 =>
      simp only [mem_roots_iff, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self,
        iff_false, not_forall]
      exact ⟨.v1, fun h ↦ h.false ⟨⟨Or.inl rfl, rfl⟩⟩⟩
  · ext v
    cases v with
    | v2 =>
      simp only [mem_roots_iff, Set.mem_singleton_iff, iff_true]
      exact fun _ ↦ ⟨fun e ↦ by rcases e.down with ⟨_, h | h⟩ <;> cases h⟩
    | v1 =>
      simp only [mem_roots_iff, Set.mem_singleton_iff, reduceCtorEq, iff_false, not_forall]
      exact ⟨.v2, fun h ↦ h.false ⟨⟨rfl, Or.inl rfl⟩⟩⟩
    | v3 =>
      simp only [mem_roots_iff, Set.mem_singleton_iff, reduceCtorEq, iff_false, not_forall]
      exact ⟨.v2, fun h ↦ h.false ⟨⟨rfl, Or.inr rfl⟩⟩⟩
  · rw [card_grothendieckTopology isAcyclic_sinkA3]
    decide
  · rw [card_grothendieckTopology isAcyclic_sourceA3]
    decide

/-- Section 6.7 (lines 987–990): on `EquiorientedA3` with $\Sigma = \{1, 3\}$, the reduced quiver
has a unique arrow $1 \to 3$ (the composite $ba$ with strict interior vertex $2$ deleted), whereas
$Q$ itself has no direct arrow $1 \to 3$. -/
theorem equiorientedA3_reducedQuiver_v1_v3 :
    let u₁ : ReducedQuiver EquiorientedA3 {.v1, .v3} := ⟨.v1, by simp⟩
    let u₃ : ReducedQuiver EquiorientedA3 {.v1, .v3} := ⟨.v3, by simp⟩
    IsEmpty (EquiorientedA3.v1 ⟶ EquiorientedA3.v3) ∧ Nonempty (u₁ ⟶ u₃) ∧
      Subsingleton (u₁ ⟶ u₃) := by
  intro u₁ u₃
  refine ⟨⟨fun e ↦ by have h := e.down; simp [EquiorientedA3.idx] at h⟩, ?_, ?_⟩
  · refine ⟨{ path := (a3ArrowA.toPath).cons a3ArrowB
              length_pos := by simp
              disjoint_interior := ?_ }⟩
    rw [strictInteriorVertices_cons_of_length_pos (by simp) a3ArrowB, strictInteriorVertices_toPath]
    simp
  · refine ⟨fun e₁ e₂ ↦ ReducedArrow.ext ?_⟩
    exact (subsingleton_path_equiorientedA3 .v1 .v3).elim _ _

/-- Section 6.7 (lines 991–993): on `EquiorientedA3` with $\Sigma = \{2\}$, the reduced quiver has a
single vertex and no arrows. -/
theorem equiorientedA3_reducedQuiver_v2 :
    let u₂ : ReducedQuiver EquiorientedA3 {.v2} := ⟨.v2, rfl⟩
    Nonempty (Unique (ReducedQuiver EquiorientedA3 {.v2})) ∧ IsEmpty (u₂ ⟶ u₂) := by
  intro u₂
  refine ⟨⟨{ default := u₂
             uniq := fun ⟨x, hx⟩ ↦ ReducedQuiver.ext (Set.mem_singleton_iff.mp hx) }⟩,
    ⟨fun e ↦ ?_⟩⟩
  have hnil := isAcyclic_equiorientedA3.eq_nil e.path
  have hlen := e.length_pos
  rw [hnil] at hlen
  exact Nat.lt_irrefl 0 hlen

end TypeA3Section53And67

end Papers.arxiv_2510_23580
