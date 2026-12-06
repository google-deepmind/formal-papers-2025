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

public import «Papers».arxiv_2510_23580.ConsistentSieves
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import TauCeti.RepresentationTheory.Quiver.LastArrow

/-!
# Covering Sieves, Reduced Quivers, and the Sheaf Characterization

Formalizes Sections 6.1–6.3 of Schmid–Tohmé–Chin (`arXiv:2510.23580`):
- `minCover_subcatTopology_of_mem` and `mem_minCover_subcatTopology_iff_of_not_mem`
  (Lemma 6.1): explicit description of minimal covers $J_\Sigma(w)$ via
  $V^{\circ}(f) \cap \Sigma \neq \varnothing$.
- `isSheaf_subcatTopology_iff_forall_minCover` (Lemma 6.2).
- `ReducedQuiver`, `RedPath`, `isAcyclic_reducedQuiver`, and `finite_hom_reducedQuiver`
  (Definition 6.3).
- `reducedToPaths`, `reducedPathEquiv`, and `reducedPathsEquivFullSubcat`
  (Lemma 6.4: $C|_\Sigma$ is the path category of $Q_\Sigma$).
- `unrolledMap`, `thetaSet`, `isSheaf_subcatTopology_iff_unrolled`,
  `unrolled_bijective_iff_thetaSet_bijective`, `isSheaf_subcatTopology_tfae`, and
  `existsUnique_of_isSheaf_of_forall_isEmpty_path` (Proposition 6.5).
-/

namespace Papers.arxiv_2510_23580

public section

open CategoryTheory Opposite Quiver TauCeti

universe u v u₁ v₁ w'

section PathCategoryHelpers

/-- Explicit vertex projection `Paths R → R` keeping expressions type-correct at `implicit`
transparency. -/
@[expose] def toVertex {R : Type u₁} (x : Paths R) : R := x

/-- Explicit object embedding `R → Paths R` not unfolded by `Paths.of_obj` or `dsimp only`. -/
@[expose] def ofVertex {R : Type u₁} (x : R) : Paths R := x

@[simp]
theorem toVertex_ofVertex {R : Type u₁} (x : R) :
    toVertex (ofVertex x) = x := rfl

@[simp]
theorem toVertex_of {R : Type u₁} [Quiver.{v₁} R] (x : R) :
    toVertex ((Paths.of R).obj x) = x := rfl

theorem ofVertex_toVertex {R : Type u₁} (x : Paths R) :
    ofVertex (toVertex x) = x := rfl

/-- Underlying path in $R$ of a morphism in `Paths R`. -/
@[expose] def homToPath {R : Type u₁} [Quiver.{v₁} R] {u w : Paths R} (f : u ⟶ w) :
    Path (toVertex u) (toVertex w) := f

/-- Morphism `u ⟶ w` in `Paths R` from a path `Path (toVertex u) (toVertex w)`. -/
@[expose] def homOfPath {R : Type u₁} [Quiver.{v₁} R] {u w : Paths R}
    (p : Path (toVertex u) (toVertex w)) : u ⟶ w := p

/-- Morphism `ofVertex u ⟶ ofVertex w` in `Paths R` associated to a path `Path u w`. -/
@[expose] def pathToHom {R : Type u₁} [Quiver.{v₁} R] {u w : R} (p : Path u w) :
    ofVertex u ⟶ ofVertex w := p

/-- Underlying path `Path u w` of a morphism `ofVertex u ⟶ ofVertex w` in `Paths R`. -/
@[expose] def ofVertexHomToPath {R : Type u₁} [Quiver.{v₁} R] {u w : R}
    (f : ofVertex u ⟶ ofVertex w) : Path u w := f

/-- Underlying path `Path (toVertex z) w` of a morphism `z ⟶ ofVertex w` in `Paths R`. -/
@[expose] def homToOfVertexPath {R : Type u₁} [Quiver.{v₁} R] {z : Paths R} {w : R}
    (f : z ⟶ ofVertex w) : Path (toVertex z) w := f

/-- Morphism `z ⟶ ofVertex w` in `Paths R` from `Path (toVertex z) w`. -/
@[expose] def homToOfVertex {R : Type u₁} [Quiver.{v₁} R] {z : Paths R} {w : R}
    (p : Path (toVertex z) w) : z ⟶ ofVertex w := p

theorem ofVertexHomToPath_injective {R : Type u₁} [Quiver.{v₁} R] {u w : R} :
    Function.Injective (ofVertexHomToPath (R := R) (u := u) (w := w)) :=
  fun _ _ h ↦ h

theorem homToOfVertexPath_injective {R : Type u₁} [Quiver.{v₁} R] {z : Paths R} {w : R} :
    Function.Injective (homToOfVertexPath (R := R) (z := z) (w := w)) :=
  fun _ _ h ↦ h

@[simp]
theorem ofVertexHomToPath_pathToHom {R : Type u₁} [Quiver.{v₁} R] {u w : R} (p : Path u w) :
    ofVertexHomToPath (pathToHom p) = p := rfl

@[simp]
theorem ofVertexHomToPath_id {R : Type u₁} [Quiver.{v₁} R] (w : R) :
    ofVertexHomToPath (𝟙 (ofVertex w)) = (Path.nil : Path w w) := rfl

theorem homToOfVertexPath_comp {R : Type u₁} [Quiver.{v₁} R] {z₁ z₂ : Paths R} {w : R}
    (g : z₂ ⟶ z₁) (f : z₁ ⟶ ofVertex w) :
    homToOfVertexPath (g ≫ f) = (homToPath g).comp (homToOfVertexPath f) := rfl

@[simp]
theorem homToOfVertexPath_homToOfVertex {R : Type u₁} [Quiver.{v₁} R] {z : Paths R} {w : R}
    (p : Path (toVertex z) w) :
    homToOfVertexPath (homToOfVertex (z := z) p) = p := rfl

theorem homToOfVertex_comp {R : Type u₁} [Quiver.{v₁} R] {z₂ z₁ : Paths R} {w : R}
    (g : Path (toVertex z₂) (toVertex z₁)) (p : Path (toVertex z₁) w) :
    homToOfVertex (z := z₂) (g.comp p) = homOfPath (u := z₂) (w := z₁) g ≫ homToOfVertex p := rfl

theorem homToOfVertex_comp_pathToHom {R : Type u₁} [Quiver.{v₁} R] {z : Paths R} {u w : R}
    (p : Path (toVertex z) u) (q : Path u w) :
    homToOfVertex p ≫ pathToHom q = homToOfVertex (p.comp q) := rfl

@[simp]
theorem homToOfVertex_homToOfVertexPath {R : Type u₁} [Quiver.{v₁} R] {z : Paths R} {w : R}
    (f : z ⟶ ofVertex w) :
    homToOfVertex (homToOfVertexPath f) = f := rfl

/-- Equivalence `(ofVertex u ⟶ ofVertex w) ≃ Path u w` in `Paths R`. -/
@[expose] def ofVertexHomEquivPath {R : Type u₁} [Quiver.{v₁} R] (u w : R) :
    (ofVertex u ⟶ ofVertex w) ≃ Path u w where
  toFun := ofVertexHomToPath
  invFun := pathToHom
  left_inv _ := rfl
  right_inv _ := rfl

theorem homToPath_injective {R : Type u₁} [Quiver.{v₁} R] {u w : Paths R} :
    Function.Injective (homToPath (R := R) (u := u) (w := w)) :=
  fun _ _ h ↦ h

@[simp]
theorem homToPath_id {R : Type u₁} [Quiver.{v₁} R] (w : Paths R) :
    homToPath (𝟙 w) = (Path.nil : Path (toVertex w) (toVertex w)) := rfl

theorem homToPath_comp {R : Type u₁} [Quiver.{v₁} R] {u x w : Paths R} (f : u ⟶ x) (g : x ⟶ w) :
    homToPath (f ≫ g) = (homToPath f).comp (homToPath g) := rfl

@[simp]
theorem homToPath_homOfPath {R : Type u₁} [Quiver.{v₁} R] {u w : Paths R}
    (p : Path (toVertex u) (toVertex w)) :
    homToPath (homOfPath (u := u) (w := w) p) = p := rfl

@[simp]
theorem homOfPath_homToPath {R : Type u₁} [Quiver.{v₁} R] {u w : Paths R} (f : u ⟶ w) :
    homOfPath (homToPath f) = f := rfl

theorem homOfPath_comp {R : Type u₁} [Quiver.{v₁} R] {u x w : Paths R}
    (p : Path (toVertex u) (toVertex x)) (q : Path (toVertex x) (toVertex w)) :
    homOfPath (u := u) (w := w) (p.comp q) =
      homOfPath (u := u) (w := x) p ≫ homOfPath (u := x) (w := w) q := rfl

@[simp]
theorem homToPath_pathToHom {R : Type u₁} [Quiver.{v₁} R] {u w : R} (p : Path u w) :
    homToPath (pathToHom p) = p := rfl

@[simp]
theorem pathToHom_nil {R : Type u₁} [Quiver.{v₁} R] (w : R) :
    pathToHom (Path.nil : Path w w) = 𝟙 (ofVertex w) := rfl

@[simp]
theorem pathToHom_comp {R : Type u₁} [Quiver.{v₁} R] {u x w : R} (p : Path u x) (q : Path x w) :
    pathToHom (p.comp q) = pathToHom p ≫ pathToHom q := rfl

@[simp]
theorem pathToHom_toPath {R : Type u₁} [Quiver.{v₁} R] {u w : R} (a : u ⟶ w) :
    pathToHom a.toPath = (Paths.of R).map a := rfl

@[simp]
theorem pathToHom_cons {R : Type u₁} [Quiver.{v₁} R] {u x w : R} (p : Path u x) (a : x ⟶ w) :
    pathToHom (p.cons a) = pathToHom p ≫ (Paths.of R).map a := rfl

/-- Equivalence `(u ⟶ w) ≃ Path (toVertex u) (toVertex w)` in `Paths R`. -/
@[expose] def homEquivPath {R : Type u₁} [Quiver.{v₁} R] (u w : Paths R) :
    (u ⟶ w) ≃ Path (toVertex u) (toVertex w) where
  toFun := homToPath
  invFun := homOfPath
  left_inv _ := rfl
  right_inv _ := rfl

end PathCategoryHelpers

section CoveringSievesAndMinimalTest

variable {Q : Type u} [Quiver.{v} Q]

/-- Set $V^{\circ}(f)$ of pre-target vertices of a morphism $f : u \to w$ in `Paths Q`. -/
@[expose] def homPreTargetVertices {u w : Paths Q} (f : u ⟶ w) : Set Q :=
  preTargetVertices (homToPath f)

@[simp]
theorem homPreTargetVertices_id (w : Paths Q) :
    homPreTargetVertices (𝟙 w) = ∅ :=
  preTargetVertices_nil (toVertex w)

@[simp]
theorem homPreTargetVertices_eqToHom {u w : Paths Q} (h : u = w) :
    homPreTargetVertices (eqToHom h) = ∅ := by
  cases h
  exact homPreTargetVertices_id u

theorem homPreTargetVertices_comp_arrow {u : Paths Q} {y w : Q}
    (g : u ⟶ (Paths.of Q).obj y) (a : y ⟶ w) :
    homPreTargetVertices (g ≫ (Paths.of Q).map a) = insert y (homPreTargetVertices g) :=
  preTargetVertices_cons (homToPath g) a

@[simp]
theorem homPreTargetVertices_pathToHom {u w : Q} (p : Path u w) :
    homPreTargetVertices (pathToHom p) = preTargetVertices p := rfl

/-- Lemma 6.1, first case (line 675): if $w \in \Sigma$, then
$J_\Sigma(w) = t_w$. -/
theorem minCover_subcatTopology_of_mem [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {U : Set Q} {w : Q} (hw : w ∈ U) :
    minCover (subcatTopology hQ U) ((Paths.of Q).obj w) = ⊤ := by
  rw [minCover_subcatTopology]
  exact (subcatConsistent_eq_top_iff hQ U w).mpr hw

/-- Lemma 6.1, second case (lines 675–682): if $w \notin \Sigma$, then
$J_\Sigma(w) = \{ f \text{ a path into } w \mid V^{\circ}(f) \cap \Sigma \neq \varnothing \}$. -/
theorem mem_minCover_subcatTopology_iff_of_not_mem [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {U : Set Q} {w : Q} (hw : w ∉ U) {u : Paths Q} (f : u ⟶ (Paths.of Q).obj w) :
    minCover (subcatTopology hQ U) ((Paths.of Q).obj w) f ↔
      (homPreTargetVertices f ∩ U).Nonempty := by
  rw [minCover_subcatTopology]
  revert hw u f
  refine (wellFounded_incoming hQ).induction
    (C := fun x : Q ↦ x ∉ U → ∀ {u : Paths Q} (f : u ⟶ (Paths.of Q).obj x),
      subcatConsistent hQ U ((Paths.of Q).obj x) f ↔ (homPreTargetVertices f ∩ U).Nonempty)
    w fun x ih hx u f ↦ ?_
  have hne : subcatConsistent hQ U ((Paths.of Q).obj x) ≠ ⊤ :=
    mt (subcatConsistent_eq_top_iff hQ U x).mp hx
  rw [(isConsistent_subcatConsistent hQ U).eq_incomingUnion_of_ne_top hne]
  rcases eq_id_or_exists_last_arrow f with ⟨hu, hf_eq⟩ | ⟨y, g, a, rfl⟩
  · constructor
    · intro hf
      have hid : incomingUnion (subcatConsistent hQ U) x (𝟙 ((Paths.of Q).obj x)) := by
        simpa [hf_eq] using (incomingUnion (subcatConsistent hQ U) x).downward_closed hf
          (eqToHom hu.symm)
      exact False.elim (not_incomingUnion_id _ _ hid)
    · rw [hf_eq, homPreTargetVertices_eqToHom]
      rintro ⟨_, ⟨⟨⟩, -⟩⟩
  · have hlhs : incomingUnion (subcatConsistent hQ U) x (g ≫ (Paths.of Q).map a) ↔
        subcatConsistent hQ U ((Paths.of Q).obj y) g := by
      rw [mem_incomingUnion_iff]
      constructor
      · rintro ⟨q, b, hb⟩
        by_cases heq : (⟨y, a⟩ : Σ q : Q, q ⟶ x) = ⟨q, b⟩
        · injection heq with hq ha
          subst hq
          have ha' : a = b := eq_of_heq ha
          subst ha'
          have hmem : (arrowPush a (subcatConsistent hQ U ((Paths.of Q).obj y))).pullback
              ((Paths.of Q).map a) g := by
            rw [Sieve.pullback_apply]
            exact hb
          rwa [pullback_arrowPush_self] at hmem
        · have hbot := pullback_arrowPush_of_ne heq
            (subcatConsistent hQ U ((Paths.of Q).obj q)) (𝟙 ((Paths.of Q).obj y))
          have hmem : (arrowPush b (subcatConsistent hQ U ((Paths.of Q).obj q))).pullback
              (𝟙 ((Paths.of Q).obj y) ≫ (Paths.of Q).map a) g := by
            rw [Sieve.pullback_apply, Category.id_comp]
            exact hb
          rw [hbot] at hmem
          exact False.elim hmem
      · intro hg
        exact ⟨y, a, (arrowPush_apply a _ _).mpr ⟨g, hg, rfl⟩⟩
    rw [hlhs, homPreTargetVertices_comp_arrow]
    by_cases hy : y ∈ U
    · have htop : subcatConsistent hQ U ((Paths.of Q).obj y) = ⊤ :=
        (subcatConsistent_eq_top_iff hQ U y).mpr hy
      rw [htop]
      exact ⟨fun _ ↦ ⟨y, Set.mem_insert y _, hy⟩, fun _ ↦ Sieve.top_apply g⟩
    · rw [ih y ⟨a⟩ hy g]
      constructor
      · rintro ⟨z, hz_g, hz_U⟩
        exact ⟨z, Set.mem_insert_of_mem y hz_g, hz_U⟩
      · rintro ⟨z, hz_ins, hz_U⟩
        rcases Set.mem_insert_iff.mp hz_ins with rfl | hz_g
        · exact False.elim (hy hz_U)
        · exact ⟨z, hz_g, hz_U⟩

theorem minCover_subcatTopology_ofVertex_of_mem [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {U : Set Q} {w : Q} (hw : w ∈ U) :
    minCover (subcatTopology hQ U) (ofVertex w) = ⊤ :=
  minCover_subcatTopology_of_mem hQ hw

theorem minCover_subcatTopology_eq_top_of_toVertex_mem [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {U : Set Q} {v : Paths Q} (hv : toVertex v ∈ U) :
    minCover (subcatTopology hQ U) v = ⊤ :=
  minCover_subcatTopology_of_mem hQ hv

theorem mem_minCover_subcatTopology_ofVertex_iff_of_not_mem [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {U : Set Q} {w : Q} (hw : w ∉ U) {u : Paths Q} (f : u ⟶ ofVertex w) :
    minCover (subcatTopology hQ U) (ofVertex w) f ↔
      (homPreTargetVertices f ∩ U).Nonempty :=
  mem_minCover_subcatTopology_iff_of_not_mem hQ hw f

theorem mem_minCover_subcatTopology_iff_of_toVertex_not_mem [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {U : Set Q} {v : Paths Q} (hv : toVertex v ∉ U) {u : Paths Q} (f : u ⟶ v) :
    minCover (subcatTopology hQ U) v f ↔
      (homPreTargetVertices f ∩ U).Nonempty :=
  mem_minCover_subcatTopology_iff_of_not_mem hQ hv f

/-- Lemma 6.2: a presheaf $F$ is a $G_\Sigma$-sheaf if and only if $F$
satisfies the sheaf condition with respect to the minimal cover $J_\Sigma(v)$ at every vertex $v$
simultaneously. -/
theorem isSheaf_subcatTopology_iff_forall_minCover [Finite Q] (hQ : Quiver.IsAcyclic Q)
    (U : Set Q) (F : (Paths Q)ᵒᵖ ⥤ Type w') :
    Presieve.IsSheaf (subcatTopology hQ U) F ↔
      ∀ v : Paths Q, Presieve.IsSheafFor F (minCover (subcatTopology hQ U) v : Presieve v) := by
  constructor
  · intro hF v
    exact hF (minCover (subcatTopology hQ U) v) (by simp)
  · intro hmin
    have hsep : Presieve.IsSeparated (subcatTopology hQ U) F := by
      intro v T hT s t₁ t₂ ht₁ ht₂
      have hle_sieve : minCover (subcatTopology hQ U) v ≤ T := by
        rw [minCover_subcatTopology]
        exact (mem_subcatTopology_iff hQ U).mp hT
      have hle : (minCover (subcatTopology hQ U) v : Presieve v) ≤ T :=
        fun _ f hf ↦ hle_sieve f hf
      exact (hmin v).isSeparatedFor (s.restrict hle) t₁ t₂
        (fun u f hf ↦ ht₁ f (hle u f hf)) (fun u f hf ↦ ht₂ f (hle u f hf))
    refine hsep.isSheaf fun v T hT s hs ↦ ?_
    have hle_sieve : minCover (subcatTopology hQ U) v ≤ T := by
      rw [minCover_subcatTopology]
      exact (mem_subcatTopology_iff hQ U).mp hT
    have hle : (minCover (subcatTopology hQ U) v : Presieve v) ≤ T :=
      fun _ f hf ↦ hle_sieve f hf
    obtain ⟨x, hx, -⟩ := hmin v (s.restrict hle) (hs.restrict hle)
    refine ⟨x, fun u f hf ↦ ?_⟩
    have hstab : (minCover (subcatTopology hQ U) v).pullback f ∈ subcatTopology hQ U u :=
      (subcatTopology hQ U).pullback_stable f (by simp)
    have hle_u_sieve : minCover (subcatTopology hQ U) u ≤
        (minCover (subcatTopology hQ U) v).pullback f := by
      rw [minCover_subcatTopology]
      exact (mem_subcatTopology_iff hQ U).mp hstab
    have hle_u_T : (minCover (subcatTopology hQ U) u : Presieve u) ≤ (T.pullback f : Presieve u) :=
      fun _ h hh ↦ hle_sieve (h ≫ f) (hle_u_sieve h hh)
    let s_u := (s.pullback f).restrict hle_u_T
    refine (hmin u).isSeparatedFor s_u (F.map f.op x) (s f hf) ?_ ?_
    · intro z h hh
      have hhf : minCover (subcatTopology hQ U) v (h ≫ f) := hle_u_sieve h hh
      have hmap : F.map h.op (F.map f.op x) = F.map (h ≫ f).op x := by
        rw [op_comp, F.map_comp]
        rfl
      rw [hmap, hx (h ≫ f) hhf]
      rfl
    · intro z h _
      exact (s.comp_of_compatible T hs hf h).symm

end CoveringSievesAndMinimalTest

section ReducedQuiverAndSheafTFAE

variable {Q : Type u} [Quiver.{v} Q]

/-- Set of vertices visited by a path $p : a \to b$ strictly after its starting position. -/
@[expose] def afterSourceVertices {a : Q} : ∀ {b : Q}, Path a b → Set Q
  | _, .nil => ∅
  | _, @Path.cons _ _ _ _ c g _ => insert c (afterSourceVertices g)

@[simp]
theorem afterSourceVertices_nil (a : Q) :
    afterSourceVertices (Path.nil : Path a a) = ∅ :=
  rfl

@[simp]
theorem afterSourceVertices_cons {a b c : Q} (g : Path a b) (e : b ⟶ c) :
    afterSourceVertices (g.cons e) = insert c (afterSourceVertices g) :=
  rfl

@[simp]
theorem afterSourceVertices_toPath {a b : Q} (e : a ⟶ b) :
    afterSourceVertices e.toPath = {b} := by
  ext x
  simp [Quiver.Hom.toPath]

theorem afterSourceVertices_comp {a b c : Q} (p : Path a b) (q : Path b c) :
    afterSourceVertices (p.comp q) = afterSourceVertices q ∪ afterSourceVertices p := by
  induction q with
  | nil => simp
  | cons q' e ih =>
    ext x
    simp [ih, or_assoc]

theorem afterSourceVertices_eq_insert_strictInteriorVertices {a b : Q} {p : Path a b}
    (hp : 0 < p.length) :
    afterSourceVertices p = insert b (strictInteriorVertices p) := by
  induction p with
  | nil => simp at hp
  | @cons d c g e ih =>
    cases g with
    | nil =>
      ext x
      simp [strictInteriorVertices]
    | cons g' e' =>
      have hg : 0 < (g'.cons e').length := by simp
      rw [afterSourceVertices_cons, ih hg, strictInteriorVertices_cons_of_length_pos hg e]

theorem disjoint_strictInterior_cons_of_disjoint_afterSource {a b c : Q} {U : Set Q}
    (q : Path a b) (e : b ⟶ c) (hq : Disjoint (afterSourceVertices q) U) :
    Disjoint (strictInteriorVertices (q.cons e)) U := by
  cases q with
  | nil => simp [strictInteriorVertices]
  | cons q' e' =>
    have hpos : 0 < (q'.cons e').length := by simp
    rw [strictInteriorVertices_cons_of_length_pos hpos e]
    rwa [afterSourceVertices_eq_insert_strictInteriorVertices hpos] at hq

theorem disjoint_afterSource_of_disjoint_strictInterior_cons {a b c : Q} {U : Set Q}
    (q : Path a b) (e : b ⟶ c) (hd : Disjoint (strictInteriorVertices (q.cons e)) U) :
    Disjoint (afterSourceVertices q) U := by
  cases q with
  | nil => simp
  | cons q' e' =>
    have hpos : 0 < (q'.cons e').length := by simp
    rw [afterSourceVertices_eq_insert_strictInteriorVertices hpos]
    rwa [strictInteriorVertices_cons_of_length_pos hpos e] at hd

/-- Definition 6.3 (lines 726–730): the vertex carrier of the **reduced quiver**
$Q_\Sigma$ on a vertex subset $\Sigma \subseteq Q_0$. -/
@[ext]
structure ReducedQuiver (Q : Type u) (U : Set Q) : Type u where
  /-- Underlying vertex of $Q$. -/
  val : Q
  /-- Membership witness $v \in \Sigma$. -/
  prop : val ∈ U

/-- Equivalence between `ReducedQuiver Q U` and the subtype `↥U`. -/
@[expose] def reducedQuiverEquivSubtype (Q : Type u) (U : Set Q) :
    ReducedQuiver Q U ≃ ↥U where
  toFun u := ⟨u.val, u.prop⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite Q] (U : Set Q) : Finite (ReducedQuiver Q U) :=
  Finite.of_equiv ↥U (reducedQuiverEquivSubtype Q U).symm

/-- Arrows of the reduced quiver $Q_\Sigma$ (Definition 6.3, lines 727–730): nonempty paths in $Q$
between $\Sigma$-vertices all of whose strict interior vertices lie outside $\Sigma$. -/
@[ext]
structure ReducedArrow {Q : Type u} [Quiver.{v} Q] (U : Set Q)
    (u w : ReducedQuiver Q U) : Type (max u v) where
  /-- Underlying path in $Q$. -/
  path : Path u.val w.val
  /-- Positivity of path length (nonempty path). -/
  length_pos : 0 < path.length
  /-- All intermediate vertices lie outside $\Sigma$. -/
  disjoint_interior : Disjoint (strictInteriorVertices path) U

instance instQuiverReducedQuiver (U : Set Q) : Quiver.{max u v} (ReducedQuiver Q U) where
  Hom := ReducedArrow U

/-- Definition 6.3 (lines 730–732): for $w \in Q_0$ (in particular $w \notin
\Sigma$), $\mathrm{Red}_\Sigma(w)$ is the type of nonempty paths $\pi : u \to w$ in $Q$ with
$s(\pi) = u \in \Sigma$ and all strict interior vertices outside $\Sigma$. -/
@[ext]
structure RedPath (Q : Type u) [Quiver.{v} Q] (U : Set Q) (w : Q) : Type (max u v) where
  /-- Starting vertex $s(\pi) \in \Sigma$. -/
  src : ReducedQuiver Q U
  /-- Underlying path $\pi : s(\pi) \to w$ in $Q$. -/
  path : Path src.val w
  /-- Nonemptiness of $\pi$ (automatic whenever $w \notin \Sigma$). -/
  length_pos : 0 < path.length
  /-- All vertices strictly between $s(\pi)$ and $w$ lie outside $\Sigma$. -/
  disjoint_interior : Disjoint (strictInteriorVertices path) U

/-- When $w \notin \Sigma$, every path from $u \in \Sigma$ to $w$ automatically has positive
length. -/
theorem length_pos_of_mem_of_not_mem {U : Set Q} {u w : Q} (hu : u ∈ U) (hw : w ∉ U)
    (p : Path u w) : 0 < p.length := by
  cases p with
  | nil => exact False.elim (hw hu)
  | cons _ _ => simp

/-- Unified $\Sigma$-free tail into $w \in Q_0$: a path $\pi : u \to w$ with $u \in \Sigma$ and no
vertex visited strictly after the starting position lying in $\Sigma$. -/
@[ext]
structure TailTo (Q : Type u) [Quiver.{v} Q] (U : Set Q) (w : Q) : Type (max u v) where
  /-- Starting vertex $u \in \Sigma$. -/
  src : ReducedQuiver Q U
  /-- Underlying path $\pi : u \to w$ in $Q$. -/
  path : Path src.val w
  /-- No vertex visited after the starting position lies in $\Sigma$. -/
  disjoint_after : Disjoint (afterSourceVertices path) U

/-- When $w \in \Sigma$, `TailTo Q U w` has the unique element `Path.nil` at $w$. -/
@[expose] def tailToOfMem {U : Set Q} {w : Q} (hw : w ∈ U) : TailTo Q U w where
  src := ⟨w, hw⟩
  path := Path.nil
  disjoint_after := by simp

theorem tailTo_eq_of_mem {U : Set Q} {w : Q} (hw : w ∈ U) (t : TailTo Q U w) :
    t = tailToOfMem hw := by
  rcases t with ⟨⟨u, hu⟩, p, hdisj⟩
  cases p with
  | nil => rfl
  | cons g e =>
    have hw_after : w ∈ afterSourceVertices (g.cons e) := by simp
    exact False.elim (Set.disjoint_left.mp hdisj hw_after hw)

/-- Canonical bijection `TailTo Q U w ≃ RedPath Q U w` for $w \notin \Sigma$. -/
@[expose] def tailToEquivRedPath {U : Set Q} {w : Q} (hw : w ∉ U) :
    TailTo Q U w ≃ RedPath Q U w where
  toFun t :=
    { src := t.src
      path := t.path
      length_pos := length_pos_of_mem_of_not_mem t.src.prop hw t.path
      disjoint_interior := by
        have hp := length_pos_of_mem_of_not_mem t.src.prop hw t.path
        have hsub : strictInteriorVertices t.path ⊆ afterSourceVertices t.path := by
          rw [afterSourceVertices_eq_insert_strictInteriorVertices hp]
          exact Set.subset_insert _ _
        exact Disjoint.mono_left hsub t.disjoint_after }
  invFun r :=
    { src := r.src
      path := r.path
      disjoint_after := by
        rw [afterSourceVertices_eq_insert_strictInteriorVertices r.length_pos]
        exact Set.disjoint_insert_left.mpr ⟨hw, r.disjoint_interior⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Splitting a path $g : u \to w$ starting at $u \in \Sigma$ at the last $\Sigma$-vertex visited
along $g$: $g = p.\mathrm{comp}\ t.\mathrm{path}$ with $t \in \mathrm{TailTo}(Q, \Sigma, w)$. -/
noncomputable def splitAtLastMem (U : Set Q) {u : ReducedQuiver Q U} {w : Q}
    (g : Path u.val w) :
    Σ t : TailTo Q U w, { p : Path u.val t.src.val // p.comp t.path = g } := by
  induction g with
  | nil =>
    exact ⟨⟨u, Path.nil, by simp⟩, ⟨Path.nil, rfl⟩⟩
  | @cons b c g' e ih =>
    by_cases hc : c ∈ U
    · exact ⟨tailToOfMem hc, ⟨g'.cons e, rfl⟩⟩
    · rcases ih with ⟨t', ⟨p', hp'⟩⟩
      refine ⟨⟨t'.src, t'.path.cons e, ?_⟩, ⟨p', by simp [hp']⟩⟩
      rw [afterSourceVertices_cons]
      exact Set.disjoint_insert_left.mpr ⟨hc, t'.disjoint_after⟩

/-- Splitting any path $f : a \to w$ with $(V^{\circ}(f) \cap \Sigma) \neq \varnothing$ at the last
$\Sigma$-vertex visited strictly before $w$. -/
noncomputable def splitPreTargetMem {U : Set Q} {a w : Q} (_hw : w ∉ U) (f : Path a w)
    (hf : (preTargetVertices f ∩ U).Nonempty) :
    Σ r : RedPath Q U w, { p : Path a r.src.val // p.comp r.path = f } := by
  induction f with
  | nil =>
    exact False.elim (by simp at hf)
  | @cons b c g e ih =>
    by_cases hb : b ∈ U
    · exact
        ⟨{ src := ⟨b, hb⟩
           path := e.toPath
           length_pos := by simp
           disjoint_interior := by simp },
         ⟨g, rfl⟩⟩
    · have hg_ne : (preTargetVertices g ∩ U).Nonempty := by
        rcases hf with ⟨z, hz_ins, hz_U⟩
        rw [preTargetVertices_cons, Set.mem_insert_iff] at hz_ins
        rcases hz_ins with rfl | hz_g
        · exact False.elim (hb hz_U)
        · exact ⟨z, hz_g, hz_U⟩
      rcases ih hb hg_ne with ⟨r', ⟨p', hp'⟩⟩
      refine
        ⟨{ src := r'.src
           path := r'.path.cons e
           length_pos := by simp
           disjoint_interior := by
             rw [strictInteriorVertices_cons_of_length_pos r'.length_pos e]
             exact Set.disjoint_insert_left.mpr ⟨hb, r'.disjoint_interior⟩ },
         ⟨p', by simp [hp']⟩⟩

private theorem splitAtLastMem_unique_aux {U : Set Q} {u₀ s₁ : Q} (hs₁ : s₁ ∈ U) :
    ∀ {w : Q} (q₁ : Path s₁ w) (_ : Disjoint (afterSourceVertices q₁) U)
      {s₂ : Q} (_hs₂ : s₂ ∈ U) (q₂ : Path s₂ w) (_ : Disjoint (afterSourceVertices q₂) U)
      (p₁ : Path u₀ s₁) (p₂ : Path u₀ s₂),
      p₁.comp q₁ = p₂.comp q₂ →
        ∃ _ : s₁ = s₂, q₁ ≍ q₂ ∧ p₁ ≍ p₂
  | _, .nil, _, _, _, q₂, h₂, p₁, p₂, heq => by
    cases q₂ with
    | nil =>
      simp only [Path.comp_nil] at heq
      exact ⟨rfl, HEq.rfl, heq_of_eq heq⟩
    | cons q₂' e₂ =>
      have hw : s₁ ∈ afterSourceVertices (q₂'.cons e₂) := by simp
      exact False.elim (Set.disjoint_left.mp h₂ hw hs₁)
  | _, @Path.cons _ _ _ b₁ c₁ q₁' e₁, h₁, _, hs₂, q₂, h₂, p₁, p₂, heq => by
    cases q₂ with
    | nil =>
      have hw : c₁ ∈ afterSourceVertices (q₁'.cons e₁) := by simp
      exact False.elim (Set.disjoint_left.mp h₁ hw hs₂)
    | @cons b₂ _ q₂' e₂ =>
      simp only [Path.comp_cons] at heq
      have hb : b₁ = b₂ := Path.obj_eq_of_cons_eq_cons heq
      subst hb
      have he : e₁ = e₂ := (Path.hom_heq_of_cons_eq_cons heq).eq
      subst he
      have hpq : p₁.comp q₁' = p₂.comp q₂' := (Path.heq_of_cons_eq_cons heq).eq
      have h₁' : Disjoint (afterSourceVertices q₁') U :=
        Disjoint.mono_left (Set.subset_insert c₁ _) h₁
      have h₂' : Disjoint (afterSourceVertices q₂') U :=
        Disjoint.mono_left (Set.subset_insert c₁ _) h₂
      obtain ⟨hs, hq, hp⟩ := splitAtLastMem_unique_aux hs₁ q₁' h₁' hs₂ q₂' h₂' p₁ p₂ hpq
      subst hs
      have hq' : q₁' = q₂' := eq_of_heq hq
      subst hq'
      exact ⟨rfl, HEq.rfl, hp⟩

/-- Uniqueness of splitting at the last $\Sigma$-vertex. -/
theorem splitAtLastMem_unique {U : Set Q} {u₀ w : Q}
    {t₁ t₂ : TailTo Q U w} {p₁ : Path u₀ t₁.src.val} {p₂ : Path u₀ t₂.src.val}
    (heq : p₁.comp t₁.path = p₂.comp t₂.path) :
    ∃ _ : t₁ = t₂, p₁ ≍ p₂ := by
  rcases t₁ with ⟨⟨s₁, hs₁⟩, q₁, h₁⟩
  rcases t₂ with ⟨⟨s₂, hs₂⟩, q₂, h₂⟩
  obtain ⟨hs, hq, hp⟩ := splitAtLastMem_unique_aux hs₁ q₁ h₁ hs₂ q₂ h₂ p₁ p₂ heq
  subst hs
  have hq' : q₁ = q₂ := eq_of_heq hq
  subst hq'
  exact ⟨rfl, hp⟩

/-- Uniqueness of `RedPath` splitting for $w \notin \Sigma$. -/
theorem redPath_split_unique {U : Set Q} {u₀ w : Q} (hw : w ∉ U)
    {r₁ r₂ : RedPath Q U w} {p₁ : Path u₀ r₁.src.val} {p₂ : Path u₀ r₂.src.val}
    (heq : p₁.comp r₁.path = p₂.comp r₂.path) :
    ∃ _ : r₁ = r₂, p₁ ≍ p₂ := by
  obtain ⟨ht, hp⟩ := splitAtLastMem_unique
    (t₁ := (tailToEquivRedPath hw).symm r₁)
    (t₂ := (tailToEquivRedPath hw).symm r₂) heq
  exact ⟨(tailToEquivRedPath hw).symm.injective ht, hp⟩

/-- Explicit path expansion `Path u w → Path u.val w.val` for `ReducedQuiver Q U`. -/
@[expose] def expandReducedPath {U : Set Q} {u : ReducedQuiver Q U} :
    ∀ {w : ReducedQuiver Q U}, Path u w → Path u.val w.val
  | _, .nil => Path.nil
  | _, .cons P e => (expandReducedPath P).comp e.path

theorem expandReducedPath_comp {U : Set Q} {u x w : ReducedQuiver Q U}
    (P : Path u x) (R : Path x w) :
    expandReducedPath (P.comp R) = (expandReducedPath P).comp (expandReducedPath R) := by
  induction R with
  | nil => simp [expandReducedPath]
  | cons R' e ih =>
    simp only [Path.comp_cons, expandReducedPath, ih, Path.comp_assoc]

/-- Canonical functor $\mathrm{Paths}(Q_\Sigma) \to \mathrm{Paths}(Q)$ expanding reduced paths
into paths in $Q$ (Lemma 6.4). -/
@[expose] def reducedToPaths (Q : Type u) [Quiver.{v} Q] (U : Set Q) :
    Paths (ReducedQuiver Q U) ⥤ Paths Q where
  obj u := ofVertex (toVertex u).val
  map {u w} P :=
    pathToHom (expandReducedPath (homToPath P))
  map_id u := by
    simp [expandReducedPath]
  map_comp {u x w} P R := by
    rw [homToPath_comp, expandReducedPath_comp, pathToHom_comp]

@[simp]
theorem reducedToPaths_obj (U : Set Q) (u : Paths (ReducedQuiver Q U)) :
    (reducedToPaths Q U).obj u = ofVertex (toVertex u).val :=
  rfl

theorem reducedToPaths_map_pathToHom {U : Set Q} {u w : ReducedQuiver Q U} (P : Path u w) :
    (reducedToPaths Q U).map (pathToHom P) = pathToHom (expandReducedPath P) :=
  rfl

theorem reducedToPaths_map_toPath (U : Set Q) {u w : ReducedQuiver Q U} (e : u ⟶ w) :
    (reducedToPaths Q U).map ((Paths.of (ReducedQuiver Q U)).map e) = pathToHom e.path := by
  change pathToHom ((Path.nil : Path u.val u.val).comp e.path) = pathToHom e.path
  rw [Path.nil_comp]

theorem length_expandReducedPath_pos_of_length_pos {U : Set Q} {u w : ReducedQuiver Q U}
    (p : Path u w) (hp : 0 < p.length) :
    0 < (expandReducedPath p).length := by
  induction p with
  | nil => simp at hp
  | cons g e _ =>
    simp only [expandReducedPath, Path.length_comp]
    have he := e.length_pos
    omega

/-- Definition 6.3 (line 733): if $Q$ is acyclic, then the reduced quiver
$Q_\Sigma$ is acyclic. -/
theorem isAcyclic_reducedQuiver (hQ : Quiver.IsAcyclic Q) (U : Set Q) :
    Quiver.IsAcyclic (ReducedQuiver Q U) := by
  rw [Quiver.isAcyclic_iff_forall_not_length_pos]
  intro u p hp
  exact hQ.not_length_pos (expandReducedPath p) (length_expandReducedPath_pos_of_length_pos p hp)

/-- Definition 6.3 (line 733): if $Q$ is finite and acyclic, then $Q_\Sigma$ has
finitely many arrows between any two vertices. -/
theorem finite_hom_reducedQuiver [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hQ : Quiver.IsAcyclic Q) (U : Set Q) (u w : ReducedQuiver Q U) :
    Finite (u ⟶ w) := by
  have _ : Finite (Σ a b : Q, Path a b) := TauCeti.finite_paths_of_isAcyclic hQ
  refine Finite.of_injective
    (fun e : u ⟶ w ↦ (⟨u.val, w.val, e.path⟩ : Σ a b : Q, Path a b)) ?_
  intro e₁ e₂ h
  injection h with _ hrest
  injection hrest with _ hp
  exact ReducedArrow.ext hp

/-- Factorization of any path $f : u \to w$ in $Q$ between $\Sigma$-vertices into a composite of
reduced arrows in $Q_\Sigma$ (Lemma 6.4 proof, lines 742–745). -/
private noncomputable def factorPathAux (U : Set Q) :
    ∀ (n : ℕ) {u w : ReducedQuiver Q U} (f : Path u.val w.val),
      f.length ≤ n →
        { P : Path u w // expandReducedPath P = f }
  | 0, u, w, f, hlen => by
    rcases hp_eq : TauCeti.pathLastArrowEquiv u.val w.val f with ⟨⟨huw⟩⟩ | ⟨v, g, b⟩
    · have hf : f = (TauCeti.pathLastArrowEquiv u.val w.val).symm (Sum.inl ⟨huw⟩) := by
        rw [← hp_eq, Equiv.symm_apply_apply]
      have huw' : u = w := ReducedQuiver.ext huw
      subst huw'
      rw [TauCeti.pathLastArrowEquiv_symm_inl] at hf
      exact ⟨Path.nil, hf.symm⟩
    · have hf : f = g.cons b := by
        have h := (TauCeti.pathLastArrowEquiv u.val w.val).symm_apply_apply f
        rw [hp_eq, TauCeti.pathLastArrowEquiv_symm_inr] at h
        exact h.symm
      rw [hf] at hlen
      simp at hlen
  | n + 1, u, w, f, hlen => by
    rcases hp_eq : TauCeti.pathLastArrowEquiv u.val w.val f with ⟨⟨huw⟩⟩ | ⟨v, g, b⟩
    · have hf : f = (TauCeti.pathLastArrowEquiv u.val w.val).symm (Sum.inl ⟨huw⟩) := by
        rw [← hp_eq, Equiv.symm_apply_apply]
      have huw' : u = w := ReducedQuiver.ext huw
      subst huw'
      rw [TauCeti.pathLastArrowEquiv_symm_inl] at hf
      exact ⟨Path.nil, hf.symm⟩
    · have hf : f = g.cons b := by
        have h := (TauCeti.pathLastArrowEquiv u.val w.val).symm_apply_apply f
        rw [hp_eq, TauCeti.pathLastArrowEquiv_symm_inr] at h
        exact h.symm
      let sp := splitAtLastMem U g
      let v₀ : ReducedQuiver Q U := sp.1.src
      let p₀ : Path u.val v₀.val := sp.2.1
      let q₀ : Path v₀.val v := sp.1.path
      have hg_eq : p₀.comp q₀ = g := sp.2.2
      have h_last_disj : Disjoint (strictInteriorVertices (q₀.cons b)) U :=
        disjoint_strictInterior_cons_of_disjoint_afterSource q₀ b sp.1.disjoint_after
      let lastArrow : v₀ ⟶ w :=
        { path := q₀.cons b
          length_pos := by simp
          disjoint_interior := h_last_disj }
      have hp₀_len : p₀.length ≤ n := by
        have hsum : (p₀.comp q₀).length + 1 ≤ n + 1 := by
          simpa [hg_eq, hf] using hlen
        rw [Path.length_comp] at hsum
        omega
      let prev := factorPathAux U n p₀ hp₀_len
      refine ⟨prev.1.cons lastArrow, ?_⟩
      change (expandReducedPath prev.1).comp (q₀.cons b) = f
      rw [prev.2, Path.comp_cons, hg_eq, ← hf]

private theorem expandReducedPath_injective (U : Set Q) {u : ReducedQuiver Q U} :
    ∀ {w : ReducedQuiver Q U} (P₁ P₂ : Path u w),
      expandReducedPath P₁ = expandReducedPath P₂ → P₁ = P₂
  | _, .nil, .nil, _ => rfl
  | _, .nil, .cons Q₂ e₂, h => by
    have hpos := length_expandReducedPath_pos_of_length_pos (Q₂.cons e₂) (by simp)
    rw [← h] at hpos
    simp [expandReducedPath] at hpos
  | _, .cons Q₁ e₁, .nil, h => by
    have hpos := length_expandReducedPath_pos_of_length_pos (Q₁.cons e₁) (by simp)
    rw [h] at hpos
    simp [expandReducedPath] at hpos
  | w, @Path.cons _ _ _ b₁ _ Q₁ e₁, @Path.cons _ _ _ b₂ _ Q₂ e₂, h => by
    rcases he₁_eq : TauCeti.pathLastArrowEquiv b₁.val w.val e₁.path with ⟨⟨hb₁⟩⟩ | ⟨x₁, q₁, a₁⟩
    · have hbw₁ : b₁ = w := ReducedQuiver.ext hb₁
      subst hbw₁
      have hnil : e₁.path = Path.nil := by
        have h' := (TauCeti.pathLastArrowEquiv b₁.val b₁.val).symm_apply_apply e₁.path
        rw [he₁_eq, TauCeti.pathLastArrowEquiv_symm_inl] at h'
        exact h'.symm
      have hpos := e₁.length_pos
      rw [hnil] at hpos
      simp at hpos
    · rcases he₂_eq : TauCeti.pathLastArrowEquiv b₂.val w.val e₂.path with ⟨⟨hb₂⟩⟩ | ⟨x₂, q₂, a₂⟩
      · have hbw₂ : b₂ = w := ReducedQuiver.ext hb₂
        subst hbw₂
        have hnil : e₂.path = Path.nil := by
          have h' := (TauCeti.pathLastArrowEquiv b₂.val b₂.val).symm_apply_apply e₂.path
          rw [he₂_eq, TauCeti.pathLastArrowEquiv_symm_inl] at h'
          exact h'.symm
        have hpos := e₂.length_pos
        rw [hnil] at hpos
        simp at hpos
      · have he₁ : e₁.path = q₁.cons a₁ := by
          have h' := (TauCeti.pathLastArrowEquiv b₁.val w.val).symm_apply_apply e₁.path
          rw [he₁_eq, TauCeti.pathLastArrowEquiv_symm_inr] at h'
          exact h'.symm
        have he₂ : e₂.path = q₂.cons a₂ := by
          have h' := (TauCeti.pathLastArrowEquiv b₂.val w.val).symm_apply_apply e₂.path
          rw [he₂_eq, TauCeti.pathLastArrowEquiv_symm_inr] at h'
          exact h'.symm
        let p₁ : Path u.val b₁.val := expandReducedPath Q₁
        let p₂ : Path u.val b₂.val := expandReducedPath Q₂
        have hcons : (p₁.comp q₁).cons a₁ = (p₂.comp q₂).cons a₂ := by
          simpa [expandReducedPath, p₁, p₂, he₁, he₂] using h
        have hx : x₁ = x₂ := Path.obj_eq_of_cons_eq_cons hcons
        subst hx
        have ha : a₁ = a₂ := (Path.hom_heq_of_cons_eq_cons hcons).eq
        subst ha
        have hpq : p₁.comp q₁ = p₂.comp q₂ := (Path.heq_of_cons_eq_cons hcons).eq
        have hdisj₁ : Disjoint (afterSourceVertices q₁) U :=
          disjoint_afterSource_of_disjoint_strictInterior_cons q₁ a₁
            (he₁ ▸ e₁.disjoint_interior)
        have hdisj₂ : Disjoint (afterSourceVertices q₂) U :=
          disjoint_afterSource_of_disjoint_strictInterior_cons q₂ a₁
            (he₂ ▸ e₂.disjoint_interior)
        let t₁ : TailTo Q U x₁ := ⟨b₁, q₁, hdisj₁⟩
        let t₂ : TailTo Q U x₁ := ⟨b₂, q₂, hdisj₂⟩
        obtain ⟨ht, hp⟩ := splitAtLastMem_unique (t₁ := t₁) (t₂ := t₂) hpq
        injection ht with hb hq
        subst hb
        have hq_eq : q₁ = q₂ := eq_of_heq hq
        subst hq_eq
        have he_eq : e₁ = e₂ := ReducedArrow.ext (he₁.trans he₂.symm)
        subst he_eq
        have hQ_eq : Q₁ = Q₂ := expandReducedPath_injective U Q₁ Q₂ hp.eq
        subst hQ_eq
        rfl

/-- Bijection `Path u w ≃ Path u.val w.val` between paths in $Q_\Sigma$ and paths in $Q$
(Lemma 6.4). -/
noncomputable def expandReducedPathEquiv (U : Set Q) (u w : ReducedQuiver Q U) :
    Path u w ≃ Path u.val w.val :=
  Equiv.ofBijective expandReducedPath
    ⟨expandReducedPath_injective U,
     fun f ↦
       let fp := factorPathAux U f.length f le_rfl
       ⟨fp.1, fp.2⟩⟩

@[simp]
theorem expandReducedPathEquiv_apply {U : Set Q} {u w : ReducedQuiver Q U} (P : Path u w) :
    expandReducedPathEquiv U u w P = expandReducedPath P := by
  unfold expandReducedPathEquiv
  rfl

/-- Bijection between morphisms in `Paths (ReducedQuiver Q U)` and morphisms in `Paths Q` between
$\Sigma$-vertices (Lemma 6.4). -/
noncomputable def reducedPathEquiv (U : Set Q) (u w : ReducedQuiver Q U) :
    (ofVertex u ⟶ ofVertex w) ≃ (ofVertex u.val ⟶ ofVertex w.val) :=
  (ofVertexHomEquivPath u w).trans
    ((expandReducedPathEquiv U u w).trans (ofVertexHomEquivPath u.val w.val).symm)

/-- Fully faithful witness for `reducedToPaths Q U : Paths (ReducedQuiver Q U) ⥤ Paths Q`. -/
noncomputable def reducedToPathsFullyFaithful (Q : Type u) [Quiver.{v} Q] (U : Set Q) :
    (reducedToPaths Q U).FullyFaithful where
  preimage {u w} f :=
    homOfPath ((expandReducedPathEquiv U (toVertex u) (toVertex w)).symm
      (ofVertexHomToPath (R := Q) (u := (toVertex u).val) (w := (toVertex w).val) f))
  map_preimage {u w} f := by
    apply ofVertexHomToPath_injective (R := Q) (u := (toVertex u).val) (w := (toVertex w).val)
    change expandReducedPath
      ((expandReducedPathEquiv U (toVertex u) (toVertex w)).symm
        (ofVertexHomToPath (R := Q) (u := (toVertex u).val) (w := (toVertex w).val) f)) =
      ofVertexHomToPath (R := Q) (u := (toVertex u).val) (w := (toVertex w).val) f
    exact (expandReducedPathEquiv U (toVertex u) (toVertex w)).apply_symm_apply
      (ofVertexHomToPath (R := Q) (u := (toVertex u).val) (w := (toVertex w).val) f)
  preimage_map {u w} P := by
    apply homToPath_injective
    change (expandReducedPathEquiv U (toVertex u) (toVertex w)).symm
      (expandReducedPath (homToPath P)) = homToPath P
    exact (expandReducedPathEquiv U (toVertex u) (toVertex w)).symm_apply_apply (homToPath P)

instance (U : Set Q) : (reducedToPaths Q U).Full :=
  (reducedToPathsFullyFaithful Q U).full

instance (U : Set Q) : (reducedToPaths Q U).Faithful :=
  (reducedToPathsFullyFaithful Q U).faithful

/-- Full subcategory $C|_\Sigma$ of $C = \mathrm{Paths}(Q)$ on the vertex set $\Sigma$
(Lemma 6.4, line 737). -/
abbrev PathsSubcat (Q : Type u) [Quiver.{v} Q] (U : Set Q) : Type u :=
  ObjectProperty.FullSubcategory fun v : Paths Q ↦ toVertex v ∈ U

/-- Functor $\mathrm{Paths}(Q_\Sigma) \to C|_\Sigma$ factoring `reducedToPaths Q U`. -/
@[expose] def reducedToFullSubcat (Q : Type u) [Quiver.{v} Q] (U : Set Q) :
    Paths (ReducedQuiver Q U) ⥤ PathsSubcat Q U :=
  ObjectProperty.lift _ (reducedToPaths Q U) fun u ↦ (toVertex u).prop

/-- Fully faithful witness for `reducedToFullSubcat Q U`. -/
noncomputable def reducedToFullSubcatFullyFaithful (Q : Type u) [Quiver.{v} Q] (U : Set Q) :
    (reducedToFullSubcat Q U).FullyFaithful where
  preimage {_ _} f := (reducedToPathsFullyFaithful Q U).preimage f.hom
  map_preimage {_ _} f :=
    (ObjectProperty.ι _).map_injective ((reducedToPathsFullyFaithful Q U).map_preimage f.hom)
  preimage_map {_ _} P := (reducedToPathsFullyFaithful Q U).preimage_map P

instance (U : Set Q) : (reducedToFullSubcat Q U).Full :=
  (reducedToFullSubcatFullyFaithful Q U).full

instance (U : Set Q) : (reducedToFullSubcat Q U).Faithful :=
  (reducedToFullSubcatFullyFaithful Q U).faithful

instance (U : Set Q) : (reducedToFullSubcat Q U).EssSurj where
  mem_essImage v :=
    ⟨ofVertex ⟨toVertex v.obj, v.property⟩,
     ⟨ObjectProperty.isoMk _ (eqToIso (ofVertex_toVertex v.obj))⟩⟩

instance (U : Set Q) : (reducedToFullSubcat Q U).IsEquivalence where

/-- Lemma 6.4: the full subcategory $C|_\Sigma$ of $C = \mathrm{Paths}(Q)$ on
$\Sigma$ is equivalent to the path category $\mathrm{Paths}(Q_\Sigma)$ of the reduced quiver
$Q_\Sigma$. -/
noncomputable def reducedPathsEquivFullSubcat (Q : Type u) [Quiver.{v} Q] (U : Set Q) :
    Paths (ReducedQuiver Q U) ≌ PathsSubcat Q U :=
  (reducedToFullSubcat Q U).asEquivalence

/-! ### Proposition 6.5: Three-way characterization of $G_\Sigma$-sheaves -/

/-- The unrolled canonical evaluation map
$F(w) \to \prod_{\pi \in \mathrm{Red}_\Sigma(w)} F(s(\pi))$, $x \mapsto (x \cdot \pi)_\pi$, of
Proposition 6.5(ii) (lines 758–760). -/
@[expose] def unrolledMap (F : (Paths Q)ᵒᵖ ⥤ Type w') (U : Set Q) (w : Q)
    (x : F.obj (op (ofVertex w))) (r : RedPath Q U w) :
    F.obj (op (ofVertex r.src.val)) :=
  F.map (pathToHom r.path).op x

/-- The one-step canonical map $\theta^F_w : F(w) \to \prod_{a : v \to w} F(v)$,
$x \mapsto (x \cdot a)_a$, of Proposition 6.5(iii) (lines 764–766). -/
@[expose] def thetaSet (F : (Paths Q)ᵒᵖ ⥤ Type w') (w : Q)
    (x : F.obj (op (ofVertex w))) (p : Σ v : Q, v ⟶ w) :
    F.obj (op (ofVertex p.1)) :=
  F.map (pathToHom p.2.toPath).op x

private theorem redPath_eq_of_comp_eq_homToOfVertexPath {U : Set Q} {w : Q} (hw : w ∉ U)
    (r r₁ : RedPath Q U w) (p₁ : Path (toVertex (ofVertex r.src.val)) r₁.src.val)
    (hp₁ : p₁.comp r₁.path = homToOfVertexPath (pathToHom r.path)) :
    ∃ _ : r₁ = r, homToOfVertex p₁ ≍ 𝟙 (ofVertex r.src.val) := by
  let p₁' : Path r.src.val r₁.src.val := p₁
  have hp₁' : p₁'.comp r₁.path = (Path.nil : Path r.src.val r.src.val).comp r.path := by
    rw [Path.nil_comp]
    exact hp₁
  obtain ⟨rfl, hp⟩ := redPath_split_unique hw hp₁'
  have hp_nil : p₁' = Path.nil := hp.eq
  refine ⟨rfl, heq_of_eq ?_⟩
  apply ofVertexHomToPath_injective
  exact hp_nil

private theorem familyOfElements_congr {F : (Paths Q)ᵒᵖ ⥤ Type w'} {X : Paths Q} {P : Presieve X}
    (s : Presieve.FamilyOfElements F P) {Y : Paths Q} {f₁ f₂ : Y ⟶ X}
    (h : f₁ = f₂) (hf₁ : P f₁) (hf₂ : P f₂) :
    s f₁ hf₁ = s f₂ hf₂ := by
  subst h
  rfl

/-- Bijection between matching families on $J_\Sigma(w)$ (for $w \notin \Sigma$) and tuples in
$\prod_{\pi \in \mathrm{Red}_\Sigma(w)} F(s(\pi))$ (Proposition 6.5 proof, lines 780–796). -/
noncomputable def compatibleMinCoverEquivRedProd [Finite Q] (hQ : Quiver.IsAcyclic Q)
    (F : (Paths Q)ᵒᵖ ⥤ Type w') {U : Set Q} {w : Q} (hw : w ∉ U) :
    { s : Presieve.FamilyOfElements F
        (minCover (subcatTopology hQ U) (ofVertex w) : Presieve (ofVertex w)) //
        s.Compatible } ≃
      (∀ r : RedPath Q U w, F.obj (op (ofVertex r.src.val))) where
  toFun s r :=
    s.1 (pathToHom r.path) <| by
      rw [mem_minCover_subcatTopology_ofVertex_iff_of_not_mem hQ hw, homPreTargetVertices_pathToHom]
      exact ⟨r.src.val, source_mem_preTargetVertices r.length_pos, r.src.prop⟩
  invFun y :=
    { val := fun {z} f hf ↦
        let hne : (preTargetVertices (homToOfVertexPath f) ∩ U).Nonempty :=
          (mem_minCover_subcatTopology_ofVertex_iff_of_not_mem hQ hw f).mp hf
        let sp := splitPreTargetMem hw (homToOfVertexPath f) hne
        F.map (homToOfVertex sp.2.1).op (y sp.1)
      property := by
        refine (Presieve.compatible_iff_sieveCompatible
          (S := minCover (subcatTopology hQ U) (ofVertex w)) _).mpr ?_
        intro z₁ z₂ f g hf
        dsimp only
        generalize_proofs hne₁ hne₂
        rcases splitPreTargetMem hw (homToOfVertexPath (g ≫ f)) hne₁ with ⟨r₁, p₁, hp₁⟩
        rcases splitPreTargetMem hw (homToOfVertexPath f) hne₂ with ⟨r₂, p₂, hp₂⟩
        dsimp only
        have heq : p₁.comp r₁.path = ((homToPath g).comp p₂).comp r₂.path := by
          rw [hp₁, Path.comp_assoc, hp₂, homToOfVertexPath_comp]
        obtain ⟨hr, hp⟩ := redPath_split_unique hw heq
        subst hr
        have hp_eq : p₁ = (homToPath g).comp p₂ := hp.eq
        subst hp_eq
        have hcomp_hom :
            homToOfVertex ((homToPath g).comp p₂) = g ≫ homToOfVertex p₂ := by
          rw [homToOfVertex_comp, homOfPath_homToPath]
        rw [hcomp_hom, op_comp, F.map_comp]
        rfl }
  left_inv := by
    rintro ⟨s, hs⟩
    ext z f hf
    dsimp only
    generalize_proofs hne hr_mem
    revert hr_mem
    rcases splitPreTargetMem hw (homToOfVertexPath f) hne with ⟨r₁, p₁, hp₁⟩
    intro hr_mem
    dsimp only at hr_mem ⊢
    have hcomp : homToOfVertex p₁ ≫ pathToHom r₁.path = f := by
      rw [homToOfVertex_comp_pathToHom, hp₁, homToOfVertex_homToOfVertexPath]
    have hcompat := s.comp_of_compatible
      (minCover (subcatTopology hQ U) (ofVertex w)) hs hr_mem (homToOfVertex p₁)
    exact hcompat.symm.trans (familyOfElements_congr s hcomp _ hf)
  right_inv := by
    intro y
    funext r
    dsimp only
    generalize_proofs hne
    rcases splitPreTargetMem hw (homToOfVertexPath (pathToHom r.path)) hne with ⟨r₁, p₁, hp₁⟩
    dsimp only
    obtain ⟨rfl, hid⟩ := redPath_eq_of_comp_eq_homToOfVertexPath hw r r₁ p₁ hp₁
    rw [hid.eq, op_id, F.map_id]
    rfl

/-- Inverse assembly map for decomposing $\mathrm{Red}_\Sigma(w)$ along final arrows into $w$. -/
@[expose] def redPathFromLastArrow {U : Set Q} {w : Q} :
    ((Σ u : ReducedQuiver Q U, u.val ⟶ w) ⊕
      (Σ v : { q : Q // q ∉ U }, (v.1 ⟶ w) × RedPath Q U v.1)) →
      RedPath Q U w
  | Sum.inl ⟨u, a⟩ =>
    { src := u
      path := a.toPath
      length_pos := by simp
      disjoint_interior := by simp }
  | Sum.inr ⟨v, a, r'⟩ =>
    { src := r'.src
      path := r'.path.cons a
      length_pos := by simp
      disjoint_interior := by
        rw [strictInteriorVertices_cons_of_length_pos r'.length_pos a]
        exact Set.disjoint_insert_left.mpr ⟨v.2, r'.disjoint_interior⟩ }

/-- Bijection assembling $\mathrm{Red}_\Sigma(w)$ (for $w \notin \Sigma$) from final arrows
(Proposition 6.5 proof, lines 800–809). -/
noncomputable def redPathFromLastArrowEquiv {U : Set Q} {w : Q} (hw : w ∉ U) :
    ((Σ u : ReducedQuiver Q U, u.val ⟶ w) ⊕
      (Σ v : { q : Q // q ∉ U }, (v.1 ⟶ w) × RedPath Q U v.1)) ≃
      RedPath Q U w :=
  Equiv.ofBijective (redPathFromLastArrow (U := U) (w := w))
    ⟨by
      rintro (⟨⟨u₁, hu₁⟩, a₁⟩ | ⟨⟨v₁, hv₁⟩, a₁, r₁⟩) (⟨⟨u₂, hu₂⟩, a₂⟩ | ⟨⟨v₂, hv₂⟩, a₂, r₂⟩) h
      · injection h with hs hp
        injection hs with hu
        subst hu
        have ha : a₁ = a₂ := (Path.hom_heq_of_cons_eq_cons (eq_of_heq hp)).eq
        subst ha
        rfl
      · injection h with hs hp
        have hu : u₁ = r₂.src.val := congrArg ReducedQuiver.val hs
        subst hu
        have hcons : Path.nil.cons a₁ = r₂.path.cons a₂ := eq_of_heq hp
        have huv : r₂.src.val = v₂ := Path.obj_eq_of_cons_eq_cons hcons
        exact False.elim (hv₂ (huv ▸ hu₁))
      · injection h with hs hp
        have hu : r₁.src.val = u₂ := congrArg ReducedQuiver.val hs
        subst hu
        have hcons : r₁.path.cons a₁ = Path.nil.cons a₂ := eq_of_heq hp
        have hvu : v₁ = r₁.src.val := Path.obj_eq_of_cons_eq_cons hcons
        exact False.elim (hv₁ (hvu.symm ▸ hu₂))
      · injection h with hs hp
        have hsrc : r₁.src = r₂.src := hs
        rcases r₁ with ⟨s₁, p₁, hpos₁, hd₁⟩
        rcases r₂ with ⟨s₂, p₂, hpos₂, hd₂⟩
        dsimp only at hsrc hp
        subst hsrc
        have hcons : p₁.cons a₁ = p₂.cons a₂ := eq_of_heq hp
        have hv : v₁ = v₂ := Path.obj_eq_of_cons_eq_cons hcons
        subst hv
        have ha : a₁ = a₂ := (Path.hom_heq_of_cons_eq_cons hcons).eq
        subst ha
        have hp_eq : p₁ = p₂ := (Path.heq_of_cons_eq_cons hcons).eq
        subst hp_eq
        rfl,
     by
      rintro ⟨⟨u, hu⟩, p, hpos, hdisj⟩
      cases p with
      | nil => exact False.elim (hw hu)
      | @cons v _ g a =>
        by_cases hv : v ∈ U
        · cases g with
          | nil => exact ⟨Sum.inl ⟨⟨u, hu⟩, a⟩, rfl⟩
          | cons g' b =>
            have hg_pos : 0 < (g'.cons b).length := by simp
            rw [strictInteriorVertices_cons_of_length_pos hg_pos a] at hdisj
            exact False.elim (Set.disjoint_left.mp hdisj (Set.mem_insert v _) hv)
        · have hg_pos : 0 < g.length := length_pos_of_mem_of_not_mem hu hv g
          have hg_disj : Disjoint (strictInteriorVertices g) U := by
            rw [strictInteriorVertices_cons_of_length_pos hg_pos a] at hdisj
            exact Disjoint.mono_left (Set.subset_insert v _) hdisj
          exact ⟨Sum.inr ⟨⟨v, hv⟩, a, ⟨⟨u, hu⟩, g, hg_pos, hg_disj⟩⟩, rfl⟩⟩

@[simp]
theorem redPathFromLastArrowEquiv_apply {U : Set Q} {w : Q} (hw : w ∉ U)
    (x : (Σ u : ReducedQuiver Q U, u.val ⟶ w) ⊕
      (Σ v : { q : Q // q ∉ U }, (v.1 ⟶ w) × RedPath Q U v.1)) :
    redPathFromLastArrowEquiv hw x = redPathFromLastArrow x := by
  unfold redPathFromLastArrowEquiv
  rfl

/-- Decomposition of $\mathrm{Red}_\Sigma(w)$ (for $w \notin \Sigma$) by final arrow $a : v \to w$
(Proposition 6.5 proof, lines 800–809). -/
noncomputable def redPathLastArrowEquiv {U : Set Q} {w : Q} (hw : w ∉ U) :
    RedPath Q U w ≃
      ((Σ u : ReducedQuiver Q U, u.val ⟶ w) ⊕
        (Σ v : { q : Q // q ∉ U }, (v.1 ⟶ w) × RedPath Q U v.1)) :=
  (redPathFromLastArrowEquiv hw).symm

@[simp]
theorem redPathLastArrowEquiv_symm_apply {U : Set Q} {w : Q} (hw : w ∉ U)
    (x : (Σ u : ReducedQuiver Q U, u.val ⟶ w) ⊕
      (Σ v : { q : Q // q ∉ U }, (v.1 ⟶ w) × RedPath Q U v.1)) :
    (redPathLastArrowEquiv hw).symm x = redPathFromLastArrow x := by
  unfold redPathLastArrowEquiv
  exact redPathFromLastArrowEquiv_apply hw x

/-- Proposition 6.5, (i) $\Leftrightarrow$ (ii): $F$ is a $G_\Sigma$-sheaf iff
for every $w \notin \Sigma$, the unrolled map `unrolledMap F U w` is a bijection. -/
theorem isSheaf_subcatTopology_iff_unrolled [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (F : (Paths Q)ᵒᵖ ⥤ Type w') :
    Presieve.IsSheaf (subcatTopology hQ U) F ↔
      ∀ w ∉ U, Function.Bijective (unrolledMap F U w) := by
  rw [isSheaf_subcatTopology_iff_forall_minCover hQ U F]
  constructor
  · intro hmin w hw
    have hsh := hmin (ofVertex w)
    let eqv := compatibleMinCoverEquivRedProd hQ F hw
    constructor
    · intro x₁ x₂ h_eq
      let fam : Presieve.FamilyOfElements F
          (minCover (subcatTopology hQ U) (ofVertex w) : Presieve _) :=
        fun _ f _ ↦ F.map f.op x₁
      have hcomp : fam.Compatible :=
        (Presieve.compatible_iff_sieveCompatible
          (S := minCover (subcatTopology hQ U) (ofVertex w)) _).mpr fun _ _ f g _ ↦ by
            change F.map (g ≫ f).op x₁ = F.map g.op (F.map f.op x₁)
            rw [op_comp, F.map_comp]
            rfl
      refine hsh.isSeparatedFor fam x₁ x₂ (fun _ _ _ ↦ rfl) ?_
      let fam₂ : Presieve.FamilyOfElements F
          (minCover (subcatTopology hQ U) (ofVertex w) : Presieve _) :=
        fun _ f _ ↦ F.map f.op x₂
      have hcomp₂ : fam₂.Compatible :=
        (Presieve.compatible_iff_sieveCompatible
          (S := minCover (subcatTopology hQ U) (ofVertex w)) _).mpr fun _ _ f g _ ↦ by
            change F.map (g ≫ f).op x₂ = F.map g.op (F.map f.op x₂)
            rw [op_comp, F.map_comp]
            rfl
      have hfam_eq : (⟨fam, hcomp⟩ : { s // s.Compatible }) = ⟨fam₂, hcomp₂⟩ :=
        eqv.injective h_eq
      intro z f hf
      exact (congrFun (congrFun (congrFun (congrArg Subtype.val hfam_eq) z) f) hf).symm
    · intro y
      obtain ⟨x, hx, -⟩ := hsh (eqv.symm y).1 (eqv.symm y).2
      refine ⟨x, ?_⟩
      funext r
      have hr_mem : minCover (subcatTopology hQ U) (ofVertex w) (pathToHom r.path) := by
        rw [mem_minCover_subcatTopology_ofVertex_iff_of_not_mem hQ hw,
          homPreTargetVertices_pathToHom]
        exact ⟨r.src.val, source_mem_preTargetVertices r.length_pos, r.src.prop⟩
      exact (hx (pathToHom r.path) hr_mem).trans (congrFun (eqv.apply_symm_apply y) r)
  · intro hunr v
    by_cases hv : toVertex v ∈ U
    · have htop : minCover (subcatTopology hQ U) v = ⊤ :=
        minCover_subcatTopology_eq_top_of_toVertex_mem hQ hv
      rw [htop]
      intro s hs
      refine ⟨s (𝟙 v) trivial, fun u f _ ↦ ?_, fun y hy ↦ ?_⟩
      · have hc := s.comp_of_compatible ⊤ hs (f := 𝟙 v) trivial f
        rw [Category.comp_id] at hc
        exact hc.symm
      · have hy₁ := hy (𝟙 v) trivial
        rw [op_id, F.map_id] at hy₁
        exact hy₁
    · obtain ⟨w₀, hv_eq⟩ : ∃ w₀ : Q, ofVertex w₀ = v := ⟨toVertex v, rfl⟩
      revert hv
      subst hv_eq
      intro hv'
      rw [toVertex_ofVertex] at hv'
      have hbij := hunr w₀ hv'
      let eqv := compatibleMinCoverEquivRedProd hQ F hv'
      intro s hs
      obtain ⟨x, hx⟩ := hbij.surjective (eqv ⟨s, hs⟩)
      refine ⟨x, ?_, ?_⟩
      · intro u f hf
        let fam_x : Presieve.FamilyOfElements F
            (minCover (subcatTopology hQ U) (ofVertex w₀) : Presieve _) :=
          fun _ g _ ↦ F.map g.op x
        have hcomp_x : fam_x.Compatible :=
          (Presieve.compatible_iff_sieveCompatible
            (S := minCover (subcatTopology hQ U) (ofVertex w₀)) _).mpr
            fun _ _ g₁ g₂ _ ↦ by
              change F.map (g₂ ≫ g₁).op x = F.map g₂.op (F.map g₁.op x)
              rw [op_comp, F.map_comp]
              rfl
        have heq_fam : (⟨fam_x, hcomp_x⟩ : { s' // s'.Compatible }) = ⟨s, hs⟩ :=
          eqv.injective hx
        exact congrFun (congrFun (congrFun (congrArg Subtype.val heq_fam) u) f) hf
      · intro y hy
        apply hbij.injective
        rw [hx]
        funext r
        have hr_mem :
            minCover (subcatTopology hQ U) (ofVertex w₀) (pathToHom r.path) := by
          rw [mem_minCover_subcatTopology_ofVertex_iff_of_not_mem hQ hv',
            homPreTargetVertices_pathToHom]
          exact ⟨r.src.val, source_mem_preTargetVertices r.length_pos, r.src.prop⟩
        exact hy (pathToHom r.path) hr_mem

/-- Proposition 6.5, (ii) $\Leftrightarrow$ (iii): the unrolled maps are
bijective at all $w \notin \Sigma$ iff the one-step maps $\theta^F_w$ are bijective at all
$w \notin \Sigma$. -/
theorem unrolled_bijective_iff_thetaSet_bijective [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (F : (Paths Q)ᵒᵖ ⥤ Type w') :
    (∀ w ∉ U, Function.Bijective (unrolledMap F U w)) ↔
      (∀ w ∉ U, Function.Bijective (thetaSet F w)) := by
  suffices ∀ x : Q,
      (∀ z : Q, IncomingRel Q z x → z ∉ U → Function.Bijective (unrolledMap F U z)) →
        x ∉ U → (Function.Bijective (unrolledMap F U x) ↔ Function.Bijective (thetaSet F x)) by
    constructor
    · intro h₂ w hw
      exact (this w (fun z _ hz ↦ h₂ z hz) hw).mp (h₂ w hw)
    · intro h₃ w
      refine (wellFounded_incoming hQ).induction
        (C := fun y : Q ↦ y ∉ U → Function.Bijective (unrolledMap F U y))
        w fun y ih hy ↦ ?_
      exact (this y (fun z hz hzu ↦ ih z hz hzu) hy).mpr (h₃ y hy)
  intro w ih_pred hw
  let _ : DecidablePred (· ∈ U) := Classical.decPred (· ∈ U)
  let splitArrows :
      (∀ p : Σ v : Q, v ⟶ w, F.obj (op (ofVertex p.1))) ≃
        ((∀ q : Σ u : ReducedQuiver Q U, u.val ⟶ w, F.obj (op (ofVertex q.1.val))) ×
          (∀ q : Σ v : { z : Q // z ∉ U }, v.1 ⟶ w, F.obj (op (ofVertex q.1.1)))) :=
    { toFun := fun f ↦ (fun q ↦ f ⟨q.1.val, q.2⟩, fun q ↦ f ⟨q.1.1, q.2⟩)
      invFun := fun fg p ↦
        if hv : p.1 ∈ U then fg.1 ⟨⟨p.1, hv⟩, p.2⟩ else fg.2 ⟨⟨p.1, hv⟩, p.2⟩
      left_inv := fun f ↦ by
        funext ⟨v, a⟩
        by_cases hv : v ∈ U <;> simp [hv]
      right_inv := fun ⟨f₁, f₂⟩ ↦ by
        refine Prod.ext (funext fun ⟨⟨v, hv⟩, a⟩ ↦ ?_) (funext fun ⟨⟨v, hv⟩, a⟩ ↦ ?_)
        · simp [hv]
        · simp [hv] }
  let expandNonMem :
      (∀ q : Σ v : { z : Q // z ∉ U }, v.1 ⟶ w, F.obj (op (ofVertex q.1.1))) ≃
        (∀ q : Σ v : { z : Q // z ∉ U }, (v.1 ⟶ w) × RedPath Q U v.1,
          F.obj (op (ofVertex q.2.2.src.val))) :=
    { toFun := fun f q ↦ unrolledMap F U q.1.1 (f ⟨q.1, q.2.1⟩) q.2.2
      invFun := fun g q ↦
        (Equiv.ofBijective (unrolledMap F U q.1.1)
          (ih_pred q.1.1 (show IncomingRel Q q.1.1 w from ⟨q.2⟩) q.1.2)).symm
          fun r' ↦ g ⟨q.1, q.2, r'⟩
      left_inv := fun f ↦ by
        funext ⟨v, a⟩
        dsimp only
        exact (Equiv.ofBijective (unrolledMap F U v.1)
          (ih_pred v.1 (show IncomingRel Q v.1 w from ⟨a⟩) v.2)).symm_apply_apply
          (f ⟨v, a⟩)
      right_inv := fun g ↦ by
        funext ⟨v, a, r'⟩
        dsimp only
        exact congrFun ((Equiv.ofBijective (unrolledMap F U v.1)
          (ih_pred v.1 (show IncomingRel Q v.1 w from ⟨a⟩) v.2)).apply_symm_apply _) r' }
  let srcOfSum :
      ((Σ u : ReducedQuiver Q U, u.val ⟶ w) ⊕
        (Σ v : { z : Q // z ∉ U }, (v.1 ⟶ w) × RedPath Q U v.1)) → Q
    | Sum.inl q => q.1.val
    | Sum.inr q => q.2.2.src.val
  have hsrc : ∀ s, ((redPathLastArrowEquiv hw).symm s).src.val = srcOfSum s := by
    rintro (q | q) <;> simp [srcOfSum, redPathFromLastArrow]
  let pullSum :
      (∀ r : RedPath Q U w, F.obj (op (ofVertex r.src.val))) ≃
        ((∀ q : Σ u : ReducedQuiver Q U, u.val ⟶ w, F.obj (op (ofVertex q.1.val))) ×
          (∀ q : Σ v : { z : Q // z ∉ U }, (v.1 ⟶ w) × RedPath Q U v.1,
            F.obj (op (ofVertex q.2.2.src.val)))) :=
    ((Equiv.piCongrLeft' (fun r : RedPath Q U w ↦ F.obj (op (ofVertex r.src.val)))
        (redPathLastArrowEquiv hw)).trans
      (Equiv.piCongrRight fun s ↦
        Equiv.cast (congrArg (fun z ↦ F.obj (op (ofVertex z))) (hsrc s)))).trans
      (Equiv.sumPiEquivProdPi fun s ↦ F.obj (op (ofVertex (srcOfSum s))))
  let totalSymm :=
    pullSum.trans ((Equiv.prodCongr (Equiv.refl _) expandNonMem.symm).trans splitArrows.symm)
  have hpull_inl :
      ∀ h q, (pullSum h).1 q = h (redPathFromLastArrow (Sum.inl q)) := by
    intro h q
    change cast (congrArg (fun z ↦ F.obj (op (ofVertex z))) (hsrc (Sum.inl q)))
      (h ((redPathLastArrowEquiv hw).symm (Sum.inl q))) =
      h (redPathFromLastArrow (Sum.inl q))
    have heq_s : (redPathLastArrowEquiv hw).symm (Sum.inl q) = redPathFromLastArrow (Sum.inl q) :=
      redPathLastArrowEquiv_symm_apply hw (Sum.inl q)
    refine eq_of_heq ((cast_heq _ _).trans ?_)
    rw [heq_s]
    rfl
  have hpull_inr :
      ∀ h q, (pullSum h).2 q = h (redPathFromLastArrow (Sum.inr q)) := by
    intro h q
    change cast (congrArg (fun z ↦ F.obj (op (ofVertex z))) (hsrc (Sum.inr q)))
      (h ((redPathLastArrowEquiv hw).symm (Sum.inr q))) =
      h (redPathFromLastArrow (Sum.inr q))
    have heq_s : (redPathLastArrowEquiv hw).symm (Sum.inr q) = redPathFromLastArrow (Sum.inr q) :=
      redPathLastArrowEquiv_symm_apply hw (Sum.inr q)
    refine eq_of_heq ((cast_heq _ _).trans ?_)
    rw [heq_s]
    rfl
  have hcomp_eq : totalSymm ∘ unrolledMap F U w = thetaSet F w := by
    funext x p
    rcases p with ⟨v, a⟩
    dsimp only [Function.comp_apply, totalSymm, splitArrows, expandNonMem,
      Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_refl, id_eq,
      Equiv.coe_fn_symm_mk]
    by_cases hv : v ∈ U
    · simp only [hv, ↓reduceDIte]
      exact hpull_inl (unrolledMap F U w x) ⟨⟨v, hv⟩, a⟩
    · simp only [hv, ↓reduceDIte]
      let hbij_v := ih_pred v (show IncomingRel Q v w from ⟨a⟩) hv
      apply hbij_v.injective
      change (Equiv.ofBijective (unrolledMap F U v) hbij_v)
        ((Equiv.ofBijective (unrolledMap F U v) hbij_v).symm
          fun r' ↦ (pullSum (unrolledMap F U w x)).2 ⟨⟨v, hv⟩, a, r'⟩) = _
      rw [(Equiv.ofBijective (unrolledMap F U v) hbij_v).apply_symm_apply]
      funext r'
      rw [hpull_inr]
      dsimp only [unrolledMap, thetaSet, redPathFromLastArrow]
      have hc : pathToHom (r'.path.cons a) = pathToHom r'.path ≫ pathToHom a.toPath := rfl
      rw [hc, op_comp, F.map_comp]
      rfl
  constructor
  · intro hunr
    rw [← hcomp_eq]
    exact totalSymm.bijective.comp hunr
  · intro htheta
    have hcomp_bij : Function.Bijective (totalSymm ∘ unrolledMap F U w) := by
      rwa [hcomp_eq]
    have hid : totalSymm.symm ∘ (totalSymm ∘ unrolledMap F U w) = unrolledMap F U w := by
      funext x
      exact totalSymm.symm_apply_apply _
    rw [← hid]
    exact totalSymm.symm.bijective.comp hcomp_bij

/-- Proposition 6.5 (lines 753–770): three-way `List.TFAE` equivalence between
the $G_\Sigma$-sheaf condition, the unrolled product condition, and the one-step product condition.
-/
theorem isSheaf_subcatTopology_tfae [Finite Q] (hQ : Quiver.IsAcyclic Q) (U : Set Q)
    (F : (Paths Q)ᵒᵖ ⥤ Type w') :
    List.TFAE
      [ Presieve.IsSheaf (subcatTopology hQ U) F,
        ∀ w ∉ U, Function.Bijective (unrolledMap F U w),
        ∀ w ∉ U, Function.Bijective (thetaSet F w) ] := by
  tfae_have 1 ↔ 2 := isSheaf_subcatTopology_iff_unrolled hQ U F
  tfae_have 2 ↔ 3 := unrolled_bijective_iff_thetaSet_bijective hQ U F
  tfae_finish

/-- Proposition 6.5 consequence (lines 771–772): if $F$ is a $G_\Sigma$-sheaf and
no vertex of $\Sigma$ admits a path to $w$, then $F(w)$ is a singleton (`∃! x, True`). -/
theorem existsUnique_of_isSheaf_of_forall_isEmpty_path [Finite Q] (hQ : Quiver.IsAcyclic Q)
    {U : Set Q} {F : (Paths Q)ᵒᵖ ⥤ Type w'} (hF : Presieve.IsSheaf (subcatTopology hQ U) F)
    {w : Q} (hno : ∀ u ∈ U, IsEmpty (Path u w)) :
    ∃! _ : F.obj (op (ofVertex w)), True := by
  have hw : w ∉ U := fun hw_mem ↦ (hno w hw_mem).false Path.nil
  have hbij : Function.Bijective (unrolledMap F U w) :=
    (isSheaf_subcatTopology_iff_unrolled hQ U F).mp hF w hw
  have _ : IsEmpty (RedPath Q U w) := ⟨fun r ↦ (hno r.src.val r.src.prop).false r.path⟩
  obtain ⟨x, -⟩ := hbij.surjective isEmptyElim
  refine ⟨x, trivial, fun y _ ↦ hbij.injective ?_⟩
  funext r
  exact isEmptyElim r

end ReducedQuiverAndSheafTFAE

end

end Papers.arxiv_2510_23580
