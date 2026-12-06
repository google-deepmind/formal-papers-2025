module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ToricTopology.PolytopeCorners
public import PaperLib.AlgebraicTopology.ToricTopology.QuadricManifold
public import PaperLib.Combinatorics.SimplePolytope.NormalFan
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2503_00446.EquivariantCalculus
public import Papers.arxiv_2503_00446.EquivariantPolar
public import Papers.arxiv_2503_00446.VertexChartAtlas

import PaperLib.Topology.Circle.Bruschlinsky
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# From Complex Equivariant Diffeomorphisms to Corners (`arXiv:2503.00446`, Thm 4.1(1)–(2))

Formalizes Lemma 4.4 (`\label{RPl1}`, `main.tex:589–603`) and Parts (1) and (2) of Theorem 4.1
(`\label{RPth}`, `main.tex:506–536`) under standard Lean axioms:
- Induced orbit-space homeomorphism `orbitHomeomorphOfComplexDiffeo : P.carrier ≃ₜ Q.carrier`,
  facet/vertex preservation, and global matching of vertex open covers `complexVertexOpen`;
- Lemma 4.4 (`\label{RPl1}`): local `(Fin n → Circle)`-equivariant $C^\infty$ slice diffeomorphism
  `vertexSliceDiffeomorph` and aligned `TorusEquivC1Diffeo n` bundle `sliceDiffeoOfComplex` (with
  full $C^\infty$ regularity `contDiffOn_sliceDiffeoOfComplex`);
- Theorem 4.1(1) (`\label{RPth}`): global continuous real-valued phase lifts
  `ψ : P.carrier → F₁ → ℝ` and global polar representation `exists_polar_form_of_complexDiffeo`
  via contractibility of `P.carrier` and Bruschlinsky's theorem;
- Theorem 4.1(2) (`\label{RPth}`): $C^1$ diffeomorphism `quadraticCornersDiffeomorphOfComplex`
  between `P.QuadraticPolytopeCorners` and `Q.QuadraticPolytopeCorners` preserving facets and
  satisfying vanishing off-diagonal boundary partial derivatives
  `quadraticCornersDiffeomorphOfComplex_boundary_deriv`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Filter Function GeomHPolytope Set Topology
open scoped ContDiff Manifold

section OrbitAndFacets

variable {F₁ : Type*} {F₂ : Type*} [Fintype F₁] [Fintype F₂] {n : ℕ}
variable (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
variable [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]

/-- Symmetric weak equivariance of `Φ.symm` with respect to `σ.symm`. -/
theorem symm_smul_of_equivariant (σ : F₁ ≃ F₂)
    (Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F₁ + n), 𝓡 (Fintype.card F₂ + n)⟯
      Q.QuadricComplexMomentAngle)
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (t : F₂ → Circle) (w : Q.QuadricComplexMomentAngle) :
    Φ.symm (t • w) = (fun i ↦ t (σ i)) • Φ.symm w := by
  have h := hΦ (fun i ↦ t (σ i)) (Φ.symm w)
  have h' : Φ ((fun i ↦ t (σ i)) • Φ.symm w) = t • w := by
    simpa [Equiv.apply_symm_apply, Φ.apply_symm_apply] using h
  exact (Φ.symm_apply_eq).mpr h'.symm

private lemma complexOrbitProj_map_const_on_fiber (σ : F₁ ≃ F₂)
    (Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F₁ + n), 𝓡 (Fintype.card F₂ + n)⟯
      Q.QuadricComplexMomentAngle)
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (z : P.QuadricComplexMomentAngle) :
    Q.complexOrbitProj hQ.out (Φ z) =
      Q.complexOrbitProj hQ.out
        (Φ (P.realToComplexQuadric (P.canonicalSection (P.complexOrbitProj hP.out z)))) := by
  set z₀ := P.realToComplexQuadric (P.canonicalSection (P.complexOrbitProj hP.out z))
  have hproj : P.complexOrbitProj hP.out z = P.complexOrbitProj hP.out z₀ := by
    dsimp only [z₀]
    rw [P.complexOrbitProj_realToComplexQuadric hP.out, P.realOrbitProj_canonicalSection hP.out]
  obtain ⟨t, ht⟩ := (P.complexOrbitProj_eq_iff_orbitRel hP.out).mp hproj
  change t • z₀ = z at ht
  rw [← ht, hΦ t z₀, Q.complexOrbitProj_smul hQ.out]

private lemma complexOrbitProj_symm_const_on_fiber (σ : F₁ ≃ F₂)
    (Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F₁ + n), 𝓡 (Fintype.card F₂ + n)⟯
      Q.QuadricComplexMomentAngle)
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (w : Q.QuadricComplexMomentAngle) :
    P.complexOrbitProj hP.out (Φ.symm w) =
      P.complexOrbitProj hP.out
        (Φ.symm (Q.realToComplexQuadric (Q.canonicalSection (Q.complexOrbitProj hQ.out w)))) := by
  set w₀ := Q.realToComplexQuadric (Q.canonicalSection (Q.complexOrbitProj hQ.out w))
  have hproj : Q.complexOrbitProj hQ.out w = Q.complexOrbitProj hQ.out w₀ := by
    dsimp only [w₀]
    rw [Q.complexOrbitProj_realToComplexQuadric hQ.out, Q.realOrbitProj_canonicalSection hQ.out]
  obtain ⟨t, ht⟩ := (Q.complexOrbitProj_eq_iff_orbitRel hQ.out).mp hproj
  change t • w₀ = w at ht
  rw [← ht, symm_smul_of_equivariant P Q σ Φ hΦ t w₀, P.complexOrbitProj_smul hP.out]

/-- Orbit-space homeomorphism `g_P : P.carrier ≃ₜ Q.carrier` induced by a weakly
`(F₁ → Circle)`-equivariant diffeomorphism `Φ : 𝒵_P ≃ₘ 𝒵_Q`. -/
def orbitHomeomorphOfComplexDiffeo (σ : F₁ ≃ F₂)
    (Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F₁ + n), 𝓡 (Fintype.card F₂ + n)⟯
      Q.QuadricComplexMomentAngle)
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z) :
    P.carrier ≃ₜ Q.carrier where
  toFun x := Q.complexOrbitProj hQ.out (Φ (P.realToComplexQuadric (P.canonicalSection x)))
  invFun y := P.complexOrbitProj hP.out (Φ.symm (Q.realToComplexQuadric (Q.canonicalSection y)))
  left_inv x := by
    dsimp only
    rw [← complexOrbitProj_symm_const_on_fiber P Q σ Φ hΦ]
    simp only [Diffeomorph.symm_apply_apply]
    rw [P.complexOrbitProj_realToComplexQuadric hP.out, P.realOrbitProj_canonicalSection hP.out]
  right_inv y := by
    dsimp only
    rw [← complexOrbitProj_map_const_on_fiber P Q σ Φ hΦ]
    simp only [Diffeomorph.apply_symm_apply]
    rw [Q.complexOrbitProj_realToComplexQuadric hQ.out, Q.realOrbitProj_canonicalSection hQ.out]
  continuous_toFun :=
    (Q.continuous_complexOrbitProj hQ.out).comp
      (Φ.continuous.comp (P.continuous_realToComplexQuadric.comp P.continuous_canonicalSection))
  continuous_invFun :=
    (P.continuous_complexOrbitProj hP.out).comp
      (Φ.symm.continuous.comp
        (Q.continuous_realToComplexQuadric.comp Q.continuous_canonicalSection))

section
variable (σ : F₁ ≃ F₂)
variable (Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F₁ + n), 𝓡 (Fintype.card F₂ + n)⟯
  Q.QuadricComplexMomentAngle)
variable (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
  Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)

@[simp]
theorem orbitHomeomorphOfComplexDiffeo_apply (x : P.carrier) :
    orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x =
      Q.complexOrbitProj hQ.out (Φ (P.realToComplexQuadric (P.canonicalSection x))) := by rfl

@[simp]
theorem orbitHomeomorphOfComplexDiffeo_symm_apply (y : Q.carrier) :
    (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ).symm y =
      P.complexOrbitProj hP.out (Φ.symm (Q.realToComplexQuadric (Q.canonicalSection y))) := by
  rfl

theorem complexOrbitProj_orbitHomeomorph (z : P.QuadricComplexMomentAngle) :
    Q.complexOrbitProj hQ.out (Φ z) =
      orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ (P.complexOrbitProj hP.out z) :=
  complexOrbitProj_map_const_on_fiber P Q σ Φ hΦ z

theorem complexOrbitProj_symm_orbitHomeomorph (w : Q.QuadricComplexMomentAngle) :
    P.complexOrbitProj hP.out (Φ.symm w) =
      (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ).symm (Q.complexOrbitProj hQ.out w) :=
  complexOrbitProj_symm_const_on_fiber P Q σ Φ hΦ w

private lemma complexCoord_eq_zero_of_eq_zero
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {z : P.QuadricComplexMomentAngle} {f : F₁}
    (hzf : (z : F₁ → ℂ) f = 0) : ((Φ z : Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f) = 0 := by
  classical
  let t : F₁ → Circle := Function.update 1 f (-1 : Circle)
  have htz : t • z = z := by
    apply (P.mem_stabilizer_quadricComplex_iff).mpr
    intro g hzg
    have hgf : g ≠ f := fun h ↦ hzg (h ▸ hzf)
    simp [t, Function.update_of_ne hgf]
  have hfeq := congrFun (congrArg Subtype.val (hΦ t z)) (σ f)
  rw [htz] at hfeq
  change ((Φ z : Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f) =
    (t (σ.symm (σ f)) : ℂ) * ((Φ z : Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f) at hfeq
  simp only [t, Equiv.symm_apply_apply, Function.update_self, Circle.coe_neg, Circle.coe_one,
    neg_mul, one_mul] at hfeq
  exact CharZero.eq_neg_self_iff.mp hfeq

/-- Coordinate zero preservation under weakly equivariant diffeomorphisms `Φ`. -/
theorem complexCoord_eq_zero_iff_of_equivariant
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (z : P.QuadricComplexMomentAngle) (f : F₁) :
    (z : F₁ → ℂ) f = 0 ↔ ((Φ z : Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f) = 0 := by
  refine ⟨complexCoord_eq_zero_of_eq_zero P Q σ Φ hΦ, fun hw ↦ ?_⟩
  have h := complexCoord_eq_zero_of_eq_zero Q P σ.symm Φ.symm
    (symm_smul_of_equivariant P Q σ Φ hΦ) (z := Φ z) (f := σ f) hw
  simpa using h

/-- Facet-slack zero preservation under `orbitHomeomorphOfComplexDiffeo`. -/
theorem slack_eq_zero_iff_orbitHomeomorph (x : P.carrier) (f : F₁) :
    P.slack x.1 f = 0 ↔
      Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x).1 (σ f) = 0 := by
  let z := P.realToComplexQuadric (P.canonicalSection x)
  have hzx : P.complexOrbitProj hP.out z = x := by
    dsimp only [z]
    rw [P.complexOrbitProj_realToComplexQuadric hP.out, P.realOrbitProj_canonicalSection hP.out]
  have hzP : P.slack x.1 f = ‖(z : F₁ → ℂ) f‖ ^ 2 := by
    simpa [hzx] using P.slack_complexOrbitProj hP.out z f
  have hzQ : Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x).1 (σ f) =
      ‖((Φ z : Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f)‖ ^ 2 := by
    rw [← hzx, ← complexOrbitProj_orbitHomeomorph P Q σ Φ hΦ z]
    exact Q.slack_complexOrbitProj hQ.out (Φ z) (σ f)
  rw [hzP, hzQ, sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero]
  exact complexCoord_eq_zero_iff_of_equivariant P Q σ Φ hΦ z f

/-- Active facet sets correspond under `σ` along `orbitHomeomorphOfComplexDiffeo`. -/
theorem activeFacets_orbitHomeomorph (x : P.carrier) :
    Q.activeFacets (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x).1 =
      (P.activeFacets x.1).map σ.toEmbedding := by
  ext j
  obtain ⟨f, rfl⟩ := σ.surjective j
  rw [← Q.slack_eq_zero_iff_mem_activeFacets,
    ← slack_eq_zero_iff_orbitHomeomorph P Q σ Φ hΦ x f,
    P.slack_eq_zero_iff_mem_activeFacets, Finset.mem_map]
  simp

/-- `orbitHomeomorphOfComplexDiffeo` maps vertices of `P` to vertices of `Q`. -/
theorem orbitHomeomorph_vertex_mem {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1 ∈
      Q.vertices := by
  set g := orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ
  set w := (g ⟨v, (mem_vertices_iff.mp hv).1⟩).1
  set τ : Finset F₂ := (P.activeFacets v).map σ.toEmbedding
  have hact : Q.activeFacets w = τ := activeFacets_orbitHomeomorph P Q σ Φ hΦ ⟨v, _⟩
  have hw_face : w ∈ Q.faceSet τ :=
    (Q.subset_activeFacets_iff_mem_faceSet (g ⟨v, (mem_vertices_iff.mp hv).1⟩).2).mp
      hact.symm.subset
  have hcard : τ.card = n := by
    rw [Finset.card_map]
    exact (mem_vertices_iff.mp hv).2
  exact (hQ.out.mem_vertices_of_card_eq hw_face hcard).1

/-- Induced permutation `Equiv.Perm (Fin n)` matching active-facet indexings at `v` and
`w = g_P v`. -/
def vertexActivePerm {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1) :
    Equiv.Perm (Fin n) :=
  have hact : Q.activeFacets w = (P.activeFacets v).map σ.toEmbedding := by
    rw [hw_eq]
    exact activeFacets_orbitHomeomorph P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩
  let e : P.activeFacets v ≃ Q.activeFacets w :=
    { toFun := fun a ↦ ⟨σ a.1, hact ▸ Finset.mem_map_of_mem σ.toEmbedding a.2⟩
      invFun := fun b ↦ ⟨σ.symm b.1, by
        have hb : b.1 ∈ (P.activeFacets v).map σ.toEmbedding := hact ▸ b.2
        obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp hb
        simpa [← hab] using ha⟩
      left_inv := fun a ↦ Subtype.ext (σ.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (σ.apply_symm_apply b.1) }
  (P.vertexActiveEquiv hv).trans (e.trans (Q.vertexActiveEquiv hw).symm)

theorem vertexActivePerm_apply {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    (s : Fin n) :
    (Q.vertexActiveEquiv hw (vertexActivePerm P Q σ Φ hΦ hv hw hw_eq s)).1 =
      σ (P.vertexActiveEquiv hv s).1 := by
  simp [vertexActivePerm]

@[simp]
theorem vertexActivePerm_symm_apply {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    (t : Fin n) :
    σ (P.vertexActiveEquiv hv ((vertexActivePerm P Q σ Φ hΦ hv hw hw_eq).symm t)).1 =
      (Q.vertexActiveEquiv hw t).1 := by
  have h := vertexActivePerm_apply P Q σ Φ hΦ hv hw hw_eq
    ((vertexActivePerm P Q σ Φ hΦ hv hw hw_eq).symm t)
  simpa using h.symm

/-- Global preservation of vertex open charts `U_v` under `Φ`. -/
theorem complexVertexOpen_preimage_eq {v w : Fin n → ℝ} (hv : v ∈ P.vertices)
    (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    (z : P.QuadricComplexMomentAngle) :
    z ∈ complexVertexOpen P hv ↔ Φ z ∈ complexVertexOpen Q hw := by
  rw [mem_complexVertexOpen_iff, mem_complexVertexOpen_iff,
    complexOrbitProj_orbitHomeomorph P Q σ Φ hΦ z,
    P.mem_vertexOpen_iff_activeFacets_subset, Q.mem_vertexOpen_iff_activeFacets_subset,
    activeFacets_orbitHomeomorph P Q σ Φ hΦ, hw_eq,
    activeFacets_orbitHomeomorph P Q σ Φ hΦ]
  exact Finset.map_subset_map.symm

end

end OrbitAndFacets

section VertexSliceDiffeo

variable {F₁ : Type*} {F₂ : Type*} [Fintype F₁] [Fintype F₂] {n : ℕ}
variable (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
variable [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
variable (σ : F₁ ≃ F₂)
variable (Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F₁ + n), 𝓡 (Fintype.card F₂ + n)⟯
  Q.QuadricComplexMomentAngle)

private lemma vertexSymm_eq {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1) :
    v = (orbitHomeomorphOfComplexDiffeo Q P σ.symm Φ.symm
      (symm_smul_of_equivariant P Q σ Φ hΦ) ⟨w, (mem_vertices_iff.mp hw).1⟩).1 := by
  have h1 : (⟨w, (mem_vertices_iff.mp hw).1⟩ : Q.carrier) =
      orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩ :=
    Subtype.ext hw_eq
  have h2 := congrArg (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ).symm h1
  rw [Homeomorph.symm_apply_apply] at h2
  exact (congrArg Subtype.val h2).symm

/-- Active `w`-coordinates of `Φ ((complexVertexOpen_diffeomorph P hv).symm (y, φ))` are
independent of the inactive torus factor `φ`. -/
theorem complexVertexOpen_active_indep_of_inactive
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    (y : vertexComplexSliceOpens P hP.out hv)
    (φ₁ φ₂ : Fin (Fintype.card F₁ - n) → Circle) (t : Fin n) :
    let z₁ := (complexVertexOpen_diffeomorph P hv).symm (y, φ₁)
    let z₂ := (complexVertexOpen_diffeomorph P hv).symm (y, φ₂)
    ((Φ z₁.1 : Q.QuadricComplexMomentAngle) : F₂ → ℂ) (Q.vertexActiveEquiv hw t).1 =
      ((Φ z₂.1 : Q.QuadricComplexMomentAngle) : F₂ → ℂ) (Q.vertexActiveEquiv hw t).1 := by
  dsimp only
  let z₁ := (complexVertexOpen_diffeomorph P hv).symm (y, φ₁)
  let z₂ := (complexVertexOpen_diffeomorph P hv).symm (y, φ₂)
  let δφ : Fin (Fintype.card F₁ - n) → Circle := φ₁ * φ₂⁻¹
  let tz₂ : complexVertexOpens P hv :=
    ⟨vertexSplitTorus P hv 1 δφ • z₂.1,
      (mem_complexVertexOpens_iff hv).mpr (complexVertexOpen_torus_inv P hv
        (vertexSplitTorus P hv 1 δφ) ((mem_complexVertexOpens_iff hv).mp z₂.2))⟩
  have htz₂_chart : complexVertexOpen_diffeomorph P hv tz₂ = (y, φ₁) := by
    obtain ⟨h1, h2⟩ := complexVertexOpen_diffeomorph_equivariant P hv 1 δφ z₂
    have hz₂_chart : complexVertexOpen_diffeomorph P hv z₂ = (y, φ₂) :=
      (complexVertexOpen_diffeomorph P hv).apply_symm_apply (y, φ₂)
    ext1
    · apply Subtype.ext
      rw [h1, hz₂_chart]
      ext s; simp
    · rw [h2, hz₂_chart]
      ext k; simp [δφ, mul_assoc]
  have htz₂_eq : z₁.1 = vertexSplitTorus P hv 1 δφ • z₂.1 := by
    have h := (complexVertexOpen_diffeomorph P hv).symm_apply_eq.mpr htz₂_chart.symm
    exact congrArg Subtype.val h
  rw [htz₂_eq, hΦ, Q.smul_quadricComplex_val]
  let π := vertexActivePerm P Q σ Φ hΦ hv hw hw_eq
  have hact : σ.symm (Q.vertexActiveEquiv hw t).1 = (P.vertexActiveEquiv hv (π.symm t)).1 := by
    rw [← vertexActivePerm_symm_apply P Q σ Φ hΦ hv hw hw_eq t, Equiv.symm_apply_apply]
  rw [hact, vertexSplitTorus_active, Pi.one_apply, Circle.coe_one, one_mul]

/-- Smooth `(Fin n → Circle)`-equivariant diffeomorphism between the complex vertex slices
`S_v^P` and `S_w^Q` induced by a weakly equivariant diffeomorphism `Φ : 𝒵_P ≃ₘ 𝒵_Q`. -/
def vertexSliceDiffeomorph
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1) :
    vertexComplexSliceOpens P hP.out hv ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯
      vertexComplexSliceOpens Q hQ.out hw :=
  let hΦ_inv := symm_smul_of_equivariant P Q σ Φ hΦ
  let hv_eq := vertexSymm_eq P Q σ Φ hv hw hΦ hw_eq
  let fwdOpen (y : vertexComplexSliceOpens P hP.out hv) : complexVertexOpens Q hw :=
    let z₁ := (complexVertexOpen_diffeomorph P hv).symm (y, 1)
    ⟨Φ z₁.1, (mem_complexVertexOpens_iff hw).mpr
      ((complexVertexOpen_preimage_eq P Q σ Φ hΦ hv hw hw_eq z₁.1).mp
        ((mem_complexVertexOpens_iff hv).mp z₁.2))⟩
  let invOpen (z : vertexComplexSliceOpens Q hQ.out hw) : complexVertexOpens P hv :=
    let w₁ := (complexVertexOpen_diffeomorph Q hw).symm (z, 1)
    ⟨Φ.symm w₁.1, (mem_complexVertexOpens_iff hv).mpr
      ((complexVertexOpen_preimage_eq Q P σ.symm Φ.symm hΦ_inv hw hv hv_eq w₁.1).mp
        ((mem_complexVertexOpens_iff hw).mp w₁.2))⟩
  { toFun := fun y ↦ (complexVertexOpen_diffeomorph Q hw (fwdOpen y)).1
    invFun := fun z ↦ (complexVertexOpen_diffeomorph P hv (invOpen z)).1
    left_inv := fun y ↦ by
      apply Subtype.ext; ext s
      dsimp only [fwdOpen, invOpen]
      let z₁ := (complexVertexOpen_diffeomorph P hv).symm (y, 1)
      let w_open : complexVertexOpens Q hw :=
        ⟨Φ z₁.1, (mem_complexVertexOpens_iff hw).mpr
          ((complexVertexOpen_preimage_eq P Q σ Φ hΦ hv hw hw_eq z₁.1).mp
            ((mem_complexVertexOpens_iff hv).mp z₁.2))⟩
      let p_w := complexVertexOpen_diffeomorph Q hw w_open
      have hw_symm : (complexVertexOpen_diffeomorph Q hw).symm (p_w.1, p_w.2) = w_open :=
        (complexVertexOpen_diffeomorph Q hw).left_inv w_open
      rw [complexVertexOpen_diffeomorph_apply_fst]
      have hindep := complexVertexOpen_active_indep_of_inactive Q P σ.symm Φ.symm hΦ_inv hw hv
        hv_eq p_w.1 1 p_w.2 s
      dsimp only at hindep
      rw [hindep, hw_symm]
      change ((Φ.symm (Φ z₁.1) : P.QuadricComplexMomentAngle) : F₁ → ℂ)
        (P.vertexActiveEquiv hv s).1 = (y : Fin n → ℂ) s
      rw [Diffeomorph.symm_apply_apply]
      exact complexVertexOpen_diffeomorph_symm_active P hv (y, 1) s
    right_inv := fun z ↦ by
      apply Subtype.ext; ext t
      dsimp only [fwdOpen, invOpen]
      let w₁ := (complexVertexOpen_diffeomorph Q hw).symm (z, 1)
      let z_open : complexVertexOpens P hv :=
        ⟨Φ.symm w₁.1, (mem_complexVertexOpens_iff hv).mpr
          ((complexVertexOpen_preimage_eq Q P σ.symm Φ.symm hΦ_inv hw hv hv_eq w₁.1).mp
            ((mem_complexVertexOpens_iff hw).mp w₁.2))⟩
      let p_v := complexVertexOpen_diffeomorph P hv z_open
      have hv_symm : (complexVertexOpen_diffeomorph P hv).symm (p_v.1, p_v.2) = z_open :=
        (complexVertexOpen_diffeomorph P hv).left_inv z_open
      rw [complexVertexOpen_diffeomorph_apply_fst]
      have hindep := complexVertexOpen_active_indep_of_inactive P Q σ Φ hΦ hv hw
        hw_eq p_v.1 1 p_v.2 t
      dsimp only at hindep
      rw [hindep, hv_symm]
      change ((Φ (Φ.symm w₁.1) : Q.QuadricComplexMomentAngle) : F₂ → ℂ)
        (Q.vertexActiveEquiv hw t).1 = (z : Fin n → ℂ) t
      rw [Diffeomorph.apply_symm_apply]
      exact complexVertexOpen_diffeomorph_symm_active Q hw (z, 1) t
    contMDiff_toFun := by
      have hfwd : ContMDiff 𝓘(ℝ, Fin n → ℂ) (𝓡 (Fintype.card F₂ + n)) ∞ fwdOpen := by
        rw [← ContMDiff.subtypeVal_comp_iff (complexVertexOpens Q hw)]
        exact Φ.contMDiff.comp (contMDiff_subtype_val.comp
          ((complexVertexOpen_diffeomorph P hv).symm.contMDiff.comp
            (contMDiff_id.prodMk contMDiff_const)))
      exact contMDiff_fst.comp ((complexVertexOpen_diffeomorph Q hw).contMDiff.comp hfwd)
    contMDiff_invFun := by
      have hinv : ContMDiff 𝓘(ℝ, Fin n → ℂ) (𝓡 (Fintype.card F₁ + n)) ∞ invOpen := by
        rw [← ContMDiff.subtypeVal_comp_iff (complexVertexOpens P hv)]
        exact Φ.symm.contMDiff.comp (contMDiff_subtype_val.comp
          ((complexVertexOpen_diffeomorph Q hw).symm.contMDiff.comp
            (contMDiff_id.prodMk contMDiff_const)))
      exact contMDiff_fst.comp ((complexVertexOpen_diffeomorph P hv).contMDiff.comp hinv) }

@[simp]
theorem vertexSliceDiffeomorph_apply
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    (y : vertexComplexSliceOpens P hP.out hv) (t : Fin n) :
    ((vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq y :
        vertexComplexSliceOpens Q hQ.out hw) : Fin n → ℂ) t =
      ((Φ ((complexVertexOpen_diffeomorph P hv).symm (y, 1)).1 :
        Q.QuadricComplexMomentAngle) : F₂ → ℂ) (Q.vertexActiveEquiv hw t).1 := by
  let z₁ := (complexVertexOpen_diffeomorph P hv).symm (y, 1)
  let w_op : complexVertexOpens Q hw :=
    ⟨Φ z₁.1, (mem_complexVertexOpens_iff hw).mpr
      ((complexVertexOpen_preimage_eq P Q σ Φ hΦ hv hw hw_eq z₁.1).mp
        ((mem_complexVertexOpens_iff hv).mp z₁.2))⟩
  change ((complexVertexOpen_diffeomorph Q hw w_op).1 : Fin n → ℂ) t = _
  exact complexVertexOpen_diffeomorph_apply_fst Q hw w_op t

@[simp]
theorem vertexSliceDiffeomorph_symm_apply
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    (z : vertexComplexSliceOpens Q hQ.out hw) (s : Fin n) :
    (((vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq).symm z :
        vertexComplexSliceOpens P hP.out hv) : Fin n → ℂ) s =
      ((Φ.symm ((complexVertexOpen_diffeomorph Q hw).symm (z, 1)).1 :
        P.QuadricComplexMomentAngle) : F₁ → ℂ) (P.vertexActiveEquiv hv s).1 := by
  let w₁ := (complexVertexOpen_diffeomorph Q hw).symm (z, 1)
  let z_op : complexVertexOpens P hv :=
    ⟨Φ.symm w₁.1, (mem_complexVertexOpens_iff hv).mpr
      ((complexVertexOpen_preimage_eq Q P σ.symm Φ.symm
          (symm_smul_of_equivariant P Q σ Φ hΦ) hw hv
          (vertexSymm_eq P Q σ Φ hv hw hΦ hw_eq) w₁.1).mp
        ((mem_complexVertexOpens_iff hw).mp w₁.2))⟩
  change ((complexVertexOpen_diffeomorph P hv z_op).1 : Fin n → ℂ) s = _
  exact complexVertexOpen_diffeomorph_apply_fst P hv z_op s

/-- Equivariance of `vertexSliceDiffeomorph` with respect to `vertexActivePerm`. -/
theorem vertexSliceDiffeomorph_equivariant
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    (t₁ : Fin n → Circle) (y : vertexComplexSliceOpens P hP.out hv) :
    let ty : vertexComplexSliceOpens P hP.out hv :=
      ⟨torusSmul t₁ y.1, (mem_vertexComplexSliceOpens_iff hP.out hv).mpr
        (vertexComplexSlice_torus_inv P hP.out hv t₁
          ((mem_vertexComplexSliceOpens_iff hP.out hv).mp y.2))⟩
    let π := vertexActivePerm P Q σ Φ hΦ hv hw hw_eq
    ((vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq ty :
        vertexComplexSliceOpens Q hQ.out hw) : Fin n → ℂ) =
      torusSmul (fun r ↦ t₁ (π.symm r))
        (vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq y).1 := by
  dsimp only
  let z₁ := (complexVertexOpen_diffeomorph P hv).symm (y, 1)
  let ty : vertexComplexSliceOpens P hP.out hv :=
    ⟨torusSmul t₁ y.1, (mem_vertexComplexSliceOpens_iff hP.out hv).mpr
      (vertexComplexSlice_torus_inv P hP.out hv t₁
        ((mem_vertexComplexSliceOpens_iff hP.out hv).mp y.2))⟩
  let tz₁ : complexVertexOpens P hv :=
    ⟨vertexSplitTorus P hv t₁ 1 • z₁.1,
      (mem_complexVertexOpens_iff hv).mpr (complexVertexOpen_torus_inv P hv
        (vertexSplitTorus P hv t₁ 1) ((mem_complexVertexOpens_iff hv).mp z₁.2))⟩
  have htz₁_chart : complexVertexOpen_diffeomorph P hv tz₁ = (ty, 1) := by
    obtain ⟨h1, h2⟩ := complexVertexOpen_diffeomorph_equivariant P hv t₁ 1 z₁
    have hz₁_chart : complexVertexOpen_diffeomorph P hv z₁ = (y, 1) :=
      (complexVertexOpen_diffeomorph P hv).apply_symm_apply (y, 1)
    ext1
    · apply Subtype.ext
      rw [h1, hz₁_chart]
    · rw [h2, hz₁_chart, one_mul]
  have hsymm_ty : ((complexVertexOpen_diffeomorph P hv).symm (ty, 1)).1 =
      vertexSplitTorus P hv t₁ 1 • z₁.1 :=
    congrArg Subtype.val ((complexVertexOpen_diffeomorph P hv).symm_apply_eq.mpr htz₁_chart.symm)
  ext r
  rw [vertexSliceDiffeomorph_apply, torusSmul_apply, vertexSliceDiffeomorph_apply, hsymm_ty,
    hΦ, Q.smul_quadricComplex_val]
  let π := vertexActivePerm P Q σ Φ hΦ hv hw hw_eq
  have hact : σ.symm (Q.vertexActiveEquiv hw r).1 = (P.vertexActiveEquiv hv (π.symm r)).1 := by
    rw [← vertexActivePerm_symm_apply P Q σ Φ hΦ hv hw hw_eq r, Equiv.symm_apply_apply]
  rw [hact, vertexSplitTorus_active]

/-- Reindexed target complex slice `{z | z ∘ π⁻¹ ∈ S_w^Q}` aligning active-facet coordinates of
`w` with those of `v`. -/
def alignedSliceTarget
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1) :
    Set (Fin n → ℂ) :=
  {z | (fun r ↦ z ((vertexActivePerm P Q σ Φ hΦ hv hw hw_eq).symm r)) ∈
    vertexComplexSlice Q hQ.out hw}

@[simp]
theorem mem_alignedSliceTarget_iff
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    (z : Fin n → ℂ) :
    z ∈ alignedSliceTarget P Q σ Φ hΦ hv hw hw_eq ↔
      (fun r ↦ z ((vertexActivePerm P Q σ Φ hΦ hv hw hw_eq).symm r)) ∈
        vertexComplexSlice Q hQ.out hw :=
  Iff.rfl

private def sliceMapAligned
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    (y : Fin n → ℂ) : Fin n → ℂ := by
  classical
  exact if hy : y ∈ vertexComplexSlice P hP.out hv then
    fun s ↦ ((vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq
      ⟨y, (mem_vertexComplexSliceOpens_iff hP.out hv).mpr hy⟩ :
      vertexComplexSliceOpens Q hQ.out hw) : Fin n → ℂ)
      (vertexActivePerm P Q σ Φ hΦ hv hw hw_eq s)
  else 0

private lemma sliceMapAligned_of_mem
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    {y : Fin n → ℂ} (hy : y ∈ vertexComplexSlice P hP.out hv) (s : Fin n) :
    sliceMapAligned P Q σ Φ hΦ hv hw hw_eq y s =
      ((Φ ((complexVertexOpen_diffeomorph P hv).symm
          (⟨y, (mem_vertexComplexSliceOpens_iff hP.out hv).mpr hy⟩, 1)).1 :
        Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ (P.vertexActiveEquiv hv s).1) := by
  classical
  dsimp only [sliceMapAligned]
  rw [dite_eq_left hy, vertexSliceDiffeomorph_apply, vertexActivePerm_apply]

private def sliceInvAligned
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    (z : Fin n → ℂ) : Fin n → ℂ := by
  classical
  exact if hz : z ∈ alignedSliceTarget P Q σ Φ hΦ hv hw hw_eq then
    (((vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq).symm
      ⟨fun r ↦ z ((vertexActivePerm P Q σ Φ hΦ hv hw hw_eq).symm r),
        (mem_vertexComplexSliceOpens_iff hQ.out hw).mpr hz⟩ :
      vertexComplexSliceOpens P hP.out hv) : Fin n → ℂ)
  else 0

private lemma sliceInvAligned_of_mem
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    {z : Fin n → ℂ} (hz : z ∈ alignedSliceTarget P Q σ Φ hΦ hv hw hw_eq) :
    sliceInvAligned P Q σ Φ hΦ hv hw hw_eq z =
      (((vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq).symm
        ⟨fun r ↦ z ((vertexActivePerm P Q σ Φ hΦ hv hw hw_eq).symm r),
          (mem_vertexComplexSliceOpens_iff hQ.out hw).mpr hz⟩ :
        vertexComplexSliceOpens P hP.out hv) : Fin n → ℂ) := by
  classical
  dsimp only [sliceInvAligned]
  rw [dite_eq_left hz]

private lemma contDiffOn_sliceMapAligned
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1) :
    ContDiffOn ℝ ∞ (sliceMapAligned P Q σ Φ hΦ hv hw hw_eq)
      (vertexComplexSlice P hP.out hv) := by
  let π := vertexActivePerm P Q σ Φ hΦ hv hw hw_eq
  let L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    ({ toFun := fun z s ↦ z (π s)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)).toContinuousLinearMap
  have hmdiff : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun u : vertexComplexSliceOpens P hP.out hv ↦
        L (vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq u).1) :=
    L.contMDiff.comp (contMDiff_subtype_val.comp
      (vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq).contMDiff)
  intro y₀ hy₀
  let u₀ : vertexComplexSliceOpens P hP.out hv :=
    ⟨y₀, (mem_vertexComplexSliceOpens_iff hP.out hv).mpr hy₀⟩
  have hat_sub : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun u : vertexComplexSliceOpens P hP.out hv ↦
        sliceMapAligned P Q σ Φ hΦ hv hw hw_eq u.1) u₀ := by
    refine (hmdiff.contMDiffAt (x := u₀)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    have hu : u.1 ∈ vertexComplexSlice P hP.out hv :=
      (mem_vertexComplexSliceOpens_iff hP.out hv).mp u.2
    classical
    dsimp only [sliceMapAligned, L]
    rw [dite_eq_left hu]
    rfl
  have hat : ContDiffAt ℝ ∞ (sliceMapAligned P Q σ Φ hΦ hv hw hw_eq) y₀ :=
    contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hat_sub)
  exact hat.contDiffWithinAt

private lemma isOpen_alignedSliceTarget
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1) :
    IsOpen (alignedSliceTarget P Q σ Φ hΦ hv hw hw_eq) :=
  (isOpen_vertexComplexSlice Q hQ.out hw).preimage
    (continuous_pi fun r ↦ continuous_apply
      ((vertexActivePerm P Q σ Φ hΦ hv hw hw_eq).symm r))

private lemma contDiffOn_sliceInvAligned
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1) :
    ContDiffOn ℝ ∞ (sliceInvAligned P Q σ Φ hΦ hv hw hw_eq)
      (alignedSliceTarget P Q σ Φ hΦ hv hw hw_eq) := by
  let π := vertexActivePerm P Q σ Φ hΦ hv hw hw_eq
  let U_B : TopologicalSpace.Opens (Fin n → ℂ) :=
    ⟨alignedSliceTarget P Q σ Φ hΦ hv hw hw_eq,
      isOpen_alignedSliceTarget P Q σ Φ hΦ hv hw hw_eq⟩
  let L_inv : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    ({ toFun := fun z r ↦ z (π.symm r)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)).toContinuousLinearMap
  let toOpenQ : U_B → vertexComplexSliceOpens Q hQ.out hw := fun u ↦
    ⟨L_inv u.1, (mem_vertexComplexSliceOpens_iff hQ.out hw).mpr u.2⟩
  have htoOpenQ : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ toOpenQ := by
    rw [← ContMDiff.subtypeVal_comp_iff (vertexComplexSliceOpens Q hQ.out hw)]
    exact L_inv.contMDiff.comp contMDiff_subtype_val
  have hmdiff : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun u : U_B ↦
        ((vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq).symm (toOpenQ u)).1) :=
    contMDiff_subtype_val.comp
      ((vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq).symm.contMDiff.comp htoOpenQ)
  intro z₀ hz₀
  let u₀ : U_B := ⟨z₀, hz₀⟩
  have hat_sub : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun u : U_B ↦ sliceInvAligned P Q σ Φ hΦ hv hw hw_eq u.1) u₀ := by
    refine (hmdiff.contMDiffAt (x := u₀)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    exact sliceInvAligned_of_mem P Q σ Φ hΦ hv hw hw_eq u.2
  have hat : ContDiffAt ℝ ∞ (sliceInvAligned P Q σ Φ hΦ hv hw hw_eq) z₀ :=
    contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hat_sub)
  exact hat.contDiffWithinAt

/-- Aligned `(Fin n → Circle)`-equivariant diffeomorphism bundle `TorusEquivC1Diffeo n` at a
vertex `v ∈ P.vertices` with `w = g_P(v) ∈ Q.vertices`. -/
def sliceDiffeoOfComplex
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1) :
    TorusEquivC1Diffeo n where
  A := vertexComplexSlice P hP.out hv
  B := alignedSliceTarget P Q σ Φ hΦ hv hw hw_eq
  f := sliceMapAligned P Q σ Φ hΦ hv hw hw_eq
  fInv := sliceInvAligned P Q σ Φ hΦ hv hw hw_eq
  isOpen_A := isOpen_vertexComplexSlice P hP.out hv
  isOpen_B := isOpen_alignedSliceTarget P Q σ Φ hΦ hv hw hw_eq
  zero_mem_A := zero_mem_vertexComplexSlice P hP.out hv
  zero_mem_B := by
    rw [mem_alignedSliceTarget_iff]
    exact zero_mem_vertexComplexSlice Q hQ.out hw
  A_inv := vertexComplexSlice_torus_inv P hP.out hv
  B_inv := fun t z hz ↦ by
    rw [mem_alignedSliceTarget_iff] at hz ⊢
    convert vertexComplexSlice_torus_inv Q hQ.out hw
      (fun r ↦ t ((vertexActivePerm P Q σ Φ hΦ hv hw hw_eq).symm r)) hz using 1
    ext r
    simp
  mapsTo := fun y hy ↦ by
    rw [mem_alignedSliceTarget_iff]
    let π := vertexActivePerm P Q σ Φ hΦ hv hw hw_eq
    let y_op : vertexComplexSliceOpens P hP.out hv :=
      ⟨y, (mem_vertexComplexSliceOpens_iff hP.out hv).mpr hy⟩
    have hmem := (mem_vertexComplexSliceOpens_iff hQ.out hw).mp
      (vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq y_op).2
    refine Set.mem_of_eq_of_mem ?_ hmem
    ext r
    rw [sliceMapAligned_of_mem P Q σ Φ hΦ hv hw hw_eq hy (π.symm r),
      vertexSliceDiffeomorph_apply, vertexActivePerm_symm_apply]
  inv_mapsTo := fun z hz ↦ by
    rw [sliceInvAligned_of_mem P Q σ Φ hΦ hv hw hw_eq hz]
    exact (mem_vertexComplexSliceOpens_iff hP.out hv).mp
      ((vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq).symm
        ⟨fun r ↦ z ((vertexActivePerm P Q σ Φ hΦ hv hw hw_eq).symm r),
          (mem_vertexComplexSliceOpens_iff hQ.out hw).mpr hz⟩).2
  leftInvOn := fun y hy ↦ by
    let π := vertexActivePerm P Q σ Φ hΦ hv hw hw_eq
    let y_op : vertexComplexSliceOpens P hP.out hv :=
      ⟨y, (mem_vertexComplexSliceOpens_iff hP.out hv).mpr hy⟩
    have hfy_mem : sliceMapAligned P Q σ Φ hΦ hv hw hw_eq y ∈
        alignedSliceTarget P Q σ Φ hΦ hv hw hw_eq := by
      rw [mem_alignedSliceTarget_iff]
      have hmem := (mem_vertexComplexSliceOpens_iff hQ.out hw).mp
        (vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq y_op).2
      refine Set.mem_of_eq_of_mem ?_ hmem
      ext r
      rw [sliceMapAligned_of_mem P Q σ Φ hΦ hv hw hw_eq hy (π.symm r),
        vertexSliceDiffeomorph_apply, vertexActivePerm_symm_apply]
    rw [sliceInvAligned_of_mem P Q σ Φ hΦ hv hw hw_eq hfy_mem]
    have hfy_slice : (fun r ↦ sliceMapAligned P Q σ Φ hΦ hv hw hw_eq y (π.symm r)) ∈
        vertexComplexSlice Q hQ.out hw :=
      (mem_alignedSliceTarget_iff P Q σ Φ hΦ hv hw hw_eq _).mp hfy_mem
    have harg : (⟨fun r ↦ sliceMapAligned P Q σ Φ hΦ hv hw hw_eq y (π.symm r),
        (mem_vertexComplexSliceOpens_iff hQ.out hw).mpr hfy_slice⟩ :
        vertexComplexSliceOpens Q hQ.out hw) =
        vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq y_op := by
      apply Subtype.ext; ext r
      change sliceMapAligned P Q σ Φ hΦ hv hw hw_eq y (π.symm r) =
        ((vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq y_op :
          vertexComplexSliceOpens Q hQ.out hw) : Fin n → ℂ) r
      rw [sliceMapAligned_of_mem P Q σ Φ hΦ hv hw hw_eq hy (π.symm r),
        vertexSliceDiffeomorph_apply, vertexActivePerm_symm_apply]
    rw [harg, Diffeomorph.symm_apply_apply]
  rightInvOn := fun z hz ↦ by
    let π := vertexActivePerm P Q σ Φ hΦ hv hw hw_eq
    let z_op : vertexComplexSliceOpens Q hQ.out hw :=
      ⟨fun r ↦ z (π.symm r), (mem_vertexComplexSliceOpens_iff hQ.out hw).mpr hz⟩
    let y_op := (vertexSliceDiffeomorph P Q σ Φ hΦ hv hw hw_eq).symm z_op
    have hy_mem : sliceInvAligned P Q σ Φ hΦ hv hw hw_eq z ∈
        vertexComplexSlice P hP.out hv := by
      rw [sliceInvAligned_of_mem P Q σ Φ hΦ hv hw hw_eq hz]
      exact (mem_vertexComplexSliceOpens_iff hP.out hv).mp y_op.2
    ext s
    rw [sliceMapAligned_of_mem P Q σ Φ hΦ hv hw hw_eq hy_mem s]
    have hy_eq : (⟨sliceInvAligned P Q σ Φ hΦ hv hw hw_eq z,
        (mem_vertexComplexSliceOpens_iff hP.out hv).mpr hy_mem⟩ :
        vertexComplexSliceOpens P hP.out hv) = y_op :=
      Subtype.ext (sliceInvAligned_of_mem P Q σ Φ hΦ hv hw hw_eq hz)
    rw [hy_eq, ← vertexActivePerm_apply P Q σ Φ hΦ hv hw hw_eq s,
      ← vertexSliceDiffeomorph_apply P Q σ Φ hΦ hv hw hw_eq y_op (π s),
      Diffeomorph.apply_symm_apply]
    change z (π.symm (π s)) = z s
    rw [Equiv.symm_apply_apply]
  contDiffOn_f := (contDiffOn_sliceMapAligned P Q σ Φ hΦ hv hw hw_eq).of_le (by simp)
  contDiffOn_fInv := (contDiffOn_sliceInvAligned P Q σ Φ hΦ hv hw hw_eq).of_le (by simp)
  equivariant := fun t₁ y hy ↦ by
    let π := vertexActivePerm P Q σ Φ hΦ hv hw hw_eq
    let y_op : vertexComplexSliceOpens P hP.out hv :=
      ⟨y, (mem_vertexComplexSliceOpens_iff hP.out hv).mpr hy⟩
    have hty : torusSmul t₁ y ∈ vertexComplexSlice P hP.out hv :=
      vertexComplexSlice_torus_inv P hP.out hv t₁ hy
    ext s
    rw [sliceMapAligned_of_mem P Q σ Φ hΦ hv hw hw_eq hty s, torusSmul_apply,
      sliceMapAligned_of_mem P Q σ Φ hΦ hv hw hw_eq hy s,
      ← vertexActivePerm_apply P Q σ Φ hΦ hv hw hw_eq s,
      ← vertexSliceDiffeomorph_apply P Q σ Φ hΦ hv hw hw_eq _ (π s),
      ← vertexSliceDiffeomorph_apply P Q σ Φ hΦ hv hw hw_eq y_op (π s)]
    have heq := vertexSliceDiffeomorph_equivariant P Q σ Φ hΦ hv hw hw_eq t₁ y_op
    have heq_s := congrFun heq (π s)
    rw [heq_s, torusSmul_apply, Equiv.symm_apply_apply]

@[simp]
theorem sliceDiffeoOfComplex_A
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1) :
    (sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq).A = vertexComplexSlice P hP.out hv := by
  rfl

@[simp]
theorem sliceDiffeoOfComplex_B
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1) :
    (sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq).B =
      alignedSliceTarget P Q σ Φ hΦ hv hw hw_eq := by
  rfl

theorem sliceDiffeoOfComplex_apply_of_mem
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    {y : Fin n → ℂ} (hy : y ∈ vertexComplexSlice P hP.out hv) (s : Fin n) :
    (sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq).f y s =
      ((Φ ((complexVertexOpen_diffeomorph P hv).symm
          (⟨y, (mem_vertexComplexSliceOpens_iff hP.out hv).mpr hy⟩, 1)).1 :
        Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ (P.vertexActiveEquiv hv s).1) :=
  sliceMapAligned_of_mem P Q σ Φ hΦ hv hw hw_eq hy s

/-- Full $C^\infty$ smoothness of `(sliceDiffeoOfComplex ...).f` on its open source `A`. -/
theorem contDiffOn_sliceDiffeoOfComplex_top
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1) :
    ContDiffOn ℝ ∞ (sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq).f
      (sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq).A :=
  contDiffOn_sliceMapAligned P Q σ Φ hΦ hv hw hw_eq

/-- Full $C^\infty$ smoothness of `(sliceDiffeoOfComplex ...).fInv` on its open target `B`. -/
theorem contDiffOn_sliceDiffeoOfComplex_inv_top
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1) :
    ContDiffOn ℝ ∞ (sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq).fInv
      (sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq).B :=
  contDiffOn_sliceInvAligned P Q σ Φ hΦ hv hw hw_eq

end VertexSliceDiffeo

section GlobalPolarPhase

variable {F₁ : Type*} {F₂ : Type*} [Fintype F₁] [Fintype F₂] {n : ℕ}
variable (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
variable [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
variable (σ : F₁ ≃ F₂)
variable (Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F₁ + n), 𝓡 (Fintype.card F₂ + n)⟯
  Q.QuadricComplexMomentAngle)

private lemma normalizeCircle_ofReal_pos {r : ℝ} (hr : 0 < r) :
    normalizeCircle (r : ℂ) = 1 := by
  have h1 : normalizeCircle (1 : ℂ) = 1 := by
    apply Circle.ext
    rw [coe_normalizeCircle one_ne_zero, norm_one, Complex.ofReal_one, div_one, Circle.coe_one]
  simpa [mul_one, h1] using normalizeCircle_smul_pos (w := (1 : ℂ)) hr

private lemma vertexSqrtSlacks_mem_nonnegSlice {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {x : P.carrier} (hx : x ∈ P.vertexOpen v) :
    (fun s ↦ Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hv s).1)) ∈
      nonnegSlice (vertexComplexSlice P hP.out hv) := by
  rw [mem_nonnegSlice_iff, mem_vertexComplexSlice_iff]
  refine ⟨fun _ ↦ Real.sqrt_nonneg _, fun j hj ↦ ?_⟩
  have hsq : (fun s ↦ ‖complexOfReal
      (fun s' ↦ Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hv s').1)) s‖ ^ 2) =
      fun s ↦ P.slack x.1 (P.vertexActiveEquiv hv s).1 := by
    ext s
    rw [complexOfReal_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (P.slack_nonneg_iff_mem_carrier.mpr x.2 _)]
  rw [hsq, P.vertexSlackExpr_slack]
  exact P.mem_vertexOpen_iff.mp hx j hj

private lemma canonicalSection_chart_symm {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {x : P.carrier} (hx : x ∈ P.vertexOpen v) :
    let R_v : Fin n → ℝ := fun s ↦ Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hv s).1)
    let hR : complexOfReal R_v ∈ vertexComplexSlice P hP.out hv :=
      ((mem_nonnegSlice_iff _ _).mp (vertexSqrtSlacks_mem_nonnegSlice P hv hx)).2
    ((complexVertexOpen_diffeomorph P hv).symm
      (⟨complexOfReal R_v, (mem_vertexComplexSliceOpens_iff hP.out hv).mpr hR⟩, 1)).1 =
      P.realToComplexQuadric (P.canonicalSection x) := by
  dsimp only
  let R_v : Fin n → ℝ := fun s ↦ Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hv s).1)
  have hR : complexOfReal R_v ∈ vertexComplexSlice P hP.out hv :=
    ((mem_nonnegSlice_iff _ _).mp (vertexSqrtSlacks_mem_nonnegSlice P hv hx)).2
  have hzx : P.realToComplexQuadric (P.canonicalSection x) ∈ complexVertexOpen P hv := by
    rw [mem_complexVertexOpen_iff, P.complexOrbitProj_realToComplexQuadric hP.out,
      P.realOrbitProj_canonicalSection hP.out]
    exact hx
  let zx_op : complexVertexOpens P hv :=
    ⟨P.realToComplexQuadric (P.canonicalSection x), (mem_complexVertexOpens_iff hv).mpr hzx⟩
  have hchart : complexVertexOpen_diffeomorph P hv zx_op =
      (⟨complexOfReal R_v, (mem_vertexComplexSliceOpens_iff hP.out hv).mpr hR⟩, 1) := by
    ext1
    · apply Subtype.ext; ext s
      change ((complexVertexOpen_diffeomorph P hv zx_op).1 : Fin n → ℂ) s = complexOfReal R_v s
      rw [complexVertexOpen_diffeomorph_apply_fst, P.realToComplexQuadric_val,
        P.canonicalSection_val, complexOfReal_apply]
    · funext k
      change (complexVertexOpen_diffeomorph P hv zx_op).2 k = 1
      rw [complexVertexOpen_diffeomorph_apply_snd, P.realToComplexQuadric_val,
        P.canonicalSection_val]
      exact normalizeCircle_ofReal_pos (Real.sqrt_pos.mpr
        (P.mem_vertexOpen_iff.mp hx _ (P.vertexInactiveEquiv hv k).2))
  exact congrArg Subtype.val
    ((complexVertexOpen_diffeomorph P hv).symm_apply_eq.mpr hchart.symm)

theorem sliceDiffeoOfComplex_apply_canonicalSection
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    {x : P.carrier} (hx : x ∈ P.vertexOpen v) (s : Fin n) :
    (sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq).f
        (complexOfReal fun s' ↦ Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hv s').1)) s =
      ((Φ (P.realToComplexQuadric (P.canonicalSection x)) :
        Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ (P.vertexActiveEquiv hv s).1) := by
  have hR := ((mem_nonnegSlice_iff _ _).mp (vertexSqrtSlacks_mem_nonnegSlice P hv hx)).2
  rw [sliceDiffeoOfComplex_apply_of_mem P Q σ Φ hΦ hv hw hw_eq hR s,
    canonicalSection_chart_symm P hv hx]

theorem radiusMap_sliceDiffeoOfComplex_canonicalSection
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    {x : P.carrier} (hx : x ∈ P.vertexOpen v) (s : Fin n) :
    radiusMap (sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq).f
        (fun s' ↦ Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hv s').1)) s =
      Real.sqrt (Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x).1
        (σ (P.vertexActiveEquiv hv s).1)) := by
  rw [radiusMap_apply, sliceDiffeoOfComplex_apply_canonicalSection P Q σ Φ hΦ hv hw hw_eq hx s,
    orbitHomeomorphOfComplexDiffeo_apply, Q.slack_complexOrbitProj hQ.out,
    Real.sqrt_sq (norm_nonneg _)]

private lemma phaseUnit_slice_of_slack_ne_zero
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    {x : P.carrier} (hx : x ∈ P.vertexOpen v) {f : F₁} (hf : f ∈ P.activeFacets v)
    (hsl : P.slack x.1 f ≠ 0) :
    phaseUnit (sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq).f
        (fun s' ↦ Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hv s').1))
        ((P.vertexActiveEquiv hv).symm ⟨f, hf⟩) =
      normalizeCircle (((Φ (P.realToComplexQuadric (P.canonicalSection x)) :
        Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f)) := by
  let s := (P.vertexActiveEquiv hv).symm ⟨f, hf⟩
  have hs_eq : (P.vertexActiveEquiv hv s).1 = f := by simp [s]
  have hpos : 0 < P.slack x.1 f :=
    lt_of_le_of_ne (P.slack_nonneg_iff_mem_carrier.mpr x.2 f) (Ne.symm hsl)
  have hsqrt_ne : Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hv s).1) ≠ 0 := by
    rw [hs_eq]; exact (Real.sqrt_pos.mpr hpos).ne'
  rw [phaseUnit_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsqrt_ne,
    sliceDiffeoOfComplex_apply_canonicalSection P Q σ Φ hΦ hv hw hw_eq hx s, hs_eq]

private lemma phaseUnit_slice_overlap_eq
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v₁ w₁ v₂ w₂ : Fin n → ℝ} (hv₁ : v₁ ∈ P.vertices) (hw₁ : w₁ ∈ Q.vertices)
    (hw₁_eq : w₁ = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v₁, (mem_vertices_iff.mp hv₁).1⟩).1)
    (hv₂ : v₂ ∈ P.vertices) (hw₂ : w₂ ∈ Q.vertices)
    (hw₂_eq : w₂ = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v₂, (mem_vertices_iff.mp hv₂).1⟩).1)
    {x : P.carrier} (hx₁ : x ∈ P.vertexOpen v₁) (hx₂ : x ∈ P.vertexOpen v₂)
    {f : F₁} (hf₁ : f ∈ P.activeFacets v₁) (hf₂ : f ∈ P.activeFacets v₂) :
    phaseUnit (sliceDiffeoOfComplex P Q σ Φ hΦ hv₁ hw₁ hw₁_eq).f
        (fun s ↦ Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hv₁ s).1))
        ((P.vertexActiveEquiv hv₁).symm ⟨f, hf₁⟩) =
      phaseUnit (sliceDiffeoOfComplex P Q σ Φ hΦ hv₂ hw₂ hw₂_eq).f
        (fun s ↦ Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hv₂ s).1))
        ((P.vertexActiveEquiv hv₂).symm ⟨f, hf₂⟩) := by
  obtain ⟨x_int, hx_int⟩ := hP.out.interior_nonempty
  have hx_intP : x_int ∈ P.carrier := P.strictInterior_subset_carrier hx_int
  let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • x.1 + t • x_int
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ P.carrier := fun t ht ↦
    P.convex_carrier x.2 hx_intP (by linarith [ht.2]) ht.1 (by ring)
  have hγ_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ g : F₁, 0 < P.slack (γ t) g := by
    intro t ht g
    have hsl_eq : P.slack (γ t) g = (1 - t) * P.slack x.1 g + t * P.slack x_int g := by
      dsimp only [γ]
      rw [GeomHPolytope.slack_apply, GeomHPolytope.slack_apply, GeomHPolytope.slack_apply,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hx_nn : 0 ≤ P.slack x.1 g := P.slack_nonneg_iff_mem_carrier.mpr x.2 g
    have hint_pos : 0 < P.slack x_int g := by
      rw [GeomHPolytope.slack_apply]
      exact sub_pos.mpr ((P.mem_strictInterior_iff.mp hx_int) g)
    rw [hsl_eq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) hx_nn)
      (mul_pos ht.1 hint_pos)
  let γP : ℝ → P.carrier := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then ⟨γ t, hγ_mem t ht⟩ else x
  have hγP_tendsto : Tendsto γP (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝 x) := by
    have hcont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hval : Tendsto (fun t ↦ (γP t).1) (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝 x.1) := by
      have h0 : γ 0 = x.1 := by simp [γ]
      have ht0 : Tendsto γ (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝 x.1) :=
        h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine Filter.Tendsto.congr' ?_ ht0
      filter_upwards [self_mem_nhdsWithin] with t ht
      dsimp only [γP]
      rw [dite_eq_left ⟨ht.1.le, ht.2⟩]
    exact IsInducing.subtypeVal.tendsto_nhds_iff.mpr hval
  let D₁ := sliceDiffeoOfComplex P Q σ Φ hΦ hv₁ hw₁ hw₁_eq
  let D₂ := sliceDiffeoOfComplex P Q σ Φ hΦ hv₂ hw₂ hw₂_eq
  let s₁ := (P.vertexActiveEquiv hv₁).symm ⟨f, hf₁⟩
  let s₂ := (P.vertexActiveEquiv hv₂).symm ⟨f, hf₂⟩
  let R₁ : P.carrier → Fin n → ℝ :=
    fun y s ↦ Real.sqrt (P.slack y.1 (P.vertexActiveEquiv hv₁ s).1)
  let R₂ : P.carrier → Fin n → ℝ :=
    fun y s ↦ Real.sqrt (P.slack y.1 (P.vertexActiveEquiv hv₂ s).1)
  have hR₁_cont : Continuous R₁ :=
    continuous_pi fun s ↦ Real.continuous_sqrt.comp
      ((P.continuous_slack_coord _).comp continuous_subtype_val)
  have hR₂_cont : Continuous R₂ :=
    continuous_pi fun s ↦ Real.continuous_sqrt.comp
      ((P.continuous_slack_coord _).comp continuous_subtype_val)
  have htend₁ : Tendsto (fun t ↦ phaseUnit D₁.f (R₁ (γP t)) s₁)
      (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝 (phaseUnit D₁.f (R₁ x) s₁)) := by
    have hph₁ : ContinuousWithinAt (fun R ↦ phaseUnit D₁.f R s₁)
        (nonnegSlice D₁.A) (R₁ x) :=
      D₁.continuousOn_phaseUnit s₁ (R₁ x) (vertexSqrtSlacks_mem_nonnegSlice P hv₁ hx₁)
    have hR₁_t : Tendsto (R₁ ∘ γP) (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝[nonnegSlice D₁.A] (R₁ x)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hR₁_cont.continuousAt.tendsto.comp hγP_tendsto) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine vertexSqrtSlacks_mem_nonnegSlice P hv₁ (P.mem_vertexOpen_iff.mpr fun g _ ↦ ?_)
      dsimp only [γP]; rw [dite_eq_left ⟨ht.1.le, ht.2⟩]; exact hγ_pos t ht g
    exact hph₁.tendsto.comp hR₁_t
  have htend₂ : Tendsto (fun t ↦ phaseUnit D₂.f (R₂ (γP t)) s₂)
      (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝 (phaseUnit D₂.f (R₂ x) s₂)) := by
    have hph₂ : ContinuousWithinAt (fun R ↦ phaseUnit D₂.f R s₂)
        (nonnegSlice D₂.A) (R₂ x) :=
      D₂.continuousOn_phaseUnit s₂ (R₂ x) (vertexSqrtSlacks_mem_nonnegSlice P hv₂ hx₂)
    have hR₂_t : Tendsto (R₂ ∘ γP) (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝[nonnegSlice D₂.A] (R₂ x)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hR₂_cont.continuousAt.tendsto.comp hγP_tendsto) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine vertexSqrtSlacks_mem_nonnegSlice P hv₂ (P.mem_vertexOpen_iff.mpr fun g _ ↦ ?_)
      dsimp only [γP]; rw [dite_eq_left ⟨ht.1.le, ht.2⟩]; exact hγ_pos t ht g
    exact hph₂.tendsto.comp hR₂_t
  have heq_on : (fun t ↦ phaseUnit D₁.f (R₁ (γP t)) s₁) =ᶠ[𝓝[Set.Ioc (0 : ℝ) 1] 0]
      (fun t ↦ phaseUnit D₂.f (R₂ (γP t)) s₂) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hγt_eq : (γP t).1 = γ t := by dsimp only [γP]; rw [dite_eq_left ⟨ht.1.le, ht.2⟩]
    have hv₁_mem : γP t ∈ P.vertexOpen v₁ := P.mem_vertexOpen_iff.mpr fun g _ ↦ by
      rw [hγt_eq]; exact hγ_pos t ht g
    have hv₂_mem : γP t ∈ P.vertexOpen v₂ := P.mem_vertexOpen_iff.mpr fun g _ ↦ by
      rw [hγt_eq]; exact hγ_pos t ht g
    have hf_ne : P.slack (γP t).1 f ≠ 0 := by rw [hγt_eq]; exact (hγ_pos t ht f).ne'
    rw [phaseUnit_slice_of_slack_ne_zero P Q σ Φ hΦ hv₁ hw₁ hw₁_eq hv₁_mem hf₁ hf_ne,
      phaseUnit_slice_of_slack_ne_zero P Q σ Φ hΦ hv₂ hw₂ hw₂_eq hv₂_mem hf₂ hf_ne]
  have : NeBot (𝓝[Set.Ioc (0 : ℝ) 1] 0) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨min (ε / 2) (1 / 2), ⟨by positivity, min_le_of_right_le (by norm_num)⟩, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact tendsto_nhds_unique (Filter.Tendsto.congr' heq_on htend₁) htend₂

/-- Global continuous `Circle`-valued phase function `Ω : P.carrier → F₁ → Circle` extending
`normalizeCircle ((Φ (s_P x))_{σ f})` smoothly across all boundary facets `F_f`. -/
def globalPhaseCircle
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (x : P.carrier) (f : F₁) : Circle := by
  classical
  let hspec := (exists_vertex_mem_vertexOpen hP.out x).choose_spec
  let v := (exists_vertex_mem_vertexOpen hP.out x).choose
  let w := (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hspec.1).1⟩).1
  have hw : w ∈ Q.vertices := orbitHomeomorph_vertex_mem P Q σ Φ hΦ hspec.1
  exact if hf : f ∈ P.activeFacets v then
    phaseUnit (sliceDiffeoOfComplex P Q σ Φ hΦ hspec.1 hw rfl).f
      (fun s ↦ Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hspec.1 s).1))
      ((P.vertexActiveEquiv hspec.1).symm ⟨f, hf⟩)
  else
    normalizeCircle (((Φ (P.realToComplexQuadric (P.canonicalSection x)) :
      Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f))

theorem globalPhaseCircle_of_slack_ne_zero
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {x : P.carrier} {f : F₁} (hsl : P.slack x.1 f ≠ 0) :
    globalPhaseCircle P Q σ Φ hΦ x f =
      normalizeCircle (((Φ (P.realToComplexQuadric (P.canonicalSection x)) :
        Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f)) := by
  classical
  dsimp only [globalPhaseCircle]
  set hspec := (exists_vertex_mem_vertexOpen hP.out x).choose_spec
  split_ifs with hf
  · exact phaseUnit_slice_of_slack_ne_zero P Q σ Φ hΦ hspec.1
      (orbitHomeomorph_vertex_mem P Q σ Φ hΦ hspec.1) rfl hspec.2 hf hsl
  · rfl

theorem globalPhaseCircle_eq_on_vertexOpen
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    {x : P.carrier} (hx : x ∈ P.vertexOpen v) {f : F₁} (hf : f ∈ P.activeFacets v) :
    globalPhaseCircle P Q σ Φ hΦ x f =
      phaseUnit (sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq).f
        (fun s ↦ Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hv s).1))
        ((P.vertexActiveEquiv hv).symm ⟨f, hf⟩) := by
  classical
  by_cases hsl : P.slack x.1 f = 0
  · dsimp only [globalPhaseCircle]
    set hspec := (exists_vertex_mem_vertexOpen hP.out x).choose_spec
    set v₀ := (exists_vertex_mem_vertexOpen hP.out x).choose
    have hf₀ : f ∈ P.activeFacets v₀ := by
      by_contra hnot
      exact (P.mem_vertexOpen_iff.mp hspec.2 f hnot).ne' hsl
    rw [dite_eq_left hf₀]
    exact phaseUnit_slice_overlap_eq P Q σ Φ hΦ hspec.1
      (orbitHomeomorph_vertex_mem P Q σ Φ hΦ hspec.1) rfl hv hw hw_eq hspec.2 hx hf₀ hf
  · rw [globalPhaseCircle_of_slack_ne_zero P Q σ Φ hΦ hsl,
      phaseUnit_slice_of_slack_ne_zero P Q σ Φ hΦ hv hw hw_eq hx hf hsl]

/-- Continuity of `globalPhaseCircle` across the entire polytope `P.carrier`. -/
theorem continuous_globalPhaseCircle
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (f : F₁) : Continuous (fun x : P.carrier ↦ globalPhaseCircle P Q σ Φ hΦ x f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨v, hv, hx₀v⟩ := exists_vertex_mem_vertexOpen hP.out x₀
  let w := (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1
  have hw : w ∈ Q.vertices := orbitHomeomorph_vertex_mem P Q σ Φ hΦ hv
  by_cases hf : f ∈ P.activeFacets v
  · let D := sliceDiffeoOfComplex P Q σ Φ hΦ hv hw rfl
    let s := (P.vertexActiveEquiv hv).symm ⟨f, hf⟩
    let R_v : P.carrier → Fin n → ℝ :=
      fun x s' ↦ Real.sqrt (P.slack x.1 (P.vertexActiveEquiv hv s').1)
    have hR_cont : Continuous R_v :=
      continuous_pi fun s' ↦ Real.continuous_sqrt.comp
        ((P.continuous_slack_coord _).comp continuous_subtype_val)
    have hph : ContinuousWithinAt (fun R ↦ phaseUnit D.f R s) (nonnegSlice D.A) (R_v x₀) :=
      D.continuousOn_phaseUnit s (R_v x₀) (vertexSqrtSlacks_mem_nonnegSlice P hv hx₀v)
    have hR_nhds : Tendsto R_v (𝓝 x₀) (𝓝[nonnegSlice D.A] (R_v x₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hR_cont.continuousAt.tendsto ?_
      filter_upwards [(P.isOpen_vertexOpen v).mem_nhds hx₀v] with x hxv
      exact vertexSqrtSlacks_mem_nonnegSlice P hv hxv
    have hloc : ContinuousAt (fun x : P.carrier ↦ phaseUnit D.f (R_v x) s) x₀ :=
      hph.tendsto.comp hR_nhds
    refine hloc.congr ?_
    filter_upwards [(P.isOpen_vertexOpen v).mem_nhds hx₀v] with x hxv
    exact (globalPhaseCircle_eq_on_vertexOpen P Q σ Φ hΦ hv hw rfl hxv hf).symm
  · have hsl₀ : 0 < P.slack x₀.1 f := P.mem_vertexOpen_iff.mp hx₀v f hf
    have hzf₀ : (P.realToComplexQuadric (P.canonicalSection x₀) : F₁ → ℂ) f ≠ 0 := by
      rw [P.realToComplexQuadric_val, P.canonicalSection_val]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsl₀).ne'
    have hwf₀ : ((Φ (P.realToComplexQuadric (P.canonicalSection x₀)) :
        Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f) ≠ 0 :=
      (complexCoord_eq_zero_iff_of_equivariant P Q σ Φ hΦ _ f).not.mp hzf₀
    let wMap : P.carrier → ℂ := fun x ↦
      ((Φ (P.realToComplexQuadric (P.canonicalSection x)) :
        Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f)
    have hw_cont : Continuous wMap :=
      (continuous_apply (σ f)).comp ((Q.continuous_quadricComplex_val).comp
        (Φ.continuous.comp (P.continuous_realToComplexQuadric.comp P.continuous_canonicalSection)))
    have hloc : ContinuousAt (normalizeCircle ∘ wMap) x₀ :=
      ContinuousAt.comp (continuousAt_normalizeCircle hwf₀) hw_cont.continuousAt
    refine hloc.congr ?_
    filter_upwards [(P.isOpen_vertexOpen v).mem_nhds hx₀v] with x hxv
    exact (globalPhaseCircle_of_slack_ne_zero P Q σ Φ hΦ
      (P.mem_vertexOpen_iff.mp hxv f hf).ne').symm

/-- Polar representation and global continuous real-valued phase functions `ψ : P.carrier → F₁ → ℝ`
for any weakly torus-equivariant diffeomorphism `Φ : 𝒵_P ≃ₘ 𝒵_Q`. -/
theorem exists_polar_form_of_complexDiffeo
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z) :
    ∃ ψ : P.carrier → F₁ → ℝ,
      Continuous ψ ∧
      ∀ (x : P.carrier) (φ : F₁ → ℝ) (f : F₁),
        ((Φ ((fun i ↦ Circle.exp (φ i)) • P.realToComplexQuadric (P.canonicalSection x)) :
            Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f) =
          (Circle.exp (φ f) : ℂ) *
            (Real.sqrt (Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x).1 (σ f)) : ℂ) *
            Complex.exp ((ψ x f : ℂ) * Complex.I) := by
  obtain ⟨x_int, hx_int⟩ := hP.out.interior_nonempty
  have : ContractibleSpace P.carrier :=
    P.convex_carrier.contractibleSpace ⟨x_int, P.strictInterior_subset_carrier hx_int⟩
  have hlift : ∀ f : F₁,
      ∃ θ : C(P.carrier, ℝ), ∀ x : P.carrier,
        Circle.exp (θ x) = globalPhaseCircle P Q σ Φ hΦ x f := by
    intro f
    let phaseMap : C(P.carrier, Circle) :=
      ⟨fun x ↦ globalPhaseCircle P Q σ Φ hΦ x f, continuous_globalPhaseCircle P Q σ Φ hΦ f⟩
    have hnull : phaseMap.Nullhomotopic := by
      have h1 : ContinuousMap.Homotopic.Quotient.mk phaseMap =
          ContinuousMap.Homotopic.Quotient.mk (1 : C(P.carrier, Circle)) :=
        Subsingleton.elim _ _
      exact ⟨1, ContinuousMap.Homotopic.Quotient.exact h1⟩
    exact ContinuousMap.hasPhaseLift_iff.mp
      (ContinuousMap.hasPhaseLift_iff_nullhomotopic.mpr hnull)
  choose θ hθ using hlift
  refine ⟨fun x f ↦ θ f x, continuous_pi fun f ↦ (θ f).continuous, fun x φ f ↦ ?_⟩
  rw [hΦ, Q.smul_quadricComplex_val, Equiv.symm_apply_apply,
    ← Circle.coe_exp (θ f x), hθ f x]
  set w₀ := ((Φ (P.realToComplexQuadric (P.canonicalSection x)) :
    Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f)
  have hnorm :
      Real.sqrt (Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x).1 (σ f)) = ‖w₀‖ := by
    rw [orbitHomeomorphOfComplexDiffeo_apply, Q.slack_complexOrbitProj hQ.out,
      Real.sqrt_sq (norm_nonneg w₀)]
  rw [hnorm]
  by_cases hsl : P.slack x.1 f = 0
  · have hzf : (P.realToComplexQuadric (P.canonicalSection x) : F₁ → ℂ) f = 0 := by
      rw [P.realToComplexQuadric_val, P.canonicalSection_val, hsl, Real.sqrt_zero,
        Complex.ofReal_zero]
    have hw₀ : w₀ = 0 := (complexCoord_eq_zero_iff_of_equivariant P Q σ Φ hΦ _ f).mp hzf
    simp [hw₀]
  · rw [globalPhaseCircle_of_slack_ne_zero P Q σ Φ hΦ hsl]
    have hzf : (P.realToComplexQuadric (P.canonicalSection x) : F₁ → ℂ) f ≠ 0 := by
      rw [P.realToComplexQuadric_val, P.canonicalSection_val]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (lt_of_le_of_ne (P.slack_nonneg_iff_mem_carrier.mpr x.2 f) (Ne.symm hsl))).ne'
    have hw₀ : w₀ ≠ 0 := (complexCoord_eq_zero_iff_of_equivariant P Q σ Φ hΦ _ f).not.mp hzf
    rw [mul_assoc, mul_comm (‖w₀‖ : ℂ), coe_normalizeCircle_mul_norm hw₀]

end GlobalPolarPhase

section QuadraticCornersDiffeomorph

variable {F₁ : Type*} {F₂ : Type*} [Fintype F₁] [Fintype F₂] {n : ℕ}
variable (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
variable [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
variable (σ : F₁ ≃ F₂)
variable (Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F₁ + n), 𝓡 (Fintype.card F₂ + n)⟯
  Q.QuadricComplexMomentAngle)

private lemma contMDiff_quadraticCornersMap_c1
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z) :
    ContMDiff (𝓡c n) (𝓡c n) 1 (fun x : P.QuadraticPolytopeCorners ↦
      (⟨orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier⟩ : Q.QuadraticPolytopeCorners)) := by
  let g_map : P.QuadraticPolytopeCorners → Q.QuadraticPolytopeCorners :=
    fun x ↦ ⟨orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier⟩
  intro x₀
  obtain ⟨v, hv, hx₀v⟩ := exists_vertex_mem_vertexOpen hP.out x₀.toCarrier
  let w := (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1
  have hw : w ∈ Q.vertices := orbitHomeomorph_vertex_mem P Q σ Φ hΦ hv
  let φ := P.quadraticVertexChart hP.out hv
  let ψ := Q.quadraticVertexChart hQ.out hw
  have hx₀_src : x₀ ∈ φ.source := by
    dsimp only [φ]; rw [P.quadraticVertexChart_source]; exact hx₀v
  have hmaps : Set.MapsTo g_map φ.source ψ.source := by
    intro x hx
    dsimp only [φ, ψ, g_map] at hx ⊢
    rw [P.quadraticVertexChart_source] at hx
    rw [Q.quadraticVertexChart_source]
    change orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier ∈ Q.vertexOpen w
    let z := P.realToComplexQuadric (P.canonicalSection x.toCarrier)
    have hzv : z ∈ complexVertexOpen P hv := by
      rw [mem_complexVertexOpen_iff, P.complexOrbitProj_realToComplexQuadric hP.out,
        P.realOrbitProj_canonicalSection hP.out]
      exact hx
    have hzw : Φ z ∈ complexVertexOpen Q hw :=
      (complexVertexOpen_preimage_eq P Q σ Φ hΦ hv hw rfl z).mp hzv
    rwa [mem_complexVertexOpen_iff] at hzw
  have hon : ContMDiffOn (𝓡c n) (𝓡c n) 1 g_map φ.source := by
    rw [GeomHPolytope.contMDiffOn_quadraticPolytopeCorners_iff P Q hv hw (by simp) Subset.rfl hmaps]
    let D := sliceDiffeoOfComplex P Q σ Φ hΦ hv hw rfl
    let π := vertexActivePerm P Q σ Φ hΦ hv hw rfl
    let L_perm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ({ toFun := fun u ↦ WithLp.toLp 2 (fun t ↦ u (π.symm t))
         map_add' := fun u₁ u₂ ↦ by ext t; simp
         map_smul' := fun c u ↦ by ext t; simp } :
        (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousLinearMap
    have hchart_diff : ContDiffOn ℝ 1
        (fun R_E : EuclideanSpace ℝ (Fin n) ↦
          L_perm (radiusMap D.f (EuclideanSpace.equiv (Fin n) ℝ R_E)))
        (φ.extend (𝓡c n) '' φ.source) := by
      refine L_perm.contDiff.comp_contDiffOn
        (D.contDiffOn_radiusMap.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff.contDiffOn ?_)
      rintro _ ⟨x, hx, rfl⟩
      have hxv : x.toCarrier ∈ P.vertexOpen v := by
        dsimp only [φ] at hx; rwa [P.quadraticVertexChart_source] at hx
      have hR_eq : EuclideanSpace.equiv (Fin n) ℝ (φ.extend (𝓡c n) x) =
          fun s ↦ Real.sqrt (P.slack x.toCarrier.1 (P.vertexActiveEquiv hv s).1) := by
        ext s
        dsimp only [φ]
        rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
          modelWithCornersEuclideanQuadrant_apply]
        exact P.quadraticVertexChart_apply hP.out hv x s
      rw [hR_eq]
      exact vertexSqrtSlacks_mem_nonnegSlice P hv hxv
    refine hchart_diff.congr ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_chart : x ∈ (P.quadraticVertexChart hP.out hv).source := hx
    have hxv : x.toCarrier ∈ P.vertexOpen v := by
      rwa [P.quadraticVertexChart_source] at hx_chart
    have hR_eq : EuclideanSpace.equiv (Fin n) ℝ (φ.extend (𝓡c n) x) =
        fun s ↦ Real.sqrt (P.slack x.toCarrier.1 (P.vertexActiveEquiv hv s).1) := by
      ext s
      dsimp only [φ]
      rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
        modelWithCornersEuclideanQuadrant_apply]
      exact P.quadraticVertexChart_apply hP.out hv x s
    simp only [Function.comp_apply]
    dsimp only [φ, ψ]
    rw [(P.quadraticVertexChart hP.out hv).extend_left_inv (I := 𝓡c n) hx_chart]
    ext t
    rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanQuadrant_apply, Q.quadraticVertexChart_apply]
    have hrhs : (L_perm (radiusMap D.f
        (EuclideanSpace.equiv (Fin n) ℝ ((P.quadraticVertexChart hP.out hv).extend (𝓡c n) x)))) t =
        radiusMap D.f (fun s ↦ Real.sqrt (P.slack x.toCarrier.1 (P.vertexActiveEquiv hv s).1))
          (π.symm t) := by
      change (L_perm (radiusMap D.f (EuclideanSpace.equiv (Fin n) ℝ (φ.extend (𝓡c n) x)))) t = _
      rw [hR_eq]
      rfl
    rw [hrhs]
    change Real.sqrt (Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier).1
        (Q.vertexActiveEquiv hw t).1) =
      radiusMap D.f (fun s ↦ Real.sqrt (P.slack x.toCarrier.1 (P.vertexActiveEquiv hv s).1))
        (π.symm t)
    rw [radiusMap_sliceDiffeoOfComplex_canonicalSection P Q σ Φ hΦ hv hw rfl hxv (π.symm t),
      vertexActivePerm_symm_apply]
  exact hon.contMDiffAt (φ.open_source.mem_nhds hx₀_src)

/-- $C^1$ diffeomorphism between `P.QuadraticPolytopeCorners` and `Q.QuadraticPolytopeCorners`
induced by a weakly torus-equivariant diffeomorphism `Φ : 𝒵_P ≃ₘ 𝒵_Q`. -/
def quadraticCornersDiffeomorphOfComplex
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z) :
    P.QuadraticPolytopeCorners ≃ₘ^1⟮𝓡c n, 𝓡c n⟯ Q.QuadraticPolytopeCorners where
  toFun x := ⟨orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier⟩
  invFun y := ⟨(orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ).symm y.toCarrier⟩
  left_inv x := QuadraticPolytopeCorners.ext (Homeomorph.symm_apply_apply _ x.toCarrier)
  right_inv y := QuadraticPolytopeCorners.ext (Homeomorph.apply_symm_apply _ y.toCarrier)
  contMDiff_toFun := contMDiff_quadraticCornersMap_c1 P Q σ Φ hΦ
  contMDiff_invFun :=
    contMDiff_quadraticCornersMap_c1 Q P σ.symm Φ.symm (symm_smul_of_equivariant P Q σ Φ hΦ)

@[simp]
theorem quadraticCornersDiffeomorphOfComplex_toCarrier
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (x : P.QuadraticPolytopeCorners) :
    (quadraticCornersDiffeomorphOfComplex P Q σ Φ hΦ x).toCarrier =
      orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier := by
  rfl

/-- `quadraticCornersDiffeomorphOfComplex` maps facets of `P` to facets of `Q` according to `σ`. -/
theorem quadraticCornersDiffeomorphOfComplex_activeFacets
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (x : P.QuadraticPolytopeCorners) :
    Q.activeFacets (quadraticCornersDiffeomorphOfComplex P Q σ Φ hΦ x).toCarrier.1 =
      (P.activeFacets x.toCarrier.1).map σ.toEmbedding := by
  rw [quadraticCornersDiffeomorphOfComplex_toCarrier]
  exact activeFacets_orbitHomeomorph P Q σ Φ hΦ x.toCarrier

/-- Vanishing of off-diagonal right-hand boundary partial derivatives of the local chart components
$\tilde{g}_{i_s}(R) = g_{\sigma(i_s)}(R)$ when $t \ne s$ and $R_t = 0$. -/
theorem quadraticCornersDiffeomorphOfComplex_boundary_deriv
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    {v w : Fin n → ℝ} (hv : v ∈ P.vertices) (hw : w ∈ Q.vertices)
    (hw_eq : w = (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1)
    {R : Fin n → ℝ} (hR : R ∈ nonnegSlice (vertexComplexSlice P hP.out hv))
    {s t : Fin n} (hts : t ≠ s) (hRt : R t = 0) :
    HasDerivWithinAt
      (fun r : ℝ ↦ radiusMap (sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq).f
        (Function.update R t r) s)
      0 (Set.Ici 0) 0 := by
  let D := sliceDiffeoOfComplex P Q σ Φ hΦ hv hw hw_eq
  have hd := D.hasDerivWithinAt_radiusMap_Ici hR s t
  rw [hRt, D.partialG_eq_zero_of_ne_of_right_zero hR hts.symm hRt] at hd
  exact hd

end QuadraticCornersDiffeomorph

end Papers.arxiv_2503_00446
